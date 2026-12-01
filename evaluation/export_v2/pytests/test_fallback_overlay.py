"""The rotation-fallback backend on a QFT family: the selection split, the price on the reference and on the hybrid,
the kind of number, and the refusals by name. The predictions were written
before the first run.

Module check: the fallback rate is the in-epoch `fair.fb_site_t`, re-derived here from KLMPP's constants; the price
is the base projection plus R_f (fb - rs), with R_f re-derived from the census independently of the overlay's code path.
Seam checks: Lean's printed body shape is what `split_rotations` reads (the byte strings are `PolicyTests`' pins), and the
base projections are imported unchanged (their fingerprints do not move)."""
from hashlib import sha256
import json
import math
from pathlib import Path

import pytest

from export_v2 import fallback_overlay as fo, full_run_design, mapping, qft_overlay

import _hybrid_support as S

SEL = "forshor.full-run-selection/v1"
BODY = "forshor.design-local/v1"


def selection(qft, **body):
    return {"schema": SEL, "design": {"schema": BODY, "qft": qft, **body}}


def fb_rate(eps):
    """KLMPP 2023 Table 1, fallback, mean T at diamond 2 eps (independent of the engine's code)."""
    return 1.03 * math.log2(1.0 / (2.0 * eps)) + 5.75


# --------------------------------------------------------------------------- the Lean seam: the printed shapes

#: Four of the bodies `PolicyTests` pins (`Shor.FallbackTests`), verbatim.
LEAN_F1 = '{"qft":{"data":{"rotation_backend":"fallback"}},"schema":"forshor.design-local/v1"}'
LEAN_F6 = ('{"qft":{"data":{"backend":"ross_selinger","max_error":"25e-5","rotation_backend":"fallback",'
           '"target":"approximate"}},"schema":"forshor.design-local/v1"}')
LEAN_F12 = ('{"qft":{"data":{"backend":"ross_selinger","rotation_backend":"fallback","target":"exact"},'
            '"scratch":{"rotation_backend":"fallback"},"work":{"backend":"ross_selinger","max_error":"25e-5",'
            '"rotation_backend":"fallback","target":"approximate"}},"schema":"forshor.design-local/v1"}')
LEAN_F4 = '{"qft":{"comparator":{"rotation_backend":"fallback"}},"schema":"forshor.design-local/v1"}'


def lean(body):
    return {"schema": SEL, "design": json.loads(body)}


def test_the_lean_bodies_split_into_the_qft_design_and_the_rotations():
    s, r = fo.split_rotations(lean(LEAN_F1))
    assert r == {"data": "fallback"} and s["design"]["qft"] == {}
    s, r = fo.split_rotations(lean(LEAN_F6))
    assert r == {"data": "fallback"}
    assert s["design"]["qft"] == {"data": {"backend": "ross_selinger", "max_error": "25e-5", "target": "approximate"}}
    s, r = fo.split_rotations(lean(LEAN_F12))
    assert r == {"data": "fallback", "work": "fallback", "scratch": "fallback"}
    assert set(s["design"]["qft"]) == {"data", "work"}
    s, r = fo.split_rotations(lean(LEAN_F4), hybrid=True)
    assert r == {"comparator": "fallback"} and s["design"]["qft"] == {}
    # the split is pure: the input is not mutated
    sel = lean(LEAN_F6)
    fo.split_rotations(sel)
    assert sel == lean(LEAN_F6)


def test_a_design_without_rotations_is_returned_untouched():
    sel = selection({"data": {"backend": "ross_selinger", "target": "exact"}})
    assert fo.split_rotations(sel) == (sel, {})
    assert fo.split_rotations(None) == (None, {})


def test_the_old_converter_still_refuses_a_rotation_backend():
    """`design_of` is unchanged: a caller that has not split the rotations off can never price them as absent."""
    with pytest.raises(ValueError, match="rotation_backend"):
        full_run_design.design_of(lean(LEAN_F6))


@pytest.mark.parametrize("sel,hybrid,cls", [
    (selection({"data": {"rotation_backend": "ross_selinger"}}), False, "R:fallback-value"),
    (selection({"exponent": {"rotation_backend": "fallback"}}), False, "R:fallback-exponent"),
    (selection({"comparator": {"rotation_backend": "fallback"}}), False, "R:fallback-family"),
    (selection({"scratch": {"rotation_backend": "fallback"}}), True, "R:cmp-scratch-family"),
    (selection({"data": {"backend": "catalytic", "target": "exact", "rotation_backend": "fallback"}}), False,
     "R:fallback-catalytic"),
    (selection({"data": {"rotation_backend": "fallback"}}, phase_product={"step2": {"backend": "fallback"}}), False,
     "R:fallback-step"),
])
def test_refused_by_name(sel, hybrid, cls):
    with pytest.raises(fo.FallbackRefused) as e:
        fo.split_rotations(sel, hybrid=hybrid)
    assert e.value.cls == cls and cls in fo.REFUSAL_CLASSES


def test_the_imported_overlays_are_untouched():
    """Nothing here edits a pinned overlay: their fingerprints are the files' own bytes, and this rule is separate."""
    import export_v2.comparator_overlay as co
    import export_v2.readout_qft_overlay as rq
    assert fo.rule_fingerprint() == sha256(Path(fo.__file__).read_bytes()).hexdigest()
    assert fo.rule_fingerprint() not in (qft_overlay.rule_fingerprint(), rq.rule_fingerprint(), co.rule_fingerprint())


# --------------------------------------------------------------------------- the price (engine)

@pytest.fixture(scope="module")
def ref():
    P = S.template_policy()
    return P, S.coherent_of("template")


def check_price(out, base_T, rf, eps, rs, base_qubits):
    assert "T" not in out and out["rankedTKind"] == "expected" and out["tKind"] == "expected"
    assert out["tExpected"] == out["rankedT"]
    assert out["fallbackRotations"] == rf
    assert out["tPerRotationFallback"] == pytest.approx(fb_rate(eps), rel=1e-12)
    assert out["tPerRotationRossSelinger"] == rs
    assert out["tExpected"] == pytest.approx(base_T + rf * (fb_rate(eps) - rs), rel=1e-12)
    assert out["tExpected"] < base_T                     # fb < rs at every board tolerance
    assert out["qubits"] == base_qubits + 1 and out["publishable"] is True


@pytest.mark.slow
def test_scratch_rotations_fallback_on_the_reference(ref):
    """The menu's design: the scratch QFT's native rotations re-synthesised; the readout projection otherwise."""
    from export_v2 import readout_overlay
    P, coh = ref
    out = fo.price_reference(P, coh, selection({"scratch": {"rotation_backend": "fallback"}}))
    base = readout_overlay.project(P, coh)
    w = coh["widths"]["scratchW"]
    parts = [p for p in coh["parts"] if p["site"] == "qft" and p["xw"] == w and p["zw"] == 0]
    assert len(parts) == 1
    check_price(out, base["T"], int(parts[0]["rotations"]), base["eps"], base["tPerRotation"], base["qubits"])
    assert out["families"]["scratch"]["construction"] == "native"


@pytest.mark.slow
def test_a_banded_family_counts_its_band(ref):
    """The data family banded (readout + QFT design), then its band's rotations re-synthesised."""
    from export_v2 import readout_qft_overlay as rq
    P, coh = ref
    out = fo.price_reference(P, coh, lean(LEAN_F6))
    base = rq.project(P, coh, {"data": {"backend": "ross_selinger", "target": "approximate", "max_error": "25e-5"}})
    fam = base["families"]["data"]
    check_price(out, base["T"], fam["bandedRotations"] * fam["count"], base["eps"], base["tPerRotation"], base["qubits"])


@pytest.mark.slow
def test_f12_three_families(ref):
    from export_v2 import readout_qft_overlay as rq
    P, coh = ref
    out = fo.price_reference(P, coh, lean(LEAN_F12))
    base = rq.project(P, coh, {"data": {"backend": "ross_selinger", "target": "exact"},
                               "work": {"backend": "ross_selinger", "target": "approximate", "max_error": "25e-5"}})
    rf = base["families"]["work"]["bandedRotations"] * base["families"]["work"]["count"]
    for f in ("data", "scratch"):
        w = int(qft_overlay.FAMILY_WIDTH[f](coh["widths"]))
        rf += next(int(p["rotations"]) for p in coh["parts"] if p["site"] == "qft" and p["xw"] == w and p["zw"] == 0)
    check_price(out, base["T"], rf, base["eps"], base["tPerRotation"], base["qubits"])


@pytest.mark.slow
@pytest.mark.parametrize("qft,family", [({"data": {"rotation_backend": "fallback"}}, "data"),
                                        ({"comparator": {"rotation_backend": "fallback"}}, "comparator"),
                                        ({"work": {"rotation_backend": "fallback"}}, "work")])
def test_the_hybrid_measured_route(ref, qft, family):
    """Three fallback cases beside the hybrid (recorded export B, measured exact): the document's rotations split off, the rest bound
    exactly as recorded, the family's census rows re-synthesised."""
    from export_v2 import comparator_overlay as co, hybrid_census as hc, readout_overlay
    P, coh = ref
    d = S.doc("B")
    d["submitted_full_run"] = selection(qft)
    out = fo.price_hybrid(P, coh, d, verifier_pin=readout_overlay.VERIFIER_PIN, lean_source=b"source")
    bound = hc.bind_compiled_hybrid(P, S.doc("B"), verifier_pin=readout_overlay.VERIFIER_PIN, lean_source=b"source")
    base = co.project(P, coh, bound)
    slots = hc.QFT_FAMILY_SLOTS[family] + (hc.QFT_FAMILY_SLOTS["cmpScaled"] if family == "comparator" else ())
    rf = sum(base["rounds"] * r["perRound"] * r["rotations"] for r in base["census"] if r["slot"] in slots)
    check_price(out, base["T"], rf, base["eps"], base["tPerRotation"], base["qubits"])


@pytest.mark.slow
def test_scratch_rotations_beside_the_hybrid_are_refused(ref):
    from export_v2 import readout_overlay
    P, coh = ref
    d = S.doc("B")
    d["submitted_full_run"] = selection({"scratch": {"rotation_backend": "fallback"}})
    with pytest.raises(fo.FallbackRefused, match="R:cmp-scratch-family"):
        fo.price_hybrid(P, coh, d, verifier_pin=readout_overlay.VERIFIER_PIN, lean_source=b"source")


# --------------------------------------------------------------------------- the kind of number

def test_a_fallback_result_composes_into_the_published_expected_block():
    detail = {"tPerRotationRossSelinger": 100.0, "tPerRotationFallback": 40.0, "ruleSha256": "a" * 64,
              "families": {"work": {"rotations": 3}, "data": {"rotations": 2}}}
    from export_v2 import expected_t
    terms = fo.terms(detail)
    assert [t["scope"] for t in terms] == ["qft:data", "qft:work"] and [t["qubits"] for t in terms] == [1, 0]
    block = expected_t.compose({"T": 1000.0, "qubits": 7}, terms)
    assert block["T"] == 1000.0 - 5 * 60.0 and block["qubits"] == 8 and block["methods"] == ["rotation-fallback"]
    assert mapping.ranked_price_of({"T": 1.0, "qubits": 1, "readout": {"T": 1000.0, "qubits": 7},
                                    "expected": block}) == block
