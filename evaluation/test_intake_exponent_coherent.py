"""The intake of the `exponent` QFT family beside the coherent readout (reference multiplier and HRS-PP-hybrid).

Seam checks only: the source gate (`policy_source.check_full_run_selector`) and the verifier's build choice
read the same declaration; the readout route's export gate (`intake_v2.readout_route_gate`,
`check_coherent_full_run_export`) admits exactly the shape ForShor prints for an exponent-only design
(`FullRunDesign.coherentBody?`, pinned byte for byte in ForShor's `PolicyTests.lean`); the hybrid binding hands that family
to the comparator overlay; the coherent request threads the selection to the design pricer. No Lean runs and nothing is
priced here (the pricing is `export_v2/pytests/test_exponent_coherent.py` and `test_qft_overlay.py`). Each test names the
production change that would fail it.

    python -m pytest test_intake_exponent_coherent.py -q      (from evaluation/)
"""
import gzip
import json
from pathlib import Path
import sys

import pytest

EVAL = Path(__file__).resolve().parent
sys.path.insert(0, str(EVAL))
sys.path.insert(0, str(EVAL.parent))
sys.path.insert(0, str(EVAL / "starter" / "pack" / "harness"))
import intake_v2  # noqa: E402
from scripts.ci import policy_source  # noqa: E402

DROPIN = EVAL / "starter" / "pack" / "examples" / "forshor_dropin.policy.json"
TEMPLATE_HEAD = ("import ForShor.ShorVerification.Framework.ToomCookTable\nimport ForShor.ShorVerification.Framework.Policy\n"
                 "import ForShor.ShorVerification.Submission.Decide\n")
RS_E = {"backend": "ross_selinger", "target": "exact"}
CAT_E = {"backend": "catalytic", "target": "exact"}
CAT_A = {"backend": "catalytic", "target": "approximate", "max_error": "25e-5"}
#: What ForShor prints for `attestFullRun { exponent := some ⟨.catalytic, .exact⟩ } base .coherent` (PolicyTests.lean).
PRINTED_EXPONENT = ('{"design":{"qft":{"exponent":{"backend":"catalytic","target":"exact"}},'
                    '"schema":"forshor.design-local/v1"},"schema":"forshor.full-run-selection/v1"}')
SOURCES = EVAL / "export_v2" / "pytests" / "data"


def src(name):
    return gzip.decompress((SOURCES / f"exponent_coherent_{name}.Policy.lean.gz").read_bytes()).decode("utf-8")


@pytest.fixture(scope="module")
def base():
    return json.loads(DROPIN.read_text())


def design(**families):
    return {"schema": "forshor.full-run-selection/v1", "design": {"schema": "forshor.design-local/v1", "qft": families}}


def coherent(base, selection=None, **keys):
    doc = {**base, "schema": "forshor.policy-submission/v1", "submitted_readout": "coherent", **keys}
    if selection is not None:
        doc["submitted_full_run"] = selection
    return doc


def hybrid(base, readout="coherent", selection=None):
    doc = {**base, "schema": "forshor.policy-submission/v1" if readout == "coherent" else "forshor.policy-submission-semiclassical/v1",
           "submitted_comparator": "HRS-PP-hybrid", "submitted_readout": readout,
           "hybrid": {"schema": "forshor.hybrid/v1", "provider": "balanced"}}
    if selection is not None:
        doc["submitted_full_run"] = selection
    return doc


def reason(fn):
    with pytest.raises(intake_v2.Refused) as caught:
        fn()
    assert caught.value.stage == "format"
    return caught.value.reason


# ---- seam: the source gate and the verifier's build read the same declaration


@pytest.mark.parametrize("name", ["R_coh_exp_cat_exact", "R_coh_exp_rs_approx", "H_coh_exp_cat_approx"])
def test_the_source_gate_admits_the_exponent_family_beside_the_coherent_readout(name):
    """The gate accepts it, says it is a coherent design, and the verifier will take the readout build for it. Production
    change that would fail this: keeping `exponent` on the refused axes beside the coherent readout, or a verifier that
    builds it without `--readout submitted` (ForShor then prints no design)."""
    s = src(name)
    policy_source.validate(s)
    assert policy_source.declared_full_run(s) is True
    assert policy_source.declared_coherent_design(s) is True
    assert intake_v2.coherent_design_declared(s) is True


@pytest.mark.parametrize("name,expected", [
    ("H_meas_exp", "names the `exponent` QFT family (the semiclassical readout replaces that QFT by measured phases)"),
    ("R_coh_data", "a full-run design is accepted only beside the semiclassical readout declaration"),
    ("R_coh_exp_data", "beside the coherent readout a full-run design chooses only the `exponent` QFT family"),
])
def test_the_source_gate_still_refuses_the_rest(name, expected):
    """Beside the measured readout the exponent family keeps its refusal (message unchanged), beside the coherent readout
    the data/work/scratch families keep theirs (message unchanged), and the exponent family with another one is refused.
    Production change that would fail this: lifting the exponent axis on the measured route, or admitting any literal
    beside the coherent readout."""
    with pytest.raises(ValueError, match="submittedFullRunDesign is not accepted as written") as caught:
        policy_source.validate(src(name))
    assert expected in str(caught.value)


def test_the_shipped_template_is_not_a_coherent_design():
    """The default declares nothing. Production change that would fail this: a recogniser that reads the coherent readout
    alone as a design (every ordinary submission would then take the readout build)."""
    s = src("R_coh_exp_cat_exact").replace(
        "def submittedFullRunDesign : Shor.FullRunDesign := { exponent := some ⟨.catalytic, .exact⟩ }\n", "").replace(
        "import ForShor.ShorVerification.Framework.FullRunDesign\n", "")
    assert "submittedFullRunDesign" not in s and policy_source.declared_coherent_design(s) is False
    assert policy_source.declared_full_run(s) is False


# ---- seam: the readout route's export gate


def test_the_printed_shape_is_admitted(base):
    """The exact bytes ForShor prints pass the gate, which reports a coherent design and leaves the rest of the document to
    the ordinary gate. Production change that would fail this: a gate that refuses the coherent export's selection, or one
    that drifts from the printed shape."""
    doc = coherent(base, json.loads(PRINTED_EXPONENT))
    assert intake_v2.coherent_full_run(doc)
    assert intake_v2.readout_route_gate(doc) is True
    assert "submitted_full_run" not in intake_v2.without_full_run(doc)
    intake_v2.require_coherent_export(intake_v2.without_full_run(doc))


@pytest.mark.parametrize("selection", [
    design(exponent=CAT_E, data=RS_E), design(data=CAT_A), design(),
    {"schema": "forshor.full-run-selection/v1", "profile": "quotient-exact"},
    {"schema": "forshor.full-run-selection/v1", "design": {"qft": {"exponent": CAT_E}}},
    design(exponent={"backend": "catalytic"}),
])
def test_any_other_coherent_selection_is_refused(base, selection):
    """Beside the coherent readout the exponent family alone, as printed. Production change that would fail this: a gate
    that admits another family, a profile, a body without its schema or a malformed choice on the coherent route."""
    why = reason(lambda: intake_v2.readout_route_gate(coherent(base, selection)))
    assert why.startswith(intake_v2.COHERENT_DESIGN_REFUSAL) or why.startswith(intake_v2.COMPARATOR_BINDING_REFUSAL)


def test_the_measured_route_is_unchanged(base):
    """A measured export's selection still goes to the measured gate (and from there to `design_of_measured`, which refuses
    the exponent family by name). Production change that would fail this: the coherent gate reached on a measured export."""
    measured = {**base, "schema": "forshor.policy-submission-semiclassical/v1", "submitted_readout": "semiclassical",
                "submitted_full_run": design(exponent=CAT_E)}
    assert not intake_v2.coherent_full_run(measured)
    assert intake_v2.readout_route_gate(measured) is False
    why = reason(lambda: intake_v2.compiled_full_run(measured, measured=True))
    assert "exponent" in why


@pytest.mark.parametrize("choice,expected", [(CAT_E, {"exponent": CAT_E}), (CAT_A, {"exponent": CAT_A}), (RS_E, None)])
def test_the_coherent_converter_gives_the_design(base, choice, expected):
    """The coherent export converts through `full_run_design.design_of`; rs/exact collapses to no design (A0, the native
    exponent IQFT). Production change that would fail this: converting a coherent design with the measured converter
    (which refuses `exponent`), or dropping a catalytic exact choice."""
    selection, converted = intake_v2.compiled_full_run(coherent(base, design(exponent=choice)))
    assert selection == design(exponent=choice) and converted == expected


@pytest.mark.parametrize("name,declared", [("R_coh_exp_cat_exact", True), ("R_coh_data", None)])
def test_the_binding_compares_the_export_with_the_source(base, name, declared):
    """`check_full_run_binding`: the coherent export names a design exactly when its source declares one. Production change
    that would fail this: a coherent design priced without its source declaring it."""
    doc = coherent(base, design(exponent=CAT_E))
    if declared:
        assert intake_v2.check_full_run_binding(src(name), doc) is True
        assert "names no full-run design" in reason(lambda: intake_v2.check_full_run_binding(src(name), coherent(base)))
    else:
        with pytest.raises(intake_v2.Refused):
            intake_v2.check_full_run_binding(src(name), doc)


# ---- seam: the hybrid binding


def test_the_hybrid_binds_the_exponent_family_beside_the_coherent_readout(base):
    """The comparator binding hands `{exponent: choice}` to the overlay. Production change that would fail this: the
    hybrid's family list refusing `exponent` on the coherent route."""
    got = intake_v2.compiled_comparator(hybrid(base, "coherent", json.loads(PRINTED_EXPONENT)))
    assert got["readout"] == "coherent" and got["design"] == {"exponent": CAT_E}
    assert intake_v2.readout_route_gate(hybrid(base, "coherent", design(exponent=CAT_A))) is True


@pytest.mark.parametrize("readout,selection", [("semiclassical", design(exponent=RS_E)),
                                               ("coherent", design(exponent=CAT_E, comparator=CAT_E)),
                                               ("coherent", design(comparator=CAT_E))])
def test_the_hybrid_refuses_the_rest(base, readout, selection):
    """Beside the measured readout the hybrid takes no exponent family; beside the coherent one no other family. Production
    change that would fail this: the coherent exception reaching the measured route or another family."""
    assert reason(lambda: intake_v2.compiled_comparator(hybrid(base, readout, selection)))


# ---- seam: the coherent request threads the selection to the design pricer


def test_the_coherent_request_threads_the_selection(monkeypatch):
    """`request.build_request(full_run=...)` hands the selection to `_build_request`, which prices its design at
    DESIGN_DELTA (`pricing.price_views(design=...)` -> `qft_overlay.project`); without one the call is the one it always
    was (no `full_run` keyword at all). Production change that would fail this: the selection dropped (the default price
    published for a design), or a keyword added to every coherent request."""
    from export_v2 import request
    seen = []
    monkeypatch.setattr(request, "_build_request", lambda *a, **kw: seen.append(kw) or {})
    args = dict(model={}, store=None, head_sha="0" * 40, pull_number=1, github_login="x", run_id="1", submitted_at="t",
                evaluated_at="t", archive_commit="c", accepted_ids=[], evaluation_key="k", base_generation="", number=0)
    request.build_request({}, **args)
    request.build_request({}, **args, full_run=design(exponent=CAT_E))
    assert "full_run" not in seen[0] and seen[1]["full_run"] == design(exponent=CAT_E)
    from export_v2 import full_run_design
    assert full_run_design.design_of(seen[1]["full_run"]) == {"exponent": CAT_E}
