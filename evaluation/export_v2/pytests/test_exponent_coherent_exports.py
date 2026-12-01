"""The exponent family beside the coherent readout: the emitter -> intake -> price seam on REAL exports (one seam check per emitter path).

The two documents are `forshor_policy_submission --balanced --readout submitted` printed by the ForShor draft branch
`w16-exponent-coherent` (c84c36e) on the shipped template policy with `submittedFullRunDesign := { exponent := .. }`
beside the coherent readout (`forshor_policy_submission --balanced --readout coherent`): the reference multiplier
with catalytic/exact, and the HRS-PP-hybrid (export A's source) with catalytic/approximate 25e-5. Each is the design-free
coherent export plus exactly the one key `submitted_full_run` (checked against the design-free documents' sha256 below,
`w16_design_free_coherent_submitted.json.gz`, the byte-identity harness's `policy_balanced_submitted` output, and the
recorded hybrid export A). Every test names the production
change that would fail it.
"""
import copy
import gzip
import hashlib
import json
from functools import lru_cache

import pytest

import _hybrid_support as S
import intake_v2
from export_v2 import comparator_overlay as co, mapping, pricing

pytestmark = pytest.mark.slow
SHA = {"w16_coherent_exponent_cat_exact": "3607d615d7d1757305e6c4942548eafadbd35c37fa715faa6911a4f639640361",
       "w16_hybrid_coherent_exponent_cat_approx": "cacf4dce2c171ea9056114e689873bc26f83e716fc084ee89deb1998866d62ae"}
#: sha256 of the shipped template's design-free `--balanced --readout submitted` document at c84c36e (= at 93d6562,
#: the recorded design-free export), which the reference export must equal without its `submitted_full_run` key.
DESIGN_FREE_SUBMITTED_SHA256 = "2fef542142d513d4f4b70382479f29a2a4017b0595ee7940214bad65c4b234f6"
CAT_E = {"backend": "catalytic", "target": "exact"}
CAT_A = {"backend": "catalytic", "target": "approximate", "max_error": "25e-5"}


@lru_cache(maxsize=None)
def _raw(name):
    raw = gzip.decompress((S.DATA / f"{name}.json.gz").read_bytes())
    assert hashlib.sha256(raw).hexdigest() == SHA[name]
    return json.loads(raw)


def doc(name):
    return copy.deepcopy(_raw(name))


def source(name):
    return gzip.decompress((S.DATA / f"{name}.Policy.lean.gz").read_bytes()).decode("utf-8")


def test_the_reference_export_is_the_design_free_one_plus_the_key():
    """The emitter adds the body and nothing else. Production change that would fail this: the coherent body printed
    with another key moved (a readout key, the IR), or printed in another shape than `coherentBody?`'s."""
    d = doc("w16_coherent_exponent_cat_exact")
    assert d.pop("submitted_full_run") == {"schema": "forshor.full-run-selection/v1",
                                            "design": {"schema": "forshor.design-local/v1", "qft": {"exponent": CAT_E}}}
    assert d["submitted_readout"] == "coherent" and d["schema"] == "forshor.policy-submission/v1"
    raw = gzip.decompress((S.DATA / "w16_design_free_coherent_submitted.json.gz").read_bytes())
    assert hashlib.sha256(raw).hexdigest() == DESIGN_FREE_SUBMITTED_SHA256
    assert d == json.loads(raw)


def test_the_hybrid_export_is_export_a_plus_the_key():
    """Same for the hybrid: the recorded coherent export A plus the key. Production change that would fail this: the
    hybrid block or the comparator keys moved by the exponent design."""
    d = doc("w16_hybrid_coherent_exponent_cat_approx")
    assert d.pop("submitted_full_run")["design"]["qft"] == {"exponent": CAT_A}
    assert d == S.raw("A")


def test_the_reference_export_through_the_intake_and_the_pricer():
    """Gate, source binding, coherent converter, the ForShor record (bands and IR) on the document without the key, and the
    design priced on the coherent run at DESIGN_DELTA by qft_overlay. Production change that would fail this: any of the
    route's gates refusing the printed shape, or the design dropped before pricing."""
    d, s = doc("w16_coherent_exponent_cat_exact"), source("w16_coherent_exponent_cat_exact")
    assert intake_v2.readout_route_gate(d) is True
    assert intake_v2.check_full_run_binding(s, d) is True and intake_v2.coherent_design_declared(s) is True
    selection, design = intake_v2.compiled_full_run(d)
    assert design == {"exponent": CAT_E}
    eng = S.eng()
    P = intake_v2.policy_from_document(eng, d)
    record = intake_v2.forshor_record(eng, P, intake_v2.without_full_run(d), "pin")
    assert record["bandsAgree"] is True
    with pytest.raises(intake_v2.Refused):
        intake_v2.forshor_record(eng, P, d, "pin")          # the key itself is never read as the default
    q = pricing.price_views(P.with_widths("exact"), "W16", mapping.DESIGN_DELTA, ["full"], design=design)["full"]["full"]["qft"]
    assert (q["identity"], sorted(q["families"]), q["catalyst"]["b"]) == (False, ["exponent"], 4095)


def test_the_hybrid_export_through_the_binding_and_the_overlay():
    """The comparator binding hands {exponent} to the overlay, which prices the bound census of the real export. Production
    change that would fail this: the binding refusing the coherent exponent family, or the overlay ignoring the bound
    design."""
    d, s = doc("w16_hybrid_coherent_exponent_cat_approx"), source("w16_hybrid_coherent_exponent_cat_approx")
    assert intake_v2.readout_route_gate(d) is True and intake_v2.check_full_run_binding(s, d) is True
    selection = intake_v2.compiled_comparator(d)
    assert selection["design"] == {"exponent": CAT_A} and selection["readout"] == "coherent"
    eng = S.eng()
    P = intake_v2.policy_from_document(eng, d).with_widths("exact")
    coherent = eng.fullalg.price_full(P, 2048, mapping.DELTA_VALUES[mapping.DESIGN_DELTA], detail=True)
    p = co.price_run(P, coherent, d, verifier_pin=co.VERIFIER_PIN, lean_source=s.encode("utf-8"), selection=selection)
    assert p["verdict"] == "A" and sorted(p["families"]) == ["exponent"] and p["catalystQubits"] == 27
    assert p["families"]["exponent"]["members"][0]["kMax"] == 26
