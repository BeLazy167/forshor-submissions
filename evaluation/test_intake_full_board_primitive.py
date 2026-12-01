"""The intake admits `submittedPrimitive := .catalyticB2` on the readout route (the full board's) and binds it for
`export_v2.full_board_primitive`; `.adaptiveB3` there is refused by name; every other route keeps the
standing primitive refusals byte-identical; nothing with a primitive is published. No Lean runs: the compiled selector is
written exactly as ForShor prints it (`PrimitiveSynthesis.attest .catalyticB2 .pp`). Each test names the production
change that would fail it.

    python -m pytest test_intake_full_board_primitive.py -q      (from evaluation/)
"""
import copy
import gzip
import json
from pathlib import Path
import sys
import types

import pytest

EVAL = Path(__file__).resolve().parent
sys.path.insert(0, str(EVAL))
sys.path.insert(0, str(EVAL.parent))
sys.path.insert(0, str(EVAL / "starter" / "pack" / "harness"))
import intake_v2  # noqa: E402

B2_LINE = "def submittedPrimitive : Shor.PrimitiveSynthesis := .catalyticB2"
B3_LINE = "def submittedPrimitive : Shor.PrimitiveSynthesis := .adaptiveB3"
MEASURED = ("def submittedDesign : Shor.SubmissionDesign := { readout := .semiclassical }\n")
B2 = {"schema": "forshor.primitive-selection/v1", "scope": "pp", "backend": "catalytic-b2"}


def source(*body):
    return ("import ForShor.ShorVerification.Framework.Policy\nimport ForShor.ShorVerification.Framework.PrimitiveSynthesis\n"
            "namespace PolicySubmission\n" + "".join(b + "\n" for b in body) + "def points := #[1, 2, 3]\n"
            "end PolicySubmission\n")


@pytest.fixture(scope="module")
def measured_doc():
    data = EVAL / "export_v2" / "pytests" / "data" / "readout_submitted_931bbf1.json.gz"
    return json.loads(gzip.decompress(data.read_bytes()))["document"]


# ---- the recogniser

def test_the_shipped_b2_form_is_recognised_and_nothing_else():
    # Fails if another spelling of the selector is admitted to the full board, or the shipped one is not.
    assert intake_v2.full_board_primitive_declared(source(MEASURED, B2_LINE))
    assert not intake_v2.full_board_primitive_declared(source(MEASURED))
    assert not intake_v2.full_board_primitive_declared(
        source(MEASURED, "def submittedPrimitive : Shor.PrimitiveSynthesis := .rossSelinger"))
    for other in ("private " + B2_LINE, "  " + B2_LINE, B2_LINE + " -- x\ndef y := submittedPrimitive",
                  "def submittedPrimitive : Shor.PrimitiveSynthesis :=\n  .catalyticB2"):
        assert not intake_v2.full_board_primitive_declared(source(MEASURED, other)), other
    outside = source(MEASURED).replace("end PolicySubmission\n", "end PolicySubmission\n" + B2_LINE + "\n")
    assert not intake_v2.full_board_primitive_declared(outside)


def test_adaptive_b3_on_the_full_board_is_refused_by_name():
    with pytest.raises(intake_v2.Refused) as caught:
        intake_v2.full_board_primitive_declared(source(MEASURED, B3_LINE))
    assert (caught.value.stage, caught.value.reason) == ("format", intake_v2.FULL_BOARD_B3_REFUSAL)
    assert caught.value.reason.startswith("R:exclusive:") and "deterministic T only" in caught.value.reason


# ---- the routes

def test_b2_on_the_readout_route_is_built_and_bound(measured_doc, tmp_path, monkeypatch):
    # Fails if the readout route refuses the shipped B2 form, or lets a doc whose selector differs through.
    doc = {**copy.deepcopy(measured_doc), "submitted_primitive": dict(B2)}
    monkeypatch.setattr(intake_v2, "forshor_build", lambda *a, **k: copy.deepcopy(doc))
    policy, printed = intake_v2.policy_from_lean(_eng(), source(MEASURED, B2_LINE),
                                                 Path("/nonexistent"), tmp_path, qualify_readout=True)
    assert printed["submitted_primitive"] == B2
    bad = {**copy.deepcopy(measured_doc), "submitted_primitive": dict(B2, backend="adaptive-b3")}
    monkeypatch.setattr(intake_v2, "forshor_build", lambda *a, **k: copy.deepcopy(bad))
    with pytest.raises(intake_v2.Refused, match="^format: R:exclusive"):
        intake_v2.policy_from_lean(_eng(), source(MEASURED, B2_LINE), Path("/nonexistent"), tmp_path, qualify_readout=True)
    none = copy.deepcopy(measured_doc)
    monkeypatch.setattr(intake_v2, "forshor_build", lambda *a, **k: copy.deepcopy(none))
    with pytest.raises(intake_v2.Refused, match=intake_v2.FULL_BOARD_PRIMITIVE_MISMATCH):
        intake_v2.policy_from_lean(_eng(), source(MEASURED, B2_LINE), Path("/nonexistent"), tmp_path, qualify_readout=True)


def test_every_other_route_keeps_the_standing_refusal(tmp_path, monkeypatch):
    # Fails if catalyticB2 on the full board widened the ordinary route: B2 there is still refused before any build, with the old message.
    monkeypatch.setattr(intake_v2, "forshor_build", lambda *a, **k: pytest.fail("built a refused source"))
    with pytest.raises(intake_v2.Refused, match=f"^format: {intake_v2.PRIMITIVE_SOURCE_REFUSAL}: line 4"):
        intake_v2.policy_from_lean(None, source(B2_LINE), Path("/nonexistent"), tmp_path)
    with pytest.raises(intake_v2.Refused, match="^format: R:exclusive"):
        intake_v2.policy_from_lean(None, source(MEASURED, B3_LINE), Path("/nonexistent"), tmp_path, qualify_readout=True)


def test_an_unshipped_b2_spelling_on_the_readout_route_keeps_the_old_refusal(tmp_path, monkeypatch):
    monkeypatch.setattr(intake_v2, "forshor_build", lambda *a, **k: pytest.fail("built a refused source"))
    with pytest.raises(intake_v2.Refused, match=f"^format: {intake_v2.PRIMITIVE_SOURCE_REFUSAL}"):
        intake_v2.policy_from_lean(None, source(MEASURED, "private " + B2_LINE), Path("/nonexistent"), tmp_path,
                                   qualify_readout=True)


def test_the_verifier_route_records_the_bound_primitive_and_strips_it_for_the_other_bindings(measured_doc, tmp_path,
                                                                                              monkeypatch):
    # Fails if the receipt does not carry the full-board evidence, or the comparator binding sees the primitive key.
    import export_v2.evidence
    from export_v2 import full_board_primitive as fbp
    eng = _eng()
    doc = {**copy.deepcopy(measured_doc), "submitted_primitive": dict(B2), "submitted_comparator": "HRS-PP-hybrid"}
    monkeypatch.setattr(intake_v2, "policy_from_lean",
                        lambda e, text, tree, wd, **kw: (intake_v2.policy_from_document(eng, measured_doc).to_json(), doc))
    monkeypatch.setattr(intake_v2, "bind_compiled_readout", lambda *a, **k: {"stub": True}, raising=False)
    import export_v2.readout_overlay as ro
    monkeypatch.setattr(ro, "bind_compiled_readout", lambda *a, **k: {"stub": True})
    monkeypatch.setattr(intake_v2, "bind_comparator", lambda P, printed, src: types.SimpleNamespace(
        evidence={"verdict": "A0", "primitiveSeen": "submitted_primitive" in printed}))
    monkeypatch.setattr(export_v2.evidence, "stomirror_from_envelope", lambda *a: ({"ok": True}, None))
    text = source(MEASURED, B2_LINE)
    out = intake_v2.verify_submission(None, lean_policy=text, login="t", tree=tmp_path, workdir=tmp_path / "w",
                                      forshor_tree=tmp_path, qualify_readout=True,
                                      run_mirror_fn=lambda *a, **k: {"record": {}}, log=lambda s: None)
    q = out["localFullBoardPrimitiveQualification"]
    assert q["primitive"] == "catalyticB2" and q["board"] == "full" and q["selection"] == B2
    assert q["pricingRule"] == fbp.RULE and q["ruleSha256"] == fbp.rule_fingerprint()
    assert out["localComparatorQualification"]["evidence"] == {"verdict": "A0", "primitiveSeen": False}


def test_a_full_board_primitive_receipt_is_not_published(measured_doc, tmp_path):
    # Fails if a primitive-bearing receipt reaches publication: the site's row and panel contract has no primitive field.
    v = {"printed": {**measured_doc, "submitted_primitive": dict(B2)}, "localFullBoardPrimitiveQualification": {}}
    with pytest.raises(intake_v2.Refused) as caught:
        intake_v2.publish_verification(v, login="t", pull=1, url="http://x", token="t", workdir=tmp_path,
                                       qualified_in_run=True)
    assert caught.value.stage == "format" and "primitive" in caught.value.reason


def _eng():
    from export_v2 import engine
    return engine.load()
