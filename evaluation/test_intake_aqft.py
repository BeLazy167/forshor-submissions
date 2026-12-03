"""The intake binds `submitted_aqft_driver` (`intake_v2.aqft_declared`, `check_aqft_binding`, `compiled_aqft`,
`aqft_folded`), checks it by ForShor's rule names, records it on the verifier route and keeps publication closed.

The two documents are the ones ForShor printed in the driver's end-to-end runs; the compile step is
stubbed to return them, as `test_intake_comparator.py` does."""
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

DATA = EVAL / "export_v2" / "pytests" / "data"
HEAD = ('import ForShor.ShorVerification.Framework.ToomCookTable\nimport ForShor.ShorVerification.Framework.Policy\n'
        'import ForShor.ShorVerification.Submission.Decide\nimport ForShor.ShorVerification.Framework.AqftDriver\n')
MEASURED = 'def submittedDesign : Shor.SubmissionDesign := { readout := .semiclassical }\n'
REF_DECL = 'def submittedAqftDriver : Shor.AqftDriver := { work := .directCT 85, dataCarry := .classic 60 }\n'
HYB_DECL = ('def submittedComparator : Shor.ComparatorChoice := .hrsPPHybrid\n'
            'def submittedAqftDriver : Shor.AqftDriver := { work := .directCT 85, dataCarry := .arithmeticCT 85 }\n')


def source(body):
    return f'{HEAD}namespace PolicySubmission\n{body}def points := #[1, 2, 3]\nend PolicySubmission\n'


def doc(name):
    return json.loads(gzip.decompress((DATA / name).read_bytes()))


@pytest.fixture(scope="module")
def ref_doc():
    return doc("aqft_reference_driver_A.json.gz")


@pytest.fixture(scope="module")
def hyb_doc():
    return doc("aqft_hybrid_driver_B.json.gz")


def test_declared_and_bound(ref_doc, hyb_doc):
    assert intake_v2.aqft_declared(source(MEASURED + REF_DECL)) is True
    assert intake_v2.aqft_declared(source(MEASURED + 'def submittedAqftDriver : Shor.AqftDriver := { }\n')) is False
    assert intake_v2.aqft_declared(source('')) is False
    intake_v2.check_aqft_binding(ref_doc, True)
    intake_v2.check_aqft_binding(intake_v2.without_aqft(ref_doc), False)
    for document, declared in ((ref_doc, False), (intake_v2.without_aqft(ref_doc), True)):
        with pytest.raises(intake_v2.Refused, match=intake_v2.AQFT_BINDING_MISMATCH):
            intake_v2.check_aqft_binding(document, declared)
    with pytest.raises(intake_v2.Refused, match="submittedAqftDriver is not accepted as written"):
        intake_v2.aqft_declared(source(MEASURED + 'def submittedAqftDriver : Shor.AqftDriver := { work := .classic m }\n'))


def test_compiled_driver_on_both_multiplications(ref_doc, hyb_doc):
    assert intake_v2.compiled_aqft(ref_doc) == ref_doc["submitted_aqft_driver"]
    assert intake_v2.compiled_aqft(hyb_doc) == hyb_doc["submitted_aqft_driver"]
    assert intake_v2.compiled_aqft(intake_v2.without_aqft(ref_doc)) is None
    folded = intake_v2.aqft_folded(hyb_doc)
    assert folded["submitted_hybrid_approx_ct"] == hyb_doc["hybrid"]["approx_ct"]
    assert intake_v2.compiled_comparator(folded)["approx_ct"] == {
        "t1": {"cut": "leading_bit", "t": 85}, "t5": {"cut": "leading_bit", "t": 85}, "t2": {"cut": "truncated", "t": 85}}
    assert intake_v2.aqft_folded(ref_doc) is ref_doc


@pytest.mark.parametrize("change, cls", [
    ({"work": {"choice": "directCT", "t": 0}}, "R:aqft-parameter"),
])
def test_reference_cells_refused_by_name(ref_doc, change, cls):
    bad = {**ref_doc, "submitted_aqft_driver": {**ref_doc["submitted_aqft_driver"], **change}}
    with pytest.raises(intake_v2.Refused, match=cls):
        intake_v2.compiled_aqft(bad)
    # item 6: a design on the other families is admitted; one on a driver role is refused by ForShor's name
    def full_run(qft):
        return {"schema": "forshor.full-run-selection/v1", "design": {"schema": "forshor.design-local/v1", "qft": qft}}
    ok = {**ref_doc, "submitted_full_run": full_run({"scratch": {"backend": "catalytic", "target": "exact"}})}
    assert intake_v2.compiled_aqft(ok) == ref_doc["submitted_aqft_driver"]
    with pytest.raises(intake_v2.Refused, match="R:aqft-stacked"):
        intake_v2.compiled_aqft({**ref_doc, "submitted_full_run": full_run({"work": {"backend": "catalytic", "target": "exact"}})})


def _design(**body):
    return {"schema": "forshor.full-run-selection/v1", "design": {"schema": "forshor.design-local/v1", **body}}


@pytest.mark.parametrize("body, cls", [
    ({"phase_product": {"step2": {"backend": "catalytic", "max_error": "1e-3"}}}, "R:aqft-catalytic-step"),
    ({"synthesis": {"global": "fallback"}}, "R:aqft-synthesis"),
    ({"qft": {"scratch": {"rotation_backend": "direct"}}}, "R:aqft-synthesis"),
    ({"phase_product": {"step5": {"backend": "mixed_fallback"}}}, "R:aqft-synthesis"),
])
def test_a_driver_beside_a_catalytic_step_or_a_synthesis_method_is_refused_by_name(ref_doc, hyb_doc, body, cls):
    """ForShor's `aqftCatalyticStep` / `aqftSynthesis`: each divides the run's pool by its own rule, so neither is priced
    beside the reference multiplication's driver; the explicit Ross-Selinger backend (the default) is admitted. On the
    hybrid the driver is its cuts, so a catalytic step is still refused there and a synthesis method is not (below)."""
    for document in (ref_doc, hyb_doc):
        if document is hyb_doc and ("qft" in body or cls == "R:aqft-synthesis"):
            continue                                    # the hybrid has no scratch family; its methods are admitted
        with pytest.raises(intake_v2.Refused, match=cls):
            intake_v2.compiled_aqft({**document, "submitted_full_run": _design(**body)})
    ok = {**ref_doc, "submitted_full_run": _design(qft={"scratch": {"rotation_backend": "ross_selinger"}})}
    intake_v2.check_aqft_beside(ok)


@pytest.mark.parametrize("body", [{"synthesis": {"global": "fallback"}},
                                  {"qft": {"comparator": {"rotation_backend": "mixed_fallback"}}},
                                  {"phase_product": {"step5": {"backend": "mixed_fallback"}}}])
def test_a_driver_on_the_hybrid_is_admitted_beside_a_synthesis_method(hyb_doc, body):
    selected = {**hyb_doc, "submitted_full_run": _design(**body)}
    assert intake_v2.compiled_aqft(selected) == hyb_doc["submitted_aqft_driver"]


def test_hybrid_cells_refused_by_name(hyb_doc):
    for change, cls in (({"scratch": {"choice": "directCT", "t": 3}}, "R:aqft-hybrid-scratch"),):
        bad = {**hyb_doc, "submitted_aqft_driver": {**hyb_doc["submitted_aqft_driver"], **change}}
        with pytest.raises(intake_v2.Refused, match=cls):
            intake_v2.compiled_aqft(bad)
    own = {"schema": "forshor.hybrid-approx-ct/v2", "t2": {"cut": "truncated", "t": 9}}
    with pytest.raises(intake_v2.Refused, match="R:aqft-stacked"):
        intake_v2.compiled_aqft({**hyb_doc, "submitted_hybrid_approx_ct": own})


@pytest.mark.parametrize("body, name", [(MEASURED + REF_DECL, "aqft_reference_driver_A.json.gz"),
                                        (MEASURED + HYB_DECL, "aqft_hybrid_driver_B.json.gz")])
def test_policy_from_lean_admits_the_emitted_documents(body, name, tmp_path, monkeypatch):
    """The compile step's checks on the real printed documents: the driver binds on the measured route, and the source
    is refused before any build on a route without the readout."""
    printed = doc(name)
    monkeypatch.setattr(intake_v2, "forshor_build", lambda *a, **k: printed)
    from export_v2 import engine
    eng = engine.load()
    policy_json, out = intake_v2.policy_from_lean(eng, source(body), tmp_path, tmp_path, qualify_readout=True)
    assert out is printed and policy_json["bands"]
    monkeypatch.setattr(intake_v2, "forshor_build", lambda *a, **k: pytest.fail("built a refused source"))
    with pytest.raises(intake_v2.Refused, match="requires|readout"):
        intake_v2.policy_from_lean(eng, source(body), tmp_path, tmp_path)


def test_an_unqualified_driver_receipt_is_not_published(ref_doc, tmp_path):
    """Publication lifts the blanket refusal for qualified receipts only (`export_v2/pytests/test_aqft_publication.py`);
    a receipt without the readout route's driver record is refused by name."""
    with pytest.raises(intake_v2.Refused) as caught:
        intake_v2.publish_verification({"printed": ref_doc}, login="t", pull=1, url="http://x", token="t",
                                       workdir=tmp_path, qualified_in_run=True)
    assert (caught.value.stage, caught.value.reason) == (
        "format", f"{intake_v2.AQFT_PUBLICATION_REFUSAL}: {intake_v2.AQFT_RECEIPT_UNQUALIFIED}")
