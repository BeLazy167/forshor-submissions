"""The rotation fallback at the intake: a rotation-fallback selection is admitted on the verifier route (split off, named in the receipt), and
refused by name at publication (an expected T count stays off ranked boards)."""
import copy
import gzip
import json
from pathlib import Path

import pytest

import intake_v2
from export_v2 import pricing, request

import _hybrid_support as S

DATA = Path(__file__).parent / "data"
SEL = "forshor.full-run-selection/v1"
BODY = "forshor.design-local/v1"
BANDED = {"backend": "ross_selinger", "target": "approximate", "max_error": "25e-5"}


def measured_doc(qft=None):
    compiled = json.loads(gzip.decompress((DATA / "readout_submitted_931bbf1.json.gz").read_bytes()))
    doc = copy.deepcopy(compiled["document"])
    if qft is not None:
        doc["submitted_full_run"] = {"schema": SEL, "design": {"schema": BODY, "qft": qft}}
    return doc


def test_the_measured_conversion_splits_the_rotations_and_converts_the_rest():
    sel, design = intake_v2.compiled_full_run(measured_doc({"data": {**BANDED, "rotation_backend": "fallback"}}),
                                              measured=True)
    assert design == {"data": BANDED}
    assert sel["design"]["qft"]["data"]["rotation_backend"] == "fallback"          # the selection itself is as printed
    _sel, design = intake_v2.compiled_full_run(measured_doc({"scratch": {"rotation_backend": "fallback"}}), measured=True)
    assert design is None                                                           # nothing left: the readout alone
    # a design without rotations converts exactly as before
    assert intake_v2.compiled_full_run(measured_doc({"data": BANDED}), measured=True)[1] == {"data": BANDED}


@pytest.mark.parametrize("qft,cls", [({"exponent": {"rotation_backend": "fallback"}}, "R:fallback-exponent"),
                                     ({"data": {"rotation_backend": "ross_selinger"}}, "R:fallback-value"),
                                     ({"work": {"backend": "catalytic", "target": "exact", "rotation_backend": "fallback"}},
                                      "R:fallback-catalytic")])
def test_what_the_split_cannot_name_is_refused_by_name(qft, cls):
    with pytest.raises(intake_v2.Refused, match=cls):
        intake_v2.compiled_full_run(measured_doc(qft), measured=True)


def test_the_hybrid_binding_reads_the_document_without_its_rotations():
    d = S.doc("B")
    d["submitted_full_run"] = {"schema": SEL, "design": {"schema": BODY, "qft": {
        "data": {"backend": "ross_selinger", "target": "exact", "rotation_backend": "fallback"},
        "comparator": {"rotation_backend": "fallback"}}}}
    stripped, rotations = intake_v2.fallback_rotations(d, hybrid=True)
    assert rotations == {"data": "fallback", "comparator": "fallback"}
    selection = intake_v2.compiled_comparator(stripped)
    assert selection["design"] == {"data": {"backend": "ross_selinger", "target": "exact"}}
    # without the split the binding refuses the unknown key, by name (unchanged)
    with pytest.raises(intake_v2.Refused, match="not a QFT choice ForShor prints"):
        intake_v2.compiled_comparator(d)
    d["submitted_full_run"]["design"]["qft"] = {"scratch": {"rotation_backend": "fallback"}}
    with pytest.raises(intake_v2.Refused, match="R:cmp-scratch-family"):
        intake_v2.fallback_rotations(d, hybrid=True)


def test_publication_refuses_by_name_what_the_split_cannot_name(monkeypatch, tmp_path):
    """A rotation fallback is published (`test_fallback_publication`); a selection the split cannot name is still
    refused at publication, by name, before anything is priced."""
    monkeypatch.setattr(pricing, "price_views", lambda *a, **kw: pytest.fail("a refusal must price nothing"))
    monkeypatch.setattr(request, "build_request", lambda *a, **kw: pytest.fail("a refusal must build no request"))
    v = {"printed": measured_doc({"exponent": {"rotation_backend": "fallback"}})}
    with pytest.raises(intake_v2.Refused, match="R:fallback-exponent"):
        intake_v2.publish_verification(v, login="tester", pull=7, url="http://x", token="t", workdir=tmp_path,
                                       head_sha="0" * 40, run_id="1", qualified_in_run=True, log=lambda s: None)
