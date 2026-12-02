"""A rotation-fallback result is PUBLISHED as an expected T. `request` prices it at DESIGN_DELTA as
`fullRun.expected` (`expected_t`), `mapping` ranks it and marks the row `tKind: "expected"`; every other panel is the
deterministic panel it always was.

WHAT IS REAL: `data/fallback_seam_reference.json.gz`, printed by `lake exe forshor_policy_submission --balanced --readout
submitted` at a development build of ForShor on the shipped template plus a data rs/approximate family with
`dataRotations` and `scratchRotations := fallback`, and its Lean source; the recorded hybrid
export B and its source (`test_hybrid_publication`). STOOD IN FOR: the STO mirror record (as there). The B case's
`comparatorRotations` selection and declaration are ADDED (ForShor prints exactly that key for it; PolicyTests pins it).
"""
from __future__ import annotations

import gzip
import hashlib
import json
from pathlib import Path

import pytest

import intake_v2
from export_v2 import canon, comparator_overlay, expected_t, mapping, readout_overlay, request

import _hybrid_support as S
import test_hybrid_publication as H

DATA = Path(__file__).parent / "data"
SEAM_SHA256 = {"json": "0c4cf18968ed1a4a575b19a0ee87bca2dd5d031de5ec97c56fb4a6cf3cbb93dc",
               "lean": "8bd2bc85ed1e926ec005e843a92fbbd7d3e071e8fd209dfb2316d850c4c9720f"}
MEASURED = json.loads(gzip.decompress((DATA / "readout_submitted_931bbf1.json.gz").read_bytes()))


def seam():
    raw = gzip.decompress((DATA / "fallback_seam_reference.json.gz").read_bytes())
    src = gzip.decompress((DATA / "fallback_seam_reference.Policy.lean.gz").read_bytes())
    assert hashlib.sha256(raw).hexdigest() == SEAM_SHA256["json"]
    assert hashlib.sha256(src).hexdigest() == SEAM_SHA256["lean"]
    return json.loads(raw), src


ctx = H.ctx


def strip(item):
    return {**item, "panel": {**item["panel"], "verification": None}}


@pytest.fixture(scope="module")
def reference(ctx):
    doc, src = seam()
    pj = H.policy_json_of(ctx, doc)
    fallback = json.loads(json.dumps(request.build_measured_request(
        pj, compiled=doc, verifier_pin=readout_overlay.VERIFIER_PIN, lean_source=src, **ctx["common"])))
    alone = json.loads(json.dumps(request.build_measured_request(
        H.policy_json_of(ctx, MEASURED["document"]), compiled=MEASURED["document"], verifier_pin=readout_overlay.VERIFIER_PIN,
        lean_source=MEASURED["source"].encode(), **ctx["common"])))
    return fallback, alone


@pytest.mark.slow
def test_the_reference_publishes_its_fallback_as_an_expected_t_at_the_design_delta_only(reference):
    fallback, alone = reference
    carrying = [(p["board"], p["delta"]) for p in fallback["priced"] if "expected" in (p["panel"].get("fullRun") or {})]
    assert carrying == [("full", mapping.DESIGN_DELTA)]
    for mine, theirs in zip(fallback["priced"], alone["priced"]):
        if (mine["board"], mine["delta"]) == ("full", mapping.DESIGN_DELTA):
            run, row = mine["panel"]["fullRun"], mine["row"]
            e = run["expected"]
            assert row["tKind"] == "expected" and (row["T"], row["qubits"]) == (e["T"], e["qubits"])
            assert (e["baseT"], e["baseQubits"]) == (run["readoutQft"]["T"], run["readoutQft"]["qubits"])
            assert e["methods"] == ["rotation-fallback"] and [t["scope"] for t in e["terms"]] == ["qft:data", "qft:scratch"]
            assert e["T"] < e["baseT"] and e["qubits"] == e["baseQubits"] + 1
            assert list(row) == ["rowId", "origin", "name", "T", "tKind", "qubits", "ladder", "ladderLabel", "createdAt",
                                 "pullRequestUrl", "submissionId", "trust", "detail"]
        else:
            # the design-free panels: what the same policy's readout-only request publishes, byte for byte
            assert "tKind" not in mine["row"]
            assert canon.sha256_hex(strip(mine)) == canon.sha256_hex(strip(theirs)), (mine["board"], mine["delta"])


def hybrid_fallback():
    doc, text = S.raw("B"), H.source("B").decode()
    doc["submitted_full_run"] = {"schema": "forshor.full-run-selection/v1", "design": {
        "schema": "forshor.design-local/v1", "qft": {"comparator": {"rotation_backend": "fallback"}}}}
    anchor = "import ForShor.ShorVerification.Framework.ComparatorChoice\n"
    text = text.replace(anchor, anchor + "import ForShor.ShorVerification.Framework.FullRunDesign\n", 1)
    body, tail = text.rsplit("\n\nend PolicySubmission", 1)
    decl = "def submittedFullRunDesign : Shor.FullRunDesign := { comparatorRotations := some .fallback }"
    return doc, (body + "\n" + decl + "\n\nend PolicySubmission" + tail).encode()


@pytest.mark.slow
def test_a_hybrid_publishes_its_fallback_beside_its_own_price(ctx):
    doc, text = hybrid_fallback()
    mine = H.hybrid_request(ctx, "B", doc=doc, text=text)
    plain = H.hybrid_request(ctx, "B")
    for a, b in zip(mine["priced"], plain["priced"]):
        if (a["board"], a["delta"]) == ("full", mapping.DESIGN_DELTA):
            run, row = a["panel"]["fullRun"], a["row"]
            e = run["expected"]
            # the deterministic hybrid price, unchanged (its evidence names this document's source)
            assert H.price_of(run["hybrid"]) == H.price_of(b["panel"]["fullRun"]["hybrid"])
            assert (e["baseT"], e["baseQubits"]) == (run["hybrid"]["T"], run["hybrid"]["qubits"])
            assert row["tKind"] == "expected" and row["T"] == e["T"] and e["terms"][0]["scope"] == "qft:comparator"
        else:
            assert "tKind" not in a["row"]
            if a["board"] == "full":
                fa, fb = a["panel"]["fullRun"], b["panel"]["fullRun"]
                assert "expected" not in fa and H.price_of(fa["hybrid"]) == H.price_of(fb["hybrid"])
                assert a["row"] == b["row"]
            else:
                assert canon.sha256_hex(strip(a)) == canon.sha256_hex(strip(b)), (a["board"], a["delta"])


def test_a_tampered_expected_block_is_not_ranked():
    base = {"T": 100.0, "qubits": 10}
    t = expected_t.term(method="rotation-fallback", scope="qft:data", sites=5, T=-20.0, qubits=1, rule="r",
                        ruleSha256="a" * 64, basis="b")
    full = {"T": 100.0, "qubits": 10, "expected": expected_t.compose(base, [t])}
    assert mapping.ranked_price_of(full)["T"] == 80.0 and mapping.ranked_price_of(full)["qubits"] == 11
    for key, value in (("T", 79.0), ("qubits", 12), ("baseT", 101.0), ("methods", ["adaptive-b3"])):
        bad = {**full, "expected": {**full["expected"], key: value}}
        with pytest.raises(ValueError, match="expected"):
            mapping.ranked_price_of(bad)
    with pytest.raises(ValueError, match="not one of"):
        expected_t.term(method="other", scope="s", sites=1, T=0.0, qubits=0, rule="r", ruleSha256="a" * 64, basis="b")


def test_without_an_expected_block_nothing_moves():
    full = {"T": 1.0, "qubits": 10, "readout": {"T": 2.0, "qubits": 11}}
    assert mapping.ranked_price_of(full) == {"T": 2.0, "qubits": 11}
