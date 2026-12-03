"""A tree is verified and published from the document ForShor itself printed for it.

`test_tree_publication` answers the verification's `lake exe` with a scripted document. These cases answer it with a RECORDED
real print: `lake exe forshor_tree_policy_submission 2048` run in a ForShor checkout on the case's own tree source
(`prints/<case>.print.json.gz`, with `<case>.meta.json` naming the ForShor commit and the source's sha256). Everything after
the print is the real route: the document's binding to the tree, the hybrid's census and its `lowerer` record, the
pool rule, the pricing, the request and its archive axes, through the real verification and the real publication function.
Only the build and the kernel stages after the print (the audit and proof modules), the policy check's record and the
publisher are stood in for.

A print is stale when the case's source changes: the test then fails on the source's digest, and the print is re-recorded.
"""
from __future__ import annotations

import gzip
import hashlib
import json
from pathlib import Path

import pytest

from export_v2 import pp_provider
from tree_route.tests import test_tree_publication as P

pytestmark = [pytest.mark.slow, pytest.mark.skipif(bool(pp_provider.TreeProvider.awaiting_proofs),
                                                  reason="a selector's proofs are still awaited: the tree is refused by name")]

PRINTS = Path(__file__).resolve().parent / "prints"
RECORDED = sorted(p.name.removesuffix(".meta.json") for p in PRINTS.glob("*.meta.json")) if PRINTS.is_dir() else []


def recorded(case):
    meta = json.loads((PRINTS / f"{case}.meta.json").read_text())
    return meta, json.loads(gzip.decompress((PRINTS / f"{case}.print.json.gz").read_bytes()))


def test_a_real_print_is_recorded_for_every_selector_that_needs_the_lowerer_record():
    assert {"hybrid-measured", "hybrid-coherent", "hybrid-driver", "hybrid-mixed", "driver"} <= set(RECORDED)


@pytest.mark.parametrize("case", RECORDED)
def test_a_real_print_is_verified_and_published_as_a_band_policy_is(case, tmp_path, monkeypatch):
    meta, printed = recorded(case)
    raw, source = P.case_source(case)
    assert meta["sourceSha256"] == hashlib.sha256(source.encode()).hexdigest(), \
        "the case's source changed: record its print again"
    assert printed["raw"] == raw
    v, model, axes = P.run(case, tmp_path, monkeypatch, printed=printed)
    P.assert_published_as_a_band_policy_is(v, model, axes, monkeypatch)


@pytest.mark.parametrize("case", [c for c in RECORDED if "hybrid" in c])
def test_the_panel_cites_the_lowerer_record_as_ForShor_printed_it(case, tmp_path, monkeypatch):
    from export_v2 import mapping
    from tree_route.tests.test_tree_publish import published
    _, printed = recorded(case)
    v, model, _ = P.run(case, tmp_path, monkeypatch, printed=printed)
    request, _ = published(v, model, monkeypatch)
    full = next(p for p in request["priced"] if p["board"] == "full" and p["delta"] == mapping.HYBRID_DELTA)
    cited = full["panel"]["fullRun"]["hybrid"]["evidence"]["lowerer"]
    assert cited == printed["hybrid"]["lowerer"]
    assert cited["kind"] == "tree" and cited["instance"].endswith(".ofTree")
    assert ("driver" in cited["theorems"]) == ("submitted_aqft_driver" in printed)


@pytest.mark.parametrize("case", [c for c in RECORDED if "hybrid" in c])
def test_a_hybrid_tree_ranks_its_own_q_and_names_no_proof_of_the_reference_circuits(case, tmp_path, monkeypatch):
    """The kernel proves the plain balanced reference circuit's peak (the verification record carries that module), and the hybrid
    prices another circuit: the ranked Q is the hybrid's, labelled as a band policy's hybrid Q is, and the reference number
    (xW + 8795 + extra) is not presented as it."""
    from export_v2 import mapping
    from tree_route.tests.test_tree_publish import published
    _, printed = recorded(case)
    v, model, _ = P.run(case, tmp_path, monkeypatch, printed=printed)
    extra = v["fullQubitsProof"]["extra"]
    request, _ = published(v, model, monkeypatch)
    for p in (p for p in request["priced"] if p["board"] == "full"):
        f = p["panel"]["fullRun"]
        assert "hybrid" in f and p["row"]["qubits"] == f["hybrid"]["qubits"] != 4095 + 8795 + extra
        assert "fullQubitsProof" not in p["panel"]["tree"]
        assert f["qubitsLabel"] == mapping.peak_label(False) and "TreePolicyFullQubits" not in f["qubitsRule"]
