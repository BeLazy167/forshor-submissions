"""A tree submission's publication seam: the verification record, its re-check, and the publish request built from it.

Short seam checks (no Lean, no STO run): the record comes from `verify.verify` with a scripted lake and a policy-check
envelope written for the bands, so every number in the request is the real pricing. `TREE_PUBLISH_OUT=path` also writes
the request, for a site-side round trip.
"""
from __future__ import annotations

import copy
import hashlib
import json
import os
import sys
from pathlib import Path

import pytest

EVALUATION = Path(__file__).resolve().parents[2]
REPO = EVALUATION.parent
for p in (EVALUATION, REPO):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

from tree_route import publish, starter, verify  # noqa: E402
from tree_route.tests.test_tree_route import FakeLake, document, fixture  # noqa: E402


def envelope_for(policy_json, model):
    """A policy-check envelope accepting `policy_json` at `model` (`export_v2.evidence.stomirror_from_envelope`'s shape)."""
    from export_v2.canon import policy_digest
    h = hashlib.sha256(json.dumps(policy_json, sort_keys=True).encode()).hexdigest()
    return {"schema": "forshor.mirror-evidence/v1", "harness": "check_banded_policy", "policyDigest": policy_digest(policy_json),
            "policyFile": {"sha256": h},
            "record": {"verdict": "accepted", "widths_rule": "exact", "target_width": model["n"], "mode": policy_json["mode"],
                       "bands": [{"threshold": b["threshold"], "k": b["k"]} for b in policy_json["bands"]], "policy_sha256": h},
            "tree": {"lean": model["lean"], "forshorPin": model["forshor"]["pin"], "stoBase": model["sto"]["commit"][:7]}}


def board_tables_field(rule=None):
    """`board_tables` as ForShor's TreePolicyMain prints it, for a palette of point rule `rule` (default general)."""
    from export_v2 import point_rule
    return {"point_rule": rule or point_rule.GENERAL, "theorem": point_rule.BOARD_TABLES,
            "statement": point_rule.BOARD_TABLES_STATEMENT,
            "checks": "every band's table passes STO's per-table contract without validPoint?"}


def evidence_for(raw, policy_json, model, out_dir):
    """The palette's evidence as `verify.bands_evidence` builds it: ForShor's kernel record for every palette, dyadic or
    not (`evidence.tree_general_envelope`, with the pin files of an STO tree at the model's pins written to a scratch
    directory)."""
    from export_v2 import evidence, point_rule, tree_overlay
    from export_v2.readout_overlay import VERIFIER_PIN
    from tree_route import lean_modules
    sto = Path(out_dir) / "sto"
    sto.mkdir(parents=True, exist_ok=True)
    (sto / "lean-toolchain").write_text(model["lean"] + "\n")
    (sto / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "ForShor", "rev": model["forshor"]["pin"]}]}))
    (sto / "PROVENANCE.md").write_text(f"upstream `main` at `{model['sto']['commit'][:7]}`\n")
    source = lean_modules.widths_source(2048, tree_overlay.width_code(raw, 2048))
    rule = point_rule.policy_rule(policy_json)
    kernel = point_rule.tree_kernel_block(board_tables_field(rule), VERIFIER_PIN,
                                          hashlib.sha256(source.encode()).hexdigest(), rule)
    return evidence.tree_general_envelope(policy_json, sto, Path(out_dir) / "evidence", kernel)


def record_for(tmp_path, raw, extra_doc=None):
    from export_v2 import epoch, point_rule
    model = epoch.model_of()
    doc = dict(document(raw), **(extra_doc or {}))
    doc["board_tables"] = board_tables_field(point_rule.policy_rule(publish.policy_json_of(raw)))
    lake = FakeLake(tmp_path / "tree", doc)
    source = starter.template(raw).encode("utf-8")
    v = verify.verify(source, forshor_tree=None, workdir=tmp_path / "work", lake=lake,
                      mirror_fn=lambda policy_json, *a, **k: evidence_for(raw, policy_json, model, tmp_path / "mirror"))
    v.update(login="someone", model=model, createdAt="2026-12-01T00:00:00Z")
    return v, model


def request_of(v, model):
    from export_v2.evidence import EvidenceStore
    checked = publish.check_record(v, model=model, store=EvidenceStore(envelope=v["envelope"]))
    head = "ab" * 20
    return publish.build_tree_request(v, checked, model=model, head_sha=head, pull_number=7, github_login="someone",
                                      run_id="1", submitted_at="2026-12-01T00:00:00Z", evaluated_at="2026-12-01T00:00:00Z",
                                      archive_commit="0" * 40, accepted_ids=[head], number=1, evaluation_key="e" * 64,
                                      base_generation="")


@pytest.mark.slow
def test_a_tree_record_is_publishable_and_its_request_ranks_its_numbers(tmp_path):
    raw = fixture("ref_mixed")["raw"]
    v, model = record_for(tmp_path, raw)
    assert v["status"] == "success" and v["publishable"], v.get("detail")
    req = request_of(v, model)
    assert {(p["board"], p["delta"]) for p in req["priced"]} == {(b, d) for b in ("pp", "full")
                                                                for d in ("1e-2", "3e-4", "1e-4", "1e-6")}
    pp = next(p for p in req["priced"] if p["board"] == "pp" and p["delta"] == "1e-2")
    rec = fixture("ref_mixed")["recorded"]
    assert pp["row"]["T"] == rec["priced"][0]["T"] and pp["row"]["qubits"] == rec["qubits"] == 4213
    assert pp["panel"]["qubitsLabel"].startswith("live-qubit peak (kernel-checked")
    assert pp["panel"]["tree"]["root"]["kind"] == "node" and pp["row"]["trust"]["stoMirror"] == "accepted"
    # a dyadic palette is the kernel's too, never STO's band-ladder threshold rule
    assert v["envelope"]["harness"] == "forshor_tree_check"
    assert pp["panel"]["verification"]["stoMirror"]["pointRule"] == "dyadic-sto"
    full = next(p for p in req["priced"] if p["board"] == "full" and p["delta"] == "1e-2")
    assert "kernel-checked" in full["panel"]["fullRun"]["qubitsLabel"] and full["panel"]["fullRun"]["toffoli"] > 0
    # the full board's Q is the balanced circuit's, proved for this tree (TreePolicyFullQubits.fullQubits)
    proof = full["panel"]["tree"]["fullQubitsProof"]
    assert proof["theorem"] == "TreePolicyFullQubits.fullQubits" and proof["extra"] == 416
    assert full["panel"]["fullRun"]["qubits"] == 4095 + 8795 + 416 == 13306
    assert "fullQubitsProof" not in pp["panel"]["tree"]
    assert set(full["panel"]["fullRun"]["crossChecks"]) == {"leanGridLeaf", "literalLean", "forshorScanIr"}
    assert full["row"]["qubits"] == full["panel"]["fullRun"]["qubits"]
    if os.environ.get("TREE_PUBLISH_OUT"):
        Path(os.environ["TREE_PUBLISH_OUT"]).write_text(json.dumps({"tree": req, "band": band_request(model)}))


def band_request(model):
    """The publish request of the tree's bands as a band policy, at the same epoch: the rows a tree ranks among."""
    from export_v2 import request
    from export_v2.evidence import EvidenceStore
    policy = publish.policy_json_of(fixture("ref_mixed")["raw"])
    head = "cd" * 20
    return request.build_request(policy, model=model, store=EvidenceStore(envelope=envelope_for(policy, model)),
                                 head_sha=head, pull_number=8, github_login="other", run_id="2",
                                 submitted_at="2026-11-30T00:00:00Z", evaluated_at="2026-11-30T00:00:00Z",
                                 archive_commit="0" * 40, accepted_ids=[head], number=1, evaluation_key="f" * 64,
                                 base_generation="")


@pytest.mark.slow
def test_a_non_dyadic_tree_publishes(tmp_path):
    raw = fixture("anneal_free_min_qt")["raw"]
    v, model = record_for(tmp_path, raw)
    assert v["status"] == "success" and v["claim"]["pointRule"] == "general-kernel"
    assert v["envelope"]["harness"] == "forshor_tree_check"
    pp = request_of(v, model)["priced"][0]
    assert pp["panel"]["verification"]["stoMirror"]["pointRule"] == "general-kernel"
    assert pp["row"]["qubits"] == fixture("anneal_free_min_qt")["recorded"]["qubits"]


@pytest.mark.slow
def test_a_proved_q_without_its_proof_module_is_refused(tmp_path):
    """Negative control: the row presents the PhaseProduct board's Q as kernel-checked, so a record without the module
    that proves it, or whose module states another number, is refused by name."""
    from export_v2.evidence import EvidenceStore
    v, model = record_for(tmp_path, fixture("ref_mixed")["raw"])
    store = EvidenceStore(envelope=v["envelope"])
    bare = copy.deepcopy(v)
    del bare["qubitsProof"]
    with pytest.raises(publish.TreeRefused, match="proof module"):
        publish.check_record(bare, model=model, store=store)
    other = copy.deepcopy(v)
    other["qubitsProof"]["extra"] -= 1
    with pytest.raises(publish.TreeRefused, match="does not state"):
        publish.check_record(other, model=model, store=store)
    no_full = copy.deepcopy(v)
    del no_full["fullQubitsProof"]
    with pytest.raises(publish.TreeRefused, match="full-board Q"):
        publish.check_record(no_full, model=model, store=store)
    other_full = copy.deepcopy(v)
    other_full["fullQubitsProof"]["extra"] += 1
    with pytest.raises(publish.TreeRefused, match="does not state"):
        publish.check_record(other_full, model=model, store=store)
    no_evidence = copy.deepcopy(v)
    with pytest.raises(publish.TreeRefused, match="policy-check evidence"):
        publish.check_record(no_evidence, model=model, store=EvidenceStore(envelope=None))


@pytest.mark.slow
def test_a_tree_prices_an_approximate_qft_driver_and_does_not_publish_it(tmp_path):
    """The driver drop-in: a tree's printed `submitted_aqft_driver` (TreePolicyMain attests it as PolicyMain does) is
    priced on every full panel from the tree's own products (`arithmeticCT`) and indexed as the archive's `aqft`. It is
    not published: the driver's theorems are proved over a band policy only (`intake_v2.TREE_AQFT_LOCAL_ONLY`)."""
    import intake_v2
    from export_v2 import request
    from export_v2.aqft_overlay import SCHEMA
    driver = {"schema": SCHEMA, "work": {"choice": "arithmeticCT", "t": 85}, "dataCarry": {"choice": "directCT", "t": 85}}
    raw = fixture("ref_mixed")["raw"]
    v, model = record_for(tmp_path, raw, {"submitted_aqft_driver": driver})
    assert v["status"] == "success", v.get("detail")
    req = request_of(v, model)
    assert req["archive"]["aqft"] == driver
    request.check_archive_aqft(req)
    full = [p for p in req["priced"] if p["board"] == "full"]
    assert len(full) == 4 and all({r["role"]: r["choice"] for r in p["panel"]["fullRun"]["aqft"]["roles"]} ==
                                  {"work": "arithmeticCT", "dataCarry": "directCT"} for p in full)
    plain, _ = record_for(tmp_path / "plain", raw)
    base = next(p for p in request_of(plain, model)["priced"] if p["board"] == "full" and p["delta"] == "1e-2")
    assert next(p for p in full if p["delta"] == "1e-2")["row"]["T"] < base["row"]["T"]
    with pytest.raises(intake_v2.Refused, match="priced locally only"):
        intake_v2.publish_tree_verification(v, login="someone", pull=7,
                                            url="http://publisher.invalid", token="t")
    bad = dict(driver, work={"choice": "arithmeticCT", "t": 0})
    v_bad, _ = record_for(tmp_path / "bad", raw, {"submitted_aqft_driver": bad})
    from intake_v2 import Refused
    with pytest.raises(Refused, match="R:aqft-parameter"):
        request_of(v_bad, model)


def test_the_kernel_record_names_the_palette_s_own_point_rule():
    """A tree's palette is the kernel's whatever its points; the record must name the palette's own rule."""
    from export_v2 import point_rule
    pin, sha = "a" * 40, "b" * 64
    for rule in (point_rule.DYADIC, point_rule.GENERAL):
        assert point_rule.tree_kernel_block(board_tables_field(rule), pin, sha, rule)["theorems"] == \
            list(point_rule.TREE_THEOREMS)
    with pytest.raises(point_rule.PointRuleError, match="point rule"):
        point_rule.tree_kernel_block(board_tables_field(point_rule.GENERAL), pin, sha, point_rule.DYADIC)
    with pytest.raises(point_rule.PointRuleError, match="no board_tables"):
        point_rule.tree_kernel_block(None, pin, sha, point_rule.DYADIC)

