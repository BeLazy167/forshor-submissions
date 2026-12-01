"""The back-compatible readout pin rule (`export_v2/readout_pins.py`, `recorded-readout-evidence-v1`).

Fixture: one measured receipt as archived on `origin/submission-results` 9904f4a
(`results/policy-submissions/7ad16dbe4eaf.../verification.json` and its `Policy.lean`, gzip -9n), verified at the
earlier pin (verifierPin 3a2b878, ruleSha256 892db5df) with a full-run design. Both ways: the archived receipt is
admitted as stored evidence and prices exactly as the earlier publisher priced it; a new verification naming the old
pair, an unknown pair, and evidence never archived are refused. Each test names the production change that fails it.

    python -m pytest export_v2/pytests/test_readout_pins.py -q --runslow     (from evaluation/)
"""
import copy
import gzip
import hashlib
import json
from pathlib import Path
import sys

import pytest

EVAL = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(EVAL))
import intake_v2  # noqa: E402
from export_v2 import engine, readout_overlay, readout_pins  # noqa: E402
from export_v2.canon import canonical_json  # noqa: E402

DATA = Path(__file__).parent / "data"
HEAD = "7ad16dbe4eaf2a4751d40aa2a966631e727812ba"
OLD = ("3a2b878c7e6194e182e10ad9bc06dec90e027a06", "892db5df3fba435e93509499862f804dc95d65faaa21aace116775f735f70903")
NEW = ("96a6058bfa6a26003b484bbdbb069c27fe761960", "f6e293a2778aab22eb61878397f26b2d46f9a4e791791d3ed8f6d15f01135f94")
#: canonical sha256 of `request["priced"]` (rows and panels, every board and delta) for this receipt, as the earlier
#: publisher (forshor-submissions 471ba21 at ForShor 3a2b878) priced it offline (its recorded pricing of head
#: 7ad16dbe4eaf): the archived receipt must still price to exactly these bytes.
PRE_E10_PRICED_SHA256 = "26da4de9bc1af2618697cc4e5e80a1a4af03f384062f279c7d3ab1359d3d727b"


@pytest.fixture(scope="module")
def archived():
    v = json.loads(gzip.decompress((DATA / f"archived_measured_{HEAD[:12]}.verification.json.gz").read_bytes()))
    lean = gzip.decompress((DATA / f"archived_measured_{HEAD[:12]}.Policy.lean.gz").read_bytes())
    assert hashlib.sha256(lean).hexdigest() == v["leanSha256"]
    v["leanSource"] = lean.decode("utf-8")              # the archive strips it (`archive_policy.py`); restored by digest
    return v


@pytest.fixture(scope="module")
def policy(archived):
    return engine.load().tables.Policy.from_json(intake_v2.normalise(archived["policy"]))


def test_the_two_pairs():
    # Fails if the current pin or readout rule moves without this literal, or the recorded pair is edited.
    assert readout_pins.current_pair() == NEW
    assert set(readout_pins.RECORDED_READOUT_PAIRS) == {OLD}
    assert len(readout_pins.RECORDED_READOUT_EVIDENCE) == 8


def test_the_archived_receipt_names_the_old_pair_and_is_a_recorded_evidence(archived):
    evidence = archived["localReadoutQualification"]["evidence"]
    assert readout_pins.pair_of(evidence) == OLD
    assert readout_pins.evidence_sha256(evidence) in readout_pins.RECORDED_READOUT_EVIDENCE


def test_an_archived_receipt_is_admitted_as_stored_evidence(archived, policy):
    # Fails if the publisher stops accepting a receipt archived before the pin move, or admits it with its pair
    # rewritten (the published panels would then no longer match the archive).
    readout = intake_v2.bind_measured_readout(archived, policy, archived["printed"], stored=True)
    assert readout == archived["localReadoutQualification"]["evidence"]
    assert readout_pins.pair_of(readout) == OLD


def test_a_new_verification_claiming_the_old_pair_is_refused(archived, policy):
    # Fails if a verification made in this run (`qualified_in_run`, `stored=False`) may name the earlier pin.
    with pytest.raises(intake_v2.Refused) as caught:
        intake_v2.bind_measured_readout(archived, policy, archived["printed"], stored=False)
    assert (caught.value.stage, caught.value.reason) == ("forshor", readout_pins.RECORDED_ONLY)


@pytest.mark.parametrize("pair", [("0" * 40, OLD[1]), (OLD[0], "0" * 64), (NEW[0], OLD[1]), (OLD[0], NEW[1])])
def test_an_unknown_pair_is_refused_with_the_standing_message(archived, policy, pair):
    # Fails if any pair other than the current and the recorded one is admitted, mixed halves included.
    v = copy.deepcopy(archived)
    v["localReadoutQualification"]["evidence"].update(verifierPin=pair[0], ruleSha256=pair[1])
    for stored in (True, False):
        with pytest.raises(intake_v2.Refused) as caught:
            intake_v2.bind_measured_readout(v, policy, v["printed"], stored=stored)
        assert caught.value.reason == readout_pins.NOT_BOUND == \
            "the qualified readout evidence does not bind this source and this verifier"


def test_old_pair_evidence_that_was_never_archived_is_refused(archived, policy, monkeypatch):
    # Fails if the recorded pair alone (without the archived-evidence ledger) admits a receipt.
    monkeypatch.setattr(readout_pins, "RECORDED_READOUT_EVIDENCE", frozenset())
    with pytest.raises(intake_v2.Refused) as caught:
        intake_v2.bind_measured_readout(archived, policy, archived["printed"], stored=True)
    assert caught.value.reason == readout_pins.RECORDED_ONLY


def test_old_pair_evidence_that_binds_another_source_is_refused(archived, policy, monkeypatch):
    # Fails if condition 4 is dropped: an archived-looking evidence must still equal the re-derived one but for the pin.
    v = copy.deepcopy(archived)
    v["localReadoutQualification"]["evidence"]["sourceSha256"] = "0" * 64
    monkeypatch.setattr(readout_pins, "RECORDED_READOUT_EVIDENCE",
                        readout_pins.RECORDED_READOUT_EVIDENCE | {readout_pins.evidence_sha256(v["localReadoutQualification"]["evidence"])})
    with pytest.raises(intake_v2.Refused) as caught:
        intake_v2.bind_measured_readout(v, policy, v["printed"], stored=True)
    assert caught.value.reason == readout_pins.NOT_BOUND


def test_current_pair_evidence_is_admitted_on_both_routes(archived, policy):
    # The ordinary case is unchanged: the re-derived evidence itself, stored or made in this run.
    derived = readout_overlay.bind_compiled_readout(policy, archived["printed"], verifier_pin=readout_overlay.VERIFIER_PIN,
                                                     lean_source=archived["leanSource"].encode("utf-8"))
    assert readout_pins.pair_of(derived) == NEW
    v = copy.deepcopy(archived)
    v["localReadoutQualification"]["evidence"] = derived
    for stored in (True, False):
        assert intake_v2.bind_measured_readout(v, policy, v["printed"], stored=stored) == derived
    # ... and the derived evidence differs from the archived one in the pair ONLY
    old = archived["localReadoutQualification"]["evidence"]
    assert {k for k in derived if derived[k] != old[k]} == {"verifierPin", "ruleSha256"}


def test_the_readout_binding_itself_still_refuses_the_old_pin(archived, policy):
    # The overlay is not relaxed: a NEW binding at the old pin is refused by `bind_compiled_readout`.
    with pytest.raises(ValueError, match="^readout requires the pinned verifier build$"):
        readout_overlay.bind_compiled_readout(policy, archived["printed"], verifier_pin=OLD[0],
                                              lean_source=archived["leanSource"].encode("utf-8"))


@pytest.mark.slow
def test_the_archived_receipt_prices_byte_identically_to_the_pre_e10_publisher(archived, policy):
    # Fails if a stored receipt is priced or published with the new pair (on `verification.readout` or on the composed
    # design price's `componentRules.readout`), or with any other byte moved.
    from export_v2 import epoch, request
    from export_v2.evidence import EvidenceStore
    readout = intake_v2.bind_measured_readout(archived, policy, archived["printed"], stored=True)
    common = dict(model=epoch.model_of(), store=EvidenceStore(envelope=archived["envelope"]), head_sha=HEAD,
                  pull_number=160, github_login=archived["login"], run_id="0", submitted_at="2026-01-01T00:00:00Z",
                  evaluated_at="2026-01-01T00:00:00Z", archive_commit="0" * 40, accepted_ids=[HEAD], number=0,
                  evaluation_key=hashlib.sha256(f"{HEAD}:0:160".encode()).hexdigest(), base_generation="")
    req = request.build_measured_request(intake_v2.normalise(archived["policy"]), compiled=archived["printed"],
                                         verifier_pin=readout_overlay.VERIFIER_PIN, stored_evidence=readout,
                                         lean_source=archived["leanSource"].encode("utf-8"), **common)
    priced = json.loads(json.dumps(req["priced"], default=str))
    assert hashlib.sha256(canonical_json(priced).encode()).hexdigest() == PRE_E10_PRICED_SHA256
    full = [p for p in priced if p["board"] == "full" and p["delta"] == "1e-2"][0]["panel"]
    assert full["fullRun"]["readoutQft"]["componentRules"]["readout"] == OLD[1]
    assert readout_pins.pair_of(full["verification"]["readout"]) == OLD
