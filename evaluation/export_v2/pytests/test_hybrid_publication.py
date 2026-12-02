"""Publishing a priced HRS-PP-hybrid result -- `mapping` ranks it, `request` builds it with its archive index key,
`archive_policy` records its comparator axis, `intake_v2.publish_verification` publishes it.

WHAT IS REAL: the recorded compiled hybrid exports (`data/hybrid_e2e_*.json.gz`, printed by ForShor C, `_hybrid_support`)
and the Lean sources ForShor compiled to print them (`data/hybrid_e2e_*.Policy.lean.gz`, the recorded
`<key>.Policy.lean`, sha256 pinned below), the comparator and readout bindings, the engine and the
overlays. STOOD IN FOR: the STO mirror record and the publisher (as in `test_two_job_flow.py`).

The site's own contract (`parsePublishRequest` on the results site) accepts the requests
these tests build; that run is outside this repository. Each test names
the production change that fails it.
"""
from __future__ import annotations

import copy
import gzip
import hashlib
import json
from pathlib import Path
import sys

import pytest

import _hybrid_support as S

EVAL = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(EVAL))
import archive_policy as ap  # noqa: E402
import intake_v2  # noqa: E402
from export_v2 import canon, comparator_overlay, engine, epoch, evidence, mapping, readout_overlay, readout_pins, request  # noqa: E402

DATA = Path(__file__).parent / "data"
#: sha256 of each Lean source ForShor compiled to print the recorded export of the same key.
SOURCE_SHA256 = {"A": "2603f018c70b2552cec4716832fe68a0f7d533d5a4b27d23c240cee05bc805ef",
                 "B": "17ee8410f1c2173355b5da72f33c86436c64b1ab6141c3a6bc998e34e6ae640a",
                 "C": "7a085f21612583a6b418183e0769035fad5614d243d3395e0299100164da31fb",
                 "D": "d20ad07d48e92328406f609bb0667eae7f6a4e967aaaf490fabf17d53bff48ec",
                 "E": "55fd0523a970f2af59c50de6ea24165131afe47f15cc74f0422ad2ef3b2e11cc",
                 "F": "de8e94354195287aa6128d885e7d47273e8b2d8d9548d8b9855ec9bf3fbb9ff2",
                 "G": "463a2e9a7f36d7d0d476957c9a520e8559bff9f896e3038a6a5dab371f911fb7",
                 "H": "a8e45f1ef2fbd215542538e33a59b638c39eb7f0365301280915df29d0544649"}
HEAD = "c" * 40
LOGIN = "hybridfixture"
AT = "2026-11-30T12:00:00Z"
OLD_PIN, OLD_RULE = next(iter(readout_pins.RECORDED_READOUT_PAIRS))
SELECTION_KEYS = ["approx_ct", "comparator", "design", "readout", "scaled_route"]


def source(key: str) -> bytes:
    text = gzip.decompress((DATA / f"{S.DOCS[key]}.Policy.lean.gz").read_bytes())
    assert hashlib.sha256(text).hexdigest() == SOURCE_SHA256[key]
    return text


@pytest.fixture(scope="module")
def ctx():
    model = epoch.model_of()
    mirror = {"harness": "check_banded_policy", "widths": "exact", "verdict": "accepted", "recordSha256": "b" * 64,
              "claim": "policy-algebra-and-exact-widths",
              "ran": {"lean": model["lean"], "stoCommit": model["sto"]["commit"], "forshorPin": model["forshor"]["pin"]}}

    class Store:
        def stomirror(self, *a):
            return mirror, None

    common = dict(model=model, store=Store(), head_sha=HEAD, pull_number=43, github_login=LOGIN, run_id="7",
                  submitted_at=AT, evaluated_at=AT, archive_commit="e" * 40, accepted_ids=[HEAD], number=1,
                  evaluation_key="d" * 64, base_generation="1")
    return {"model": model, "mirror": mirror, "common": common, "eng": engine.load()}


def policy_json_of(ctx, doc):
    return intake_v2.normalise(intake_v2.policy_from_document(ctx["eng"], doc).to_json())


def forshor_of(ctx, doc):
    P = ctx["eng"].tables.Policy.from_json(policy_json_of(ctx, doc))
    return intake_v2.forshor_record(ctx["eng"], P, intake_v2.without_comparator(doc), ctx["model"]["forshor"]["pin"])


def hybrid_request(ctx, key, doc=None, text=None, **changes):
    doc = doc or S.raw(key)
    measured = doc["submitted_readout"] == "semiclassical"
    args = {**ctx["common"], **({} if measured else {"forshor": forshor_of(ctx, doc)}), **changes}
    return json.loads(json.dumps(request.build_hybrid_request(
        policy_json_of(ctx, doc), compiled=doc, verifier_pin=comparator_overlay.VERIFIER_PIN,
        lean_source=text or source(key), **args)))


#: The Lean spelling of what the export prints, for a design or a route ADDED to a recorded export (`variant`).
LEAN_ROUTE = {"B-Y": ".leafY", "B-ext": ".extendedHalf", "B-pp": ".partialProductKicks"}
LEAN_CHOICE = {("catalytic", "exact"): "⟨.catalytic, .exact⟩", ("ross_selinger", "exact"): "⟨.rossSelinger, .exact⟩"}
CAT_EXACT = {"backend": "catalytic", "target": "exact"}
RS_EXACT = {"backend": "ross_selinger", "target": "exact"}


def variant(key, design=None, route=None):
    """A recorded export with a compiled full-run design and/or a catalytic route ADDED, with its Lean source carrying
    the matching declarations (ForShor prints exactly these keys for such a selection, field-draft section 6; these
    bytes were not printed by it -- the same construction as the site fixture's designed cases)."""
    doc, text = S.raw(key), source(key).decode()
    decls = []
    if design:
        doc["submitted_full_run"] = {"schema": "forshor.full-run-selection/v1",
                                     "design": {"schema": "forshor.design-local/v1", "qft": design}}
        decls.append("def submittedFullRunDesign : Shor.FullRunDesign := { " + ", ".join(
            f"{f} := some {LEAN_CHOICE[(c['backend'], c['target'])]}" for f, c in design.items()) + " }")
        anchor = "import ForShor.ShorVerification.Framework.ComparatorChoice\n"
        text = text.replace(anchor, anchor + "import ForShor.ShorVerification.Framework.FullRunDesign\n", 1)
    if route:
        doc["submitted_scaled_catalytic_route"] = route
        decls.append(f"def submittedScaledCatalyticRoute : Shor.ScaledCatalyticRoute := {LEAN_ROUTE[route]}")
    body, tail = text.rsplit("\n\nend PolicySubmission", 1)
    return doc, (body + "\n" + "\n".join(decls) + "\n\nend PolicySubmission" + tail).encode()


def price_of(block):
    """A hybrid block without what names the document it was bound from (its evidence, its declared design)."""
    return {k: v for k, v in block.items() if k not in ("evidence", "design", "ruleSha256")}


def plain_request(ctx, key):
    """The same policy published without the hybrid: what that policy's ordinary request is today."""
    doc = intake_v2.without_comparator(S.raw(key))
    pj = policy_json_of(ctx, doc)
    if doc["submitted_readout"] == "semiclassical":
        P = ctx["eng"].tables.Policy.from_json(pj)
        ev = readout_overlay.bind_compiled_readout(P, doc, verifier_pin=readout_overlay.VERIFIER_PIN, lean_source=source(key))
        return json.loads(json.dumps(request._build_request(pj, readout=ev, **ctx["common"])))
    return json.loads(json.dumps(request.build_request(pj, forshor=forshor_of(ctx, doc), **ctx["common"])))


@pytest.fixture(scope="module")
def built(ctx):
    return {key: (hybrid_request(ctx, key), plain_request(ctx, key)) for key in ("A", "B")}


# ---------------------------------------------------------------- mapping: the ranking (no engine)

def _full(**blocks):
    return {"T": 1.0, "qubits": 10, **blocks}


MEASURED = {"mode": "hrs-pp-hybrid-measured", "T": 3.0, "qubits": 3}
COHERENT = {"mode": "hrs-pp-hybrid-coherent", "T": 4.0, "qubits": 4}


def test_a_hybrid_is_ranked_first_on_its_own_t_and_qubits():
    # Fails if `ranked_price_of` does not rank `fullRun.hybrid` before `readout` (the site's checkPanel order).
    assert mapping.ranked_price_of(_full(readout={"T": 2.0, "qubits": 2}, hybrid=MEASURED)) is MEASURED
    assert mapping.ranked_price_of(_full(hybrid=COHERENT)) is COHERENT
    panel = {"rowId": HEAD, "ladderLabel": "x:leaf", "verification": {"stoMirror": {}, "forshorPolicy": None},
             "fullRun": {**_full(readout={"T": 2.0, "qubits": 2}, hybrid=MEASURED), "ladderLabel": "2048:leaf"}}
    row = mapping.row_of(panel, origin="submission", name="n_sub1", created_at=AT, pull_request_url=None,
                         submission_id=HEAD, detail="d")
    assert (row["T"], row["qubits"]) == (3.0, 3)


@pytest.mark.parametrize("full", [
    _full(qft={"T": 2.0}, hybrid=COHERENT),
    _full(readout={"T": 2.0, "qubits": 2}, readoutQft={"T": 2.0, "qubits": 2}, hybrid=MEASURED),
    _full(hybrid=MEASURED),                                     # a measured hybrid without its readout block
    _full(readout={"T": 2.0, "qubits": 2}, hybrid=COHERENT),    # a coherent hybrid beside a readout block
])
def test_a_hybrid_beside_another_design_or_on_the_wrong_readout_is_refused(full):
    # Fails if `ranked_price_of` stops refusing a hybrid beside `qft`/`readoutQft`, or on the wrong readout arm.
    with pytest.raises(ValueError, match="HRS-PP-hybrid"):
        mapping.ranked_price_of(full)


def test_without_a_hybrid_the_ranking_is_the_one_it_was():
    # Fails if a panel with no hybrid is ranked differently (the object itself, as before).
    full = _full(readout={"T": 2.0, "qubits": 2})
    assert mapping.ranked_price_of(full) is full["readout"]
    plain = _full()
    assert mapping.ranked_price_of(plain) is plain


# ---------------------------------------------------------------- the archive index key rule (no engine)

def _req(blocks, key=None, boards=("pp", "full")):
    priced = []
    for i, block in enumerate(blocks):
        priced.append({"board": "pp", "delta": mapping.DELTA_KEYS[i], "panel": {"fullRun": None}})
        priced.append({"board": "full", "delta": mapping.DELTA_KEYS[i],
                       "panel": {"fullRun": {"T": 1.0, **({"hybrid": block} if block else {})}}})
    return {"archive": {"policyId": HEAD, **({"comparator": key} if key is not None else {})},
            "submission": {"policyDigest": "p" * 64}, "priced": priced}


SEL = {"comparator": "HRS-PP-hybrid", "readout": "semiclassical", "approx_ct": None, "scaled_route": "A", "design": None}
BLOCK = {"evidence": {"selection": SEL, "policyDigest": "p" * 64}}


def test_the_archive_key_is_derived_from_every_full_panel():
    # Fails if `archive_comparator_of` returns a key for a request without a hybrid, or does not return the selection.
    assert request.archive_comparator_of(_req([None] * 4)["priced"]) is None
    assert request.archive_comparator_of(_req([BLOCK] * 4)["priced"]) == SEL
    request.check_archive_comparator(_req([BLOCK] * 4, key=SEL))
    request.check_archive_comparator(_req([None] * 4))


@pytest.mark.parametrize("bad, message", [
    (_req([BLOCK] * 4), "a hybrid row needs its archive index key"),
    (_req([None] * 4, key=SEL), "records a comparator selection that no priced panel carries"),
    (_req([BLOCK] * 4, key={**SEL, "scaled_route": "B-ext"}), "archive index key is not the comparator selection"),
    (_req([BLOCK] * 4, key={**SEL, "readout": "coherent"}), "archive index key is not the comparator selection"),
    (_req([BLOCK] * 3 + [None], key=SEL), "on every full-run panel or on none"),
    (_req([BLOCK] * 3 + [{"evidence": {**BLOCK["evidence"], "selection": {**SEL, "approx_ct": {"t1": {"cut": "truncated", "t": 85}}}}}],
          key=SEL), "bound from different comparator selections"),
    (_req([{"evidence": {**BLOCK["evidence"], "policyDigest": "q" * 64}}] * 4, key=SEL), "names a different policy"),
])
def test_the_archive_key_rule_refuses(bad, message):
    # Fails if `check_archive_comparator` stops refusing any of the site's five cases (`parsePublishRequest`).
    with pytest.raises(ValueError, match=message):
        request.check_archive_comparator(bad)


# ---------------------------------------------------------------- the archive axis (no engine)

def _verification(source_text="def x := 1\n"):
    return {"digest": "d" * 64, "mode": "PhaseProduct", "board": "pp", "createdAt": AT, "policy": {"mode": "PhaseProduct"},
            "leanSource": source_text, "leanSha256": ap.sha256(source_text)}


def _write(tmp_path, head, **kind):
    variant = {}
    (tmp_path / "leaderboard").mkdir(parents=True, exist_ok=True)
    ap.write_policy(tmp_path, _verification(), login=LOGIN, pull=1, head_sha=head, run_id="1", source="def x := 1\n",
                    variant=variant, **kind)
    entry = next(p for p in ap.read_index(tmp_path)["policies"] if p["policy_id"] == head)
    return entry, variant


COHERENT_SEL = {**SEL, "readout": "coherent"}


def test_the_archive_records_the_comparator_axis(tmp_path):
    # Fails if `write_policy` does not record `comparator` for a hybrid, or `KIND_DEFAULT`/`entry_kind` lack the axis.
    entry, variant = _write(tmp_path, "1" * 40, readout="semiclassical", comparator=SEL)
    assert entry["comparator"] == SEL and list(entry["comparator"]) == list(ap.COMPARATOR_SELECTION_KEYS)
    assert entry["readout"] == "semiclassical" and entry["boards"] == ["pp", "full"]
    assert ap.entry_kind(entry)["comparator"] == SEL
    assert variant == {"boards": ["pp", "full"], "primitiveFrom": None}
    plain, _ = _write(tmp_path / "other", "2" * 40)
    assert "comparator" not in plain and "readout" not in plain and ap.entry_kind(plain)["comparator"] is None


def test_a_hybrid_of_your_own_published_policy_is_a_full_board_variant(tmp_path):
    # Fails if `AXIS_BOARD` has no comparator axis (the hybrid would be a repeat, or claim the pp board too).
    _write(tmp_path, "1" * 40)
    entry, variant = _write(tmp_path, "2" * 40, comparator=COHERENT_SEL)
    assert entry["boards"] == ["full"] and variant == {"boards": ["full"], "primitiveFrom": "1" * 40}
    with pytest.raises(ap.DuplicatePolicy):
        _write(tmp_path, "3" * 40, comparator=COHERENT_SEL)


@pytest.mark.parametrize("kind, message", [
    ({"readout": "coherent", "comparator": SEL}, "unknown comparator selection"),          # its readout is not the entry's
    ({"comparator": {**COHERENT_SEL, "primitive": "adaptiveB3"}}, "unknown comparator selection"),
    ({"comparator": {**COHERENT_SEL, "comparator": "scratch"}}, "unknown comparator selection"),
    ({"comparator": {**COHERENT_SEL, "scaled_route": "C"}}, "unknown comparator selection"),
    ({"comparator": {**COHERENT_SEL, "approx_ct": {}}}, "unknown comparator selection"),
])
def test_a_malformed_comparator_axis_is_refused(tmp_path, kind, message):
    # Fails if `_comparator_shape` admits a selection that is not the hybrid's, or one whose readout is not the entry's.
    with pytest.raises(ap.ArchiveRefused, match=message):
        _write(tmp_path, "1" * 40, **kind)


def test_the_same_head_as_a_different_result_reads_as_before(tmp_path):
    # Fails if the default refusal's text names the comparator axis (it reads exactly as before hybrid publication).
    _write(tmp_path, "1" * 40)
    with pytest.raises(ap.ArchiveRefused) as caught:
        _write(tmp_path, "1" * 40, readout="semiclassical")
    assert "comparator" not in str(caught.value)
    with pytest.raises(ap.ArchiveRefused, match="'comparator': {'comparator': 'HRS-PP-hybrid'"):
        _write(tmp_path, "1" * 40, comparator=COHERENT_SEL)


# ---------------------------------------------------------------- real requests (engine)

@pytest.mark.slow
@pytest.mark.parametrize("key, mode, qubits, t_1e2", [("B", "hrs-pp-hybrid-measured", 4811, 4.035807e12),
                                                       ("A", "hrs-pp-hybrid-coherent", 8905, 4.035917e12)])
def test_a_hybrid_request_prices_every_full_panel_and_carries_its_key(ctx, built, key, mode, qubits, t_1e2):
    # Fails if `_build_request` does not price `hybrid=` at all four deltas, `mapping` does not rank it, or the request
    # does not carry `archive.comparator` equal to the blocks' selection.
    req, plain = built[key]
    assert req["submission"]["boards"] == ["pp", "full"] and len(req["priced"]) == 8
    full = [p for p in req["priced"] if p["board"] == "full"]
    assert [p["delta"] for p in full] == list(mapping.DELTA_KEYS)
    selection = req["archive"]["comparator"]
    assert sorted(selection) == SELECTION_KEYS and selection["comparator"] == "HRS-PP-hybrid"
    assert selection["readout"] == S.raw(key)["submitted_readout"] and selection["design"] is None
    for p in full:
        h = p["panel"]["fullRun"]["hybrid"]
        assert h["mode"] == mode and h["delta"] == p["delta"] and h["evidence"]["selection"] == selection
        assert (p["row"]["T"], p["row"]["qubits"]) == (h["T"], h["qubits"]) and h["qubits"] == qubits
        assert h["evidence"]["policyDigest"] == req["submission"]["policyDigest"]
        assert ("readout" in p["panel"]["fullRun"]) == (mode.endswith("measured"))
    assert full[0]["row"]["T"] == pytest.approx(t_1e2, rel=1e-6)
    if mode.endswith("measured"):
        ev = req["submission"]["verification"]["readout"]
        assert readout_pins.pair_of(ev) == readout_pins.current_pair()
        assert all(p["panel"]["fullRun"]["hybrid"]["evidence"]["readout"] == ev for p in full)
    else:
        assert req["submission"]["verification"]["forshorPolicy"]["verified"] is True


@pytest.mark.slow
@pytest.mark.parametrize("key", ["A", "B"])
def test_the_hybrid_moves_the_full_rows_only(built, key):
    # Fails if the hybrid changes anything but `fullRun.hybrid`, the full rows' T/qubits and the archive key: the pp
    # board is the same row, and the full panel is the plain panel plus the block.
    req, plain = built[key]
    assert {k: v for k, v in req["archive"].items() if k != "comparator"} == plain["archive"]
    assert "comparator" not in plain["archive"]
    hybrid_ev = {k: v for k, v in req["submission"].items()}
    plain_ev = {k: v for k, v in plain["submission"].items()}
    if key == "B":   # the readout evidence hashes the document it was bound from (with / without the hybrid keys)
        for s in (hybrid_ev, plain_ev):
            s["verification"] = {**s["verification"], "readout": None}
    assert hybrid_ev == plain_ev
    for a, b in zip(req["priced"], plain["priced"]):
        a, b = copy.deepcopy(a), copy.deepcopy(b)
        for p in (a, b):
            p["panel"]["verification"] = None
        if a["board"] == "full":
            del a["panel"]["fullRun"]["hybrid"]
            a["row"]["T"], a["row"]["qubits"] = b["row"]["T"], b["row"]["qubits"]
        assert a == b


@pytest.mark.slow
def test_a_hybrid_with_approximate_ct_cuts_is_published_at_four_deltas(ctx):
    # The seam check for a cut census (one, not a sweep of the recorded exports).
    # Fails if a hybrid whose comparator members are cut (F, b_cmp in the ledger) is not priced at every delta.
    key = "F"
    req = hybrid_request(ctx, key)
    full = [p for p in req["priced"] if p["board"] == "full"]
    assert len(full) == 4 and all(p["panel"]["fullRun"]["hybrid"]["approxCT"] for p in full)
    assert req["archive"]["comparator"]["approx_ct"] == {k: v for k, v in S.raw(key)["submitted_hybrid_approx_ct"].items()
                                                         if k != "schema"}


@pytest.mark.slow
@pytest.mark.parametrize("key", ["A", "B"])
def test_the_downloadable_policy_names_no_comparator_choice(built, key):
    # T2 q10: `policyJson` (the panel's downloadable table policy) is the engine's view of the BANDS, built from the
    # policy JSON the request prices; the comparator choice is not part of it. Fails if `mapping.panel_of` (or the
    # request) puts any of the hybrid's compiled keys, or the selection, into `policyJson` on a hybrid row.
    req, plain = built[key]
    for p, q in zip(req["priced"], plain["priced"]):
        assert p["panel"]["policyJson"] == q["panel"]["policyJson"]
        text = json.dumps(p["panel"]["policyJson"])
        assert sorted(p["panel"]["policyJson"]) == ["bands", "mode", "name"]
        assert not any(k in text for k in ("submitted_comparator", "submitted_hybrid_approx_ct",
                                           "submitted_scaled_catalytic_route", "HRS-PP-hybrid", "comparator"))


@pytest.fixture(scope="module")
def designed(ctx):
    """H (real: members 85 + data catalytic/exact) and the undesigned F (members 85) it must equal off 1e-2."""
    return {"H": hybrid_request(ctx, "H"), "F": hybrid_request(ctx, "F")}


def _full_blocks(req):
    return {p["delta"]: p for p in req["priced"] if p["board"] == "full"}


@pytest.mark.slow
def test_a_designed_hybrid_is_priced_at_1e2_and_design_free_at_the_other_three(designed):
    # Mirroring the reference design rule: fails if `_build_request` prices the design at another delta (the overlay refuses
    # it), prices the design-free census at 1e-2, or `design_free` keeps the design, the route or the verdict A.
    req = designed["H"]
    key = req["archive"]["comparator"]
    assert key["design"] == {"data": CAT_EXACT} and key["approx_ct"] and key["scaled_route"] == "A"
    for delta, p in _full_blocks(req).items():
        h = p["panel"]["fullRun"]["hybrid"]
        assert h["evidence"]["selection"] == key and (p["row"]["T"], p["row"]["qubits"]) == (h["T"], h["qubits"])
        if delta == mapping.DESIGN_DELTA:
            assert (h["design"], h["verdict"], sorted(h["families"])) == ({"data": CAT_EXACT}, "A", ["data"])
            assert h["evidence"]["verdict"] == "A" and h["catalyst"] is not None
        else:
            assert (h["design"], h["scaledRoute"], h["verdict"], h["families"]) == (None, "A", "A0", {})
            assert h["evidence"]["verdict"] == "A0" and h["catalyst"] is None


@pytest.mark.slow
def test_the_design_free_price_is_the_undesigned_hybrid_with_the_same_cuts(designed):
    # The seam check: fails if the design-free blocks are not exactly the undesigned hybrid's price (H's other three
    # deltas against F, the real export with the same cuts and no design), or if the 1e-2 block is.
    h, f = _full_blocks(designed["H"]), _full_blocks(designed["F"])
    for delta in mapping.DELTA_KEYS:
        same = price_of(h[delta]["panel"]["fullRun"]["hybrid"]) == price_of(f[delta]["panel"]["fullRun"]["hybrid"])
        assert same == (delta != mapping.DESIGN_DELTA), delta
        assert (h[delta]["row"]["T"] == f[delta]["row"]["T"]) == (delta != mapping.DESIGN_DELTA)
    assert h["1e-2"]["row"]["qubits"] == 10544   # the recorded figure for H


@pytest.mark.slow
def test_a_route_b_hybrid_publishes_its_route_at_1e2_and_route_a_elsewhere(ctx, built):
    # Route B (B-ext, the a = -M member by the zero-extended half under a catalytic comparator family): fails if the
    # route is not priced at 1e-2, or is kept off 1e-2. The recorded figure: 12,612 qubits.
    doc, text = variant("B", design={"comparator": CAT_EXACT}, route="B-ext")
    req = hybrid_request(ctx, "B", doc=doc, text=text)
    blocks, plain = _full_blocks(req), _full_blocks(built["B"][0])
    one = blocks["1e-2"]["panel"]["fullRun"]["hybrid"]
    assert (one["scaledRoute"], one["qubits"], sorted(one["families"])) == ("B-ext", 12612, ["comparator"])
    assert req["archive"]["comparator"]["scaled_route"] == "B-ext"
    for delta in ("3e-4", "1e-4", "1e-6"):
        h = blocks[delta]["panel"]["fullRun"]["hybrid"]
        assert h["scaledRoute"] == "A" and price_of(h) == price_of(plain[delta]["panel"]["fullRun"]["hybrid"])


@pytest.mark.slow
def test_a_design_that_collapses_publishes_as_the_undesigned_hybrid(ctx, built):
    # An all ross_selinger/exact design asks for nothing (verdict A0), as a collapsed reference design is no design:
    # fails if it is split by delta or priced unlike the undesigned hybrid at any delta.
    doc, text = variant("B", design={"data": RS_EXACT, "comparator": RS_EXACT})
    req = hybrid_request(ctx, "B", doc=doc, text=text)
    blocks, plain = _full_blocks(req), _full_blocks(built["B"][0])
    for delta in mapping.DELTA_KEYS:
        h = blocks[delta]["panel"]["fullRun"]["hybrid"]
        assert (h["design"], h["verdict"], h["families"]) == ({"data": RS_EXACT, "comparator": RS_EXACT}, "A0", {})
        assert price_of(h) == price_of(plain[delta]["panel"]["fullRun"]["hybrid"])


@pytest.mark.slow
def test_a_designed_bound_is_not_priced_off_1e2(ctx):
    # Fails if the overlay's design-delta rule stops holding on the path `price_views(hybrid=)` takes.
    doc = S.raw("H")
    P = ctx["eng"].tables.Policy.from_json(policy_json_of(ctx, doc))
    bound = comparator_overlay.bind_compiled_hybrid(P, doc, verifier_pin=comparator_overlay.VERIFIER_PIN, lean_source=source("H"))
    from export_v2 import pricing
    with pytest.raises(ValueError, match="R:design-delta"):
        pricing.price_views(P, "t", "3e-4", ["pp", "full"], measured=True, hybrid=bound)


@pytest.mark.slow
def test_a_hybrid_bound_at_the_old_pin_or_with_old_evidence_is_refused(ctx, monkeypatch):
    # Fails if the hybrid's request admits the recorded earlier readout pair (the stored-receipt rule is for stored plain receipts only).
    doc = S.raw("B")
    with pytest.raises(ValueError):
        request.build_hybrid_request(policy_json_of(ctx, doc), compiled=doc, verifier_pin=OLD_PIN, lean_source=source("B"),
                                     **ctx["common"])
    bind = comparator_overlay.bind_compiled_hybrid

    def old(*a, **kw):
        bound = bind(*a, **kw)
        bound.evidence["readout"] = {**bound.evidence["readout"], "verifierPin": OLD_PIN, "ruleSha256": OLD_RULE}
        return bound

    monkeypatch.setattr(comparator_overlay, "bind_compiled_hybrid", old)
    with pytest.raises(ValueError, match="an HRS-PP-hybrid price is a new row"):
        hybrid_request(ctx, "B")


@pytest.mark.slow
def test_the_hybrid_preconditions_of_the_pricer(ctx):
    # Fails if `price_views` / `_build_request` price a hybrid beside a reference design, off the full board, or on the
    # wrong readout.
    doc = S.raw("B")
    eng = ctx["eng"]
    P = eng.tables.Policy.from_json(policy_json_of(ctx, doc))
    bound = comparator_overlay.bind_compiled_hybrid(P, doc, verifier_pin=comparator_overlay.VERIFIER_PIN, lean_source=source("B"))
    from export_v2 import pricing
    for kw, message in (({"boards": ["pp"], "measured": True}, "full order-finding board"),
                        ({"boards": ["pp", "full"], "measured": False}, "measured hybrid"),
                        ({"boards": ["pp", "full"], "measured": True, "design": {"data": {}}}, "its own design")):
        with pytest.raises(ValueError, match=message):
            pricing.price_views(P, "t", "1e-2", kw.pop("boards"), hybrid=bound, **kw)


# ---------------------------------------------------------------- the publisher, end to end (engine)

@pytest.fixture
def publisher(ctx, monkeypatch):
    sent, archived = [], []

    def request_json(url, token, payload=None):
        if url.endswith("/v2/state"):
            return {"epoch": canon.epoch_of(ctx["model"]), "model": ctx["model"], "baseGeneration": "1",
                    "nextNumbers": {LOGIN: 1}, "completedEvaluations": {}, "submissionIds": [],
                    "publication": {"updatedAt": AT, "snapshotId": "s" * 64}}
        sent.append(payload)
        return {"snapshotId": "n" * 64, "published": True}

    monkeypatch.setattr(intake_v2, "request_json", request_json)
    monkeypatch.setattr(intake_v2, "_now", lambda: AT)
    monkeypatch.setattr(evidence, "stomirror_from_envelope", lambda *a: (ctx["mirror"], None))
    monkeypatch.setattr(evidence.EvidenceStore, "stomirror", lambda self, *a: (ctx["mirror"], None))

    def write(v, **kind):
        archived.append(kind)
        return {"path": "p", "commit": "e" * 40, "added": True, "duplicates": [], "primitiveFrom": None, "boards": ["full", "pp"]}

    def publish(v, tmp_path, **kw):
        return intake_v2.publish_verification(v, login=LOGIN, pull=43, url="http://publisher", token="t", workdir=tmp_path,
                                              head_sha=HEAD, run_id="7", archive_commit="e" * 40, archive_write=write,
                                              qualified_in_run=True, log=lambda s: None, **kw)
    return type("Publisher", (), {"sent": sent, "archived": archived, "publish": staticmethod(publish)})


def receipt(ctx, key, doc=None, text=None):
    """The receipt the verifier route writes for this export (`_verify_submission`), as JSON."""
    doc = doc or S.raw(key)
    text = text or source(key)
    pj = policy_json_of(ctx, doc)
    P = ctx["eng"].tables.Policy.from_json(pj)
    measured = doc["submitted_readout"] == "semiclassical"
    readout = (readout_overlay.bind_compiled_readout(P, doc, verifier_pin=readout_overlay.VERIFIER_PIN, lean_source=text)
               if measured else None)
    v = {"schema": intake_v2.VERIFICATION_SCHEMA, "digest": canon.policy_digest(pj), "mode": pj["mode"], "board": "pp",
         "policy": pj, "printed": doc, "envelope": {"record": {}}, "model": ctx["model"], "login": LOGIN, "createdAt": AT,
         "forshor": None if measured else forshor_of(ctx, doc),
         "leanSource": text.decode(), "leanSha256": hashlib.sha256(text).hexdigest(),
         "localReadoutQualification": {"mode": doc["submitted_readout"], "evidence": readout},
         "localComparatorQualification": {"comparator": "HRS-PP-hybrid", "evidence": intake_v2.bind_comparator(
             P, intake_v2.fallback_rotations(doc, hybrid=True)[0], text.decode()).evidence}}
    return json.loads(json.dumps(v))


@pytest.mark.slow
@pytest.mark.parametrize("key", ["B", "A"])
def test_the_publisher_publishes_a_qualified_hybrid(ctx, built, publisher, tmp_path, key):
    # Fails if `publish_verification` refuses the contract-backed hybrid, prices it on another route, or does not hand
    # the archive its comparator axis.
    out = publisher.publish(receipt(ctx, key), tmp_path)
    assert out["boards"] == ["full", "pp"]
    payload = json.loads(json.dumps(publisher.sent[-1]))
    req, _ = built[key]
    assert payload["priced"] == req["priced"] and payload["archive"]["comparator"] == req["archive"]["comparator"]
    assert payload["submission"]["verification"] == req["submission"]["verification"]
    readout = "semiclassical" if key == "B" else "coherent"
    assert publisher.archived[-1] == {"readout": readout, "primitive": None, "design": None,
                                      "comparator": req["archive"]["comparator"]}


LEAN_METHOD = {"fallback": ".fallback", "mixed_fallback": ".mixedFallback", "direct": ".direct"}


def with_methods(method):
    """Export B with the comparator family's and the global synthesis method ADDED, and its source declaring them (as
    `variant`; ForShor prints exactly this selection for that declaration)."""
    doc, text = S.raw("B"), source("B").decode()
    doc["submitted_full_run"] = {"schema": "forshor.full-run-selection/v1", "design": {
        "schema": "forshor.design-local/v1", "qft": {"comparator": {"rotation_backend": method}},
        "synthesis": {"global": method}}}
    anchor = "import ForShor.ShorVerification.Framework.ComparatorChoice\n"
    text = text.replace(anchor, anchor + "import ForShor.ShorVerification.Framework.FullRunDesign\n", 1)
    decl = ("def submittedFullRunDesign : Shor.FullRunDesign := "
            f"{{ comparatorRotations := some {LEAN_METHOD[method]}, synthesis := some {LEAN_METHOD[method]} }}")
    body, tail = text.rsplit("\n\nend PolicySubmission", 1)
    return doc, (body + "\n" + decl + "\n\nend PolicySubmission" + tail).encode()


@pytest.mark.slow
@pytest.mark.parametrize("method", ["fallback", "mixed_fallback", "direct"])
def test_the_publisher_publishes_a_measured_hybrid_with_synthesis_methods(ctx, publisher, tmp_path, method):
    # Fails if `publish_verification` checks the hybrid's readout evidence against the document WITH its rotation methods.
    doc, text = with_methods(method)
    publisher.publish(receipt(ctx, "B", doc=doc, text=text), tmp_path)
    payload = json.loads(json.dumps(publisher.sent[-1]))
    req = hybrid_request(ctx, "B", doc=doc, text=text)
    assert payload["priced"] == req["priced"] and payload["archive"]["comparator"] == req["archive"]["comparator"]
    for delta, p in _full_blocks(payload).items():
        assert ("expected" in p["panel"]["fullRun"]) == (p["row"].get("tKind") == "expected") == (delta == "1e-2")
    kind = publisher.archived[-1]
    assert kind["comparator"] == req["archive"]["comparator"] and set(kind["synthesis"].values()) == {method}


@pytest.mark.slow
def test_the_publisher_refuses_a_receipt_whose_hybrid_evidence_is_not_rederived(ctx, publisher, tmp_path):
    # Fails if `publish_verification` trusts the receipt's `localComparatorQualification.evidence`.
    v = receipt(ctx, "B")
    v["localComparatorQualification"]["evidence"]["censusSha256"] = "0" * 64
    with pytest.raises(intake_v2.Refused) as caught:
        publisher.publish(v, tmp_path)
    assert caught.value.reason == f"{intake_v2.COMPARATOR_PUBLICATION_REFUSAL}: {intake_v2.COMPARATOR_RECEIPT_MISMATCH}"
    assert not publisher.sent and not publisher.archived


@pytest.mark.slow
def test_the_publisher_refuses_old_pair_evidence_on_a_hybrid(ctx, publisher, tmp_path, monkeypatch):
    # Fails if a hybrid receipt is published with the recorded earlier readout pair: as a new run it is refused by the
    # standing stored-receipt rule; admitted as if stored, by the hybrid's own rule.
    v = receipt(ctx, "B")
    old = {**v["localReadoutQualification"]["evidence"], "verifierPin": OLD_PIN, "ruleSha256": OLD_RULE}
    stale = copy.deepcopy(v)
    stale["localReadoutQualification"]["evidence"] = old
    with pytest.raises(intake_v2.Refused, match="never for a new verification"):
        publisher.publish(stale, tmp_path)
    monkeypatch.setattr(intake_v2, "bind_measured_readout", lambda *a, **kw: old)
    with pytest.raises(intake_v2.Refused, match="an HRS-PP-hybrid price is a new row"):
        publisher.publish(v, tmp_path)
    assert not publisher.sent and not publisher.archived


@pytest.mark.slow
def test_the_publisher_publishes_a_designed_hybrid(ctx, designed, publisher, tmp_path):
    # Fails if `publish_verification` refuses a designed hybrid, converts its design as a REFERENCE design (the
    # archive's `design` axis would then name it), or sends anything but the designed request.
    out = publisher.publish(receipt(ctx, "H"), tmp_path)
    assert out["boards"] == ["full", "pp"]
    payload = json.loads(json.dumps(publisher.sent[-1]))
    assert payload["priced"] == designed["H"]["priced"]
    assert publisher.archived[-1] == {"readout": "semiclassical", "primitive": None, "design": None,
                                      "comparator": designed["H"]["archive"]["comparator"]}


@pytest.mark.slow
def test_a_hybrid_document_with_scratch_negation_is_not_published(ctx, publisher, tmp_path):
    # Negation: the hybrid is offered with the default `.oneQubit` only (Lean's `comparatorNegation` refuses `.scratch`,
    # R:cmp-negation), and the board prices oneQubit only. Fails if a receipt whose document says otherwise is priced:
    # the readout binding re-derived here refuses it ("unsupported measured benchmark").
    v = receipt(ctx, "B")
    v["printed"]["negation"] = "scratch"
    with pytest.raises(intake_v2.Refused) as caught:
        publisher.publish(v, tmp_path)
    assert caught.value.stage == "forshor" and not publisher.sent and not publisher.archived
