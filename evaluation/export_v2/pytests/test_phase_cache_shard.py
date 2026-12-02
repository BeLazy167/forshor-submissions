"""The per-policy cache of a per-round step's enumeration, and its sharding across runners.

Run on Step 1 of the compiled semiclassical fixture, truncated to 12 rounds (the code paths are the full run's). Every
test names the production change that would fail it.
"""
from copy import deepcopy
from fractions import Fraction
import gzip
import json
from pathlib import Path

import pytest

from export_v2 import leaf_census, phase_cache, phase_overlay as po, phase_shard

DATA = Path(__file__).parent / "data"
ROUNDS = 12


@pytest.fixture(scope="module")
def priced():
    from export_v2 import engine
    from intake_v2 import policy_from_document

    eng = engine.load()
    doc = json.loads(gzip.decompress((DATA / "readout_submitted_931bbf1.json.gz").read_bytes()))["document"]
    policy = policy_from_document(eng, doc).with_widths("exact")
    return doc, policy, eng.fullalg.price_full(policy, 2048, 1e-2, detail=True)


@pytest.fixture
def truncated(priced, monkeypatch, tmp_path):
    """Steps 1 and 5 with 12 rounds, and a fresh cache directory."""
    _doc, policy, coherent = priced
    real_census, real_part = leaf_census.leaf_census, leaf_census.part_of
    cuts = {}
    for s in ("step1", "step5"):
        full = real_census(policy, coherent, s)
        pc = full.per_call
        cuts[s] = leaf_census.Census(s, ROUNDS, full.sites // full.calls * ROUNDS, full.leaves_per_call,
                                     per_call=leaf_census._Rounds(pc._weights, pc._rs[:ROUNDS], pc._N), fact=full.fact)
    monkeypatch.setattr(leaf_census, "leaf_census", lambda p, c, s, *a, **k: cuts.get(s) or real_census(p, c, s, *a, **k))
    monkeypatch.setattr(leaf_census, "part_of",
                        lambda c, s: dict(real_part(c, s), rotations=cuts[s].sites) if s in cuts else real_part(c, s))
    monkeypatch.setenv("FORSHOR_PHASE_CACHE", str(tmp_path / "cache"))
    return cuts


def document_with(doc, *steps):
    d = deepcopy(doc)
    d["submitted_full_run"] = {"schema": "forshor.full-run-selection/v1", "design": {
        "schema": "forshor.design-local/v1", "qft": {},
        "phase_product": {s: {"backend": "catalytic", "max_error": "1e-3"} for s in steps}}}
    return d


@pytest.mark.slow
def test_the_cache_serves_a_second_pricing_without_enumerating(priced, truncated, monkeypatch, tmp_path):
    """The second step_census of the same policy and step reads the entry and enumerates nothing, with the same result.
    Production change that would fail this: a key that moves between two runs of the same inputs."""
    _doc, policy, coherent = priced
    first = po.step_census(policy, coherent, "step1", n_workers=1)
    entries = list((tmp_path / "cache").glob("*.npz"))
    assert len(entries) == 1
    monkeypatch.setattr(po, "enumerate_rounds", lambda *a, **k: pytest.fail("enumerated despite a cache entry"))
    second = po.step_census(policy, coherent, "step1", n_workers=1)
    assert {k: second[k] for k in ("totals", "roots", "constantsSha256", "openings")} == \
        {k: first[k] for k in ("totals", "roots", "constantsSha256", "openings")}
    assert po.plan_of(second, "1e-7", Fraction(1, 10**7)) == po.plan_of(first, "1e-7", Fraction(1, 10**7))


@pytest.mark.slow
def test_a_damaged_or_foreign_entry_is_a_miss_never_a_price(priced, truncated, tmp_path):
    """An entry whose key or shape does not match is ignored and recomputed. Production change that would fail this:
    trusting the file name instead of the key the entry carries."""
    _doc, policy, coherent = priced
    first = po.step_census(policy, coherent, "step1", n_workers=1)
    [entry] = list((tmp_path / "cache").glob("*.npz"))
    k = entry.stem
    e = phase_cache.decode(entry.read_bytes())
    entry.write_bytes(phase_cache.encode("0" * 64, e["counts"], e["roots"]))           # a foreign key
    assert phase_cache.load(k, ROUNDS, len(first["grid"])) is None
    entry.write_bytes(phase_cache.encode(k, e["counts"][:-1], e["roots"][:-1]))       # the wrong shape
    assert phase_cache.load(k, ROUNDS, len(first["grid"])) is None
    entry.write_bytes(b"not an archive")
    assert phase_cache.load(k, ROUNDS, len(first["grid"])) is None
    assert po.step_census(policy, coherent, "step1", n_workers=1)["roots"] == first["roots"]


def test_the_key_moves_with_every_input():
    grid = po.default_grid(22)
    base = phase_cache.key("a" * 64, "step1", grid, 4095, 5625)
    assert base == phase_cache.key("a" * 64, "step1", grid, 4095, 5625)
    for other in (phase_cache.key("b" * 64, "step1", grid, 4095, 5625), phase_cache.key("a" * 64, "step5", grid, 4095, 5625),
                  phase_cache.key("a" * 64, "step1", grid[:-1], 4095, 5625), phase_cache.key("a" * 64, "step1", grid, 4094, 5625),
                  phase_cache.key("a" * 64, "step1", grid, 4095, 5624)):
        assert other != base


@pytest.mark.slow
def test_shards_merge_into_exactly_the_unsharded_enumeration(priced, truncated, tmp_path, monkeypatch):
    """Three shards of Step 1, merged, are the same cache entry as one enumeration, and pricing then reads it.
    Production change that would fail this: shard ranges that skip or repeat a round, or a merge that reorders them."""
    doc, policy, coherent = priced
    document = document_with(doc, "step1")
    shards = [phase_shard.compute(document, "step1", i, 3, n_workers=1) for i in range(3)]
    assert [phase_cache.decode(s)["lo"] for s in shards] == [0, 4, 8]
    path = phase_shard.merge(document, "step1", list(reversed(shards)))
    merged = phase_cache.decode(path.read_bytes())
    path.unlink()
    whole = po.step_census(policy, coherent, "step1", n_workers=1)
    assert merged["roots"] == whole["roots"]
    phase_shard.merge(document, "step1", shards)
    monkeypatch.setattr(po, "enumerate_rounds", lambda *a, **k: pytest.fail("enumerated despite the merged shards"))
    assert po.step_census(policy, coherent, "step1", n_workers=1)["totals"] == whole["totals"]


@pytest.mark.slow
def test_a_merge_refuses_gaps_overlaps_and_foreign_shards(priced, truncated):
    doc, _policy, _coherent = priced
    document = document_with(doc, "step1", "step5")
    s1 = [phase_shard.compute(document, "step1", i, 3, n_workers=1) for i in range(3)]
    with pytest.raises(phase_shard.ShardError, match="cover 8 of 12 rounds"):
        phase_shard.merge(document, "step1", s1[:2])
    with pytest.raises(phase_shard.ShardError, match="gap or overlap"):
        phase_shard.merge(document, "step1", [s1[0], s1[2]])
    with pytest.raises(phase_shard.ShardError, match="gap or overlap"):
        phase_shard.merge(document, "step1", [s1[0], s1[0], s1[1], s1[2]])
    s5 = phase_shard.compute(document, "step5", 0, 1, n_workers=1)
    with pytest.raises(phase_shard.ShardError, match="computed for another"):
        phase_shard.merge(document, "step1", [s5])
    with pytest.raises(phase_shard.ShardError, match="does not catalyse 'step1'"):
        phase_shard.merge(document_with(doc, "step5"), "step1", s1)


def test_the_plan_sizes_shards_from_calls_times_leaves():
    assert phase_shard.shard_count(4095, 5625) == 1
    assert phase_shard.shard_count(4095, 15_000) == 2
    assert phase_shard.shard_count(4095, 177_147) == 19
    with pytest.raises(phase_shard.ShardError, match="exceeds the intake envelope"):
        phase_shard.shard_count(4095, 10 ** 6)
    ranges = [phase_shard.shard_range(4095, i, 13) for i in range(13)]
    assert ranges[0][0] == 0 and ranges[-1][1] == 4095 and all(a[1] == b[0] for a, b in zip(ranges, ranges[1:]))


@pytest.mark.slow
def test_the_plan_of_a_document(priced):
    doc, _policy, _coherent = priced
    assert phase_shard.plan(doc) == []
    assert phase_shard.plan(document_with(doc, "step2", "step4")) == []
    assert phase_shard.plan(document_with(doc, "step1", "step2", "step5")) == [
        {"step": "step1", "index": 0, "count": 1}, {"step": "step5", "index": 0, "count": 1}]


@pytest.mark.slow
def test_the_plan_of_a_design_that_carries_synthesis_methods(priced):
    """A catalytic design with a global synthesis method plans the matrix it plans without it: the planner reads the
    design publication prices, with the rotation methods split off first. Production change that would fail this:
    reading the compiled selection as it stands, which refuses the `synthesis` key and so plans no shard (the publish
    job then enumerates Steps 1 and 5 in-job)."""
    doc, _policy, _coherent = priced
    plain = document_with(doc, "step1", "step2", "step5")
    methods = deepcopy(plain)
    methods["submitted_full_run"]["design"]["synthesis"] = {"global": "mixed_fallback"}
    assert phase_shard.plan(plain) == [{"step": "step1", "index": 0, "count": 1}, {"step": "step5", "index": 0, "count": 1}]
    assert phase_shard.plan(methods) == phase_shard.plan(plain)


@pytest.mark.slow
def test_the_plan_of_a_tree_document_reads_the_tree_through_its_provider():
    """A tree's print plans shards as a band policy's does: the same leaf census, over the tree's own calls."""
    from tree_route import starter
    from tree_route.tests.test_tree_route import document
    doc = document(starter.EXAMPLES["bands"]())
    doc["submitted_readout"] = "semiclassical"
    plan = phase_shard.plan(document_with(doc, "step1", "step2", "step5"))
    assert [(e["step"], e["index"]) for e in plan] == [("step1", 0), ("step5", 0)] and plan[0]["count"] == plan[1]["count"]
    assert phase_shard.plan(document_with(doc, "step2", "step4")) == []
