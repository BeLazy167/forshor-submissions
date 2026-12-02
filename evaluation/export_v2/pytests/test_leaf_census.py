"""The phase-product leaf census: every product leaf of Steps 1, 2, 4 and 5, its exact turn and its multiplicity.

Every test names the production change in `export_v2/leaf_census.py` that would fail it. The policy is the recorded
compiled semiclassical fixture `readout_submitted_931bbf1`, priced by the frozen engine at n = 2048, delta = 1e-2; the
turns are taken on the pinned board instance `data/board_instance.json`.

The independent reference is a separate exact model of the census (`synthback.census.build.CensusModel.leaf_sources`
over `synthback.twin.pp._tree`). It binds its own engine pin, which cannot share a process with this tree's engine, so
it runs in a subprocess; the test is skipped, naming the reason, when that checkout is absent.
"""
from collections import Counter
from fractions import Fraction
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

import pytest

from export_v2 import engine, leaf_census as lc
from intake_v2 import policy_from_document

DATA = Path(__file__).parent / "data"
_ROOT = Path(__file__).resolve().parents[3]
#: An independent reference model of the census, located by $SYNTHESIS_BENCH; without it the cross-checks are skipped.
BENCH = Path(os.environ.get("SYNTHESIS_BENCH") or "/nonexistent")
STEPS = ("step1", "step2", "step4", "step5")
#: The engine's rotation sites per step on the fixture (`price_full(...)["parts"][...]["rotations"]`).
ENGINE_SITES = {"step1": 506_756_250, "step2": 506_756_250, "step4": 2_027_025_000, "step5": 506_756_250}
#: Rounds (exponent bits) of Steps 1 and 5 checked against the reference: the first, an interior one, the last.
ROUNDS = (0, 1234, 4094)
#: sha256 of `data/board_instance.json` (entry `n2048_0` of the reference model's `census/instances.json`).
INSTANCE_SHA256 = "f56933f89b8ddb37f9f926ea83b6112107c5249caaa6037c9f5fc563fa3a6a27"
SOURCE_SHA256 = "2662aa36c0a61defe8516c11fa8d7e13b18da2bf6976e2d48a8c071bfad1593d"


@pytest.fixture(scope="module")
def policy():
    eng = engine.load()
    compiled = json.loads(gzip.decompress((DATA / "readout_submitted_931bbf1.json.gz").read_bytes()))
    return policy_from_document(eng, compiled["document"]).with_widths("exact")


@pytest.fixture(scope="module")
def priced(policy):
    return policy, engine.load().fullalg.price_full(policy, 2048, 1e-2, detail=True)


def _multiset(leaves):
    out = Counter()
    for leaf in leaves:
        out[(leaf.tau, leaf.lx, leaf.lz)] += leaf.mult
    return out


# --------------------------------------------------------------------------- the pinned instance


def test_instance_pinned(tmp_path, monkeypatch):
    """The board instance is pinned by its bytes, and those bytes enter the rule fingerprint. Production change that
    would fail this: reading another instance, editing the pinned file, or a rule fingerprint blind to the instance."""
    assert lc.instance_fingerprint() == sha256(lc.BOARD_INSTANCE.read_bytes()).hexdigest() == INSTANCE_SHA256
    doc = json.loads(lc.BOARD_INSTANCE.read_text())
    assert doc["source"]["entry"] == doc["instance"]["label"] == "n2048_0"
    assert doc["source"]["sha256"] == SOURCE_SHA256
    inst = lc.board_instance()
    assert inst.label == "n2048_0" and inst.N.bit_length() == 2048 and inst.N % 2 == 1 and inst.N == inst.p * inst.q
    assert 1 < inst.a < inst.N
    if (BENCH / "census" / "instances.json").is_file():   # the copy is the source's entry, unchanged
        raw = (BENCH / "census" / "instances.json").read_bytes()
        assert sha256(raw).hexdigest() == SOURCE_SHA256
        assert [d for d in json.loads(raw)["instances"] if d["label"] == "n2048_0"] == [doc["instance"]]

    rule = lc.rule_fingerprint()
    assert rule == lc.rule_fingerprint()
    moved = tmp_path / "board_instance.json"
    moved.write_bytes(lc.BOARD_INSTANCE.read_bytes().replace(b'"n2048_0"', b'"n2048_x"', 1))
    monkeypatch.setattr(lc, "BOARD_INSTANCE", moved)
    assert lc.instance_fingerprint() != INSTANCE_SHA256
    assert lc.rule_fingerprint() != rule


# --------------------------------------------------------------------------- the walk


def test_mixed_leaf_widths(policy):
    """A call that stops at an edge chunk keeps its own lx x lz leaf; a call that recurses lands on square leaves.
    Production change that would fail this: a census that assumes one leaf width per step (n = 2 lx), or that sizes
    every leaf from the step's widest one."""
    lp = lc.l2q_policy(policy)
    # Below the policy's lowest band every node is a leaf, so an unequal call is one lx != lz leaf.
    lx, lz, paths = lc.tree(lp, 9, 13)
    assert (lx, lz, paths) == (9, 13, ((1, 1),))
    sx, sz, spaths = lc.tree(lp, 2050, 2050)
    assert sx == sz < 2050 and sum(m for _, m in spaths) > 1

    phi = Fraction(3, 1 << 20)
    shared = lc.leaves_of_subs(lp, ((9, 13, 5), (2050, 2050, 1)), phi)
    widths = Counter()
    for leaf in shared:
        widths[(leaf.lx, leaf.lz)] += leaf.mult
        assert 0 <= leaf.tau < 1
    assert widths == Counter({(9, 13): 1, (sx, sz): sum(m for _, m in spaths)})
    edge = [leaf for leaf in shared if (leaf.lx, leaf.lz) == (9, 13)]
    assert edge == [lc.Leaf(tau=(phi * 5 / 2) % 1, lx=9, lz=13, mult=1)]
    assert lc.sites_of(shared) == 22 * 1 + 2 * sx * sum(m for _, m in spaths)


# --------------------------------------------------------------------------- against the engine


@pytest.mark.slow
@pytest.mark.parametrize("step", STEPS)
def test_sites_match_engine(priced, step):
    """22 rotations per 11 x 11 leaf, times leaves per call, times calls, is the engine's own site count for the step.
    Production change that would fail this: a wrong balanced split, a dropped sub-product, or the wrong call count."""
    policy, coherent = priced
    census = lc.leaf_census(policy, coherent, step, lc.board_instance())
    row = lc.part_of(coherent, step)
    leaves = census.leaves_per_call
    assert census.calls == int(row["count"])
    assert census.sites == 22 * leaves * census.calls == int(row["rotations"]) == ENGINE_SITES[step]
    if step in ("step1", "step5"):
        assert census.shared is None and len(census.per_call) == census.calls == 4095
        first = census.per_call[0]
        assert sum(leaf.mult for leaf in first) == leaves and all((x.lx, x.lz) == (11, 11) for x in first)
    else:
        assert census.per_call is None
        assert sum(leaf.mult for leaf in census.shared) == leaves
        assert all((x.lx, x.lz) == (11, 11) and 0 <= x.tau < 1 for x in census.shared)


# --------------------------------------------------------------------------- against the independent reference

_REFERENCE = r"""
import json, sys
from collections import Counter
from fractions import Fraction
sys.path.insert(0, sys.argv[1])
from synthback.census import build
from synthback.census.boards import policy_from_json
from synthback.instances import load_instances
from synthback.twin.pp import _tree
req = json.loads(sys.stdin.read())
inst = {i.label: i for i in load_instances(build.DEFAULT_INSTANCES)}["n2048_0"]
P = policy_from_json(req["policy"])
m = build.census_model("local", inst, policy=P)

def multiset(srcs):
    acc = Counter()
    for L in srcs:
        for p, k in L.paths:
            acc[(str((Fraction(L.phi) * L.mult * p / 2) % 1), L.lx, L.lz)] += k
    return sorted([t, a, b, k] for (t, a, b), k in acc.items())

out = {"calls": {}, "steps": {}, "trees": {}}
for step, rounds in req["steps"].items():
    name = "step4_pp" if step == "step4" else step
    out["calls"][step] = m.invs[name].count
    if rounds is None:
        out["steps"][step] = multiset(m.leaf_sources(name, None))
    else:
        out["steps"][step] = {str(e): multiset(m.leaf_sources(name, e)) for e in rounds}
for a, b in req["trees"]:
    lx, lz, paths, _ = _tree(m.policy, a, b)
    out["trees"][f"{a}x{b}"] = [lx, lz, sorted([str(p), k] for p, k in paths)]
print(json.dumps(out))
"""


@pytest.fixture(scope="module")
def reference(policy):
    if not (BENCH / "src" / "synthback" / "census" / "build.py").is_file():
        pytest.skip("the independent reference model is absent; set SYNTHESIS_BENCH to cross-check")
    req = {"policy": policy.to_json(), "trees": [[9, 13], [2050, 2050], [2049, 2050]],
           "steps": {s: (list(ROUNDS) if s in ("step1", "step5") else None) for s in STEPS}}
    run = subprocess.run([sys.executable, "-B", "-c", _REFERENCE, str(BENCH / "src")], input=json.dumps(req),
                         capture_output=True, text=True, timeout=1800, env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
    assert run.returncode == 0, run.stderr[-4000:]
    return json.loads(run.stdout)


def _same(got, want):
    """Equal multisets, or a short account of the difference (a full diff runs to thousands of 2048-bit turns)."""
    if got == want:
        return True
    extra, missing = got - want, want - got
    pytest.fail(f"{sum(got.values())} leaves vs the reference's {sum(want.values())}: {len(extra)} keys only here, "
                f"{len(missing)} only in the reference (first here: {next(iter(extra), None)})", pytrace=False)


def _from_reference(rows):
    return Counter({(Fraction(t), a, b): k for t, a, b, k in rows})


@pytest.mark.slow
@pytest.mark.parametrize("step", STEPS)
def test_matches_reference_model(priced, reference, step):
    """The multiset of (tau, lx, lz, mult) equals the reference model's leaf sources for every step (Steps 1 and 5 on
    three rounds). Production change that would fail this: a different phi per step or round, a dropped or wrong
    phi multiplier of a balanced sub-product, or an inexact Toom path weight."""
    policy, coherent = priced
    census = lc.leaf_census(policy, coherent, step, lc.board_instance())
    assert census.calls == reference["calls"][step]
    if step in ("step1", "step5"):
        for e in ROUNDS:
            assert _same(_multiset(census.per_call[e]), _from_reference(reference["steps"][step][str(e)])), (step, e)
        assert _multiset(census.per_call[ROUNDS[0]]) != _multiset(census.per_call[ROUNDS[1]])
    else:
        assert _same(_multiset(census.shared), _from_reference(reference["steps"][step]))


@pytest.mark.slow
def test_tree_matches_reference_model(policy, reference):
    """The ported recursion gives the reference model's leaf widths and exact path weights, an edge chunk included.
    Production change that would fail this: a different limb, child width or coefficient order in `tree`."""
    lp = lc.l2q_policy(policy)
    for key, (lx, lz, paths) in reference["trees"].items():
        a, b = map(int, key.split("x"))
        got = lc.tree(lp, a, b)
        assert (got[0], got[1]) == (lx, lz), key
        assert Counter({Fraction(p): k for p, k in got[2]}) == Counter({Fraction(p): k for p, k in paths}), key
