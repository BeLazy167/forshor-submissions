"""The PhaseProduct provider seam (`export_v2/pp_provider.py`): calibration and one smoke per consumer.

Calibration: the tree `bands` (a tree that defers to the bands at every call) is the band policy, so every consumer must
return the same numbers from `TreeProvider` as from the band policy itself, which is today's code call for call. A
consumer that still read the band policy behind the provider's back, or a provider method that drifted from the engine,
fails here. Smoke: a tree with explicit nodes through each consumer gives a priced, self-consistent answer.
"""
from __future__ import annotations

import sys
from collections import Counter
from pathlib import Path

import pytest

EVALUATION = Path(__file__).resolve().parents[2]
if str(EVALUATION) not in sys.path:
    sys.path.insert(0, str(EVALUATION))

from export_v2 import (aqft_overlay as ao, engine, hybrid_census as hc, comparator_overlay as co,  # noqa: E402
                       leaf_census as lc, pp_provider as ppv, qft_overlay, readout_overlay, readout_qft_overlay as rq,
                       tree_overlay)
from tree_route import starter  # noqa: E402

CAT = {"backend": "catalytic", "target": "approximate", "max_error": "25e-5"}
QFT3 = {f: CAT for f in ("data", "work", "scratch")}
#: An approximate-QFT driver with every choice, `arithmeticCT` priced from the run's own phase products.
DRIVER = {"schema": ao.SCHEMA, "work": {"choice": "arithmeticCT", "t": 38}, "dataCarry": {"choice": "directCT", "t": 85},
          "scratch": {"choice": "classic", "m": 60}}
NUMBERS = ("T", "TBase", "rotations", "tPerRotation", "eps", "catalystQubits", "workspaceQubits", "qubits")


@pytest.fixture(scope="module")
def band():
    raw = starter.EXAMPLES["bands"]()
    policy = tree_overlay.policy_of(raw)
    return policy, engine.load().fullalg.price_full(policy, 2048, 1e-2, detail=True), raw


@pytest.fixture(scope="module")
def as_tree(band):
    pp = ppv.TreeProvider(band[2])
    return pp, pp.coherent(1e-2)


@pytest.fixture(scope="module")
def mixed():
    pp = ppv.TreeProvider(starter.EXAMPLES["mixed"]())
    return pp, pp.coherent(1e-2)


def _numbers(d):
    return {k: d[k] for k in NUMBERS if k in d}


def test_the_tree_bands_coherent_result_is_the_engines(band, as_tree):
    _, coherent, _ = band
    _, tc = as_tree
    keys = ("n", "delta", "width_rule", "negate", "T", "T_base", "rotations", "T_per_rotation", "eps", "qubits",
            "qubits_layout", "qubits_peak", "peak_base_registers", "peak_extra", "widths", "trial_count", "end_to_end")
    assert {k: tc[k] for k in keys} == {k: coherent[k] for k in keys}
    drop = lambda p: {k: v for k, v in p.items() if k != "ladder"}
    assert [drop(p) for p in tc["parts"]] == [drop(p) for p in coherent["parts"]]


def test_the_provider_answers_are_the_engines_on_bands(band, as_tree):
    fa = engine.load().fullalg
    bp, tp = ppv.of(band[0]), as_tree[0]
    w = band[1]["widths"]
    neg = band[1]["negate"]
    assert list(bp.phase_peaks(w["yW"], w["workW"], w["scratchW"], neg)) == tp.phase_peaks(w["yW"], w["workW"],
                                                                                          w["scratchW"], neg)
    for n in (w["xW"], w["yW"] + 1, w["workW"], w["scratchW"]):
        a, b = bp.qft_cost(n, fa.HEADLINE), tp.qft_cost(n, fa.HEADLINE)
        assert (a.base, a.rot) == (b.base, b.rot)
        assert bp.qft_workspace_need(n) == tp.qft_workspace_need(n)
        assert bp.qft_peak(n, neg) == tp.qft_peak(n, neg)
    for a, b in ((w["yW"] + 1, w["workW"] + 1), (w["workW"] + 1, w["scratchW"] + 1), (35, 35)):
        assert tuple(bp.reserve_need(a, b)) == tp.reserve_need(a, b)
        assert bp.peak_reserve(a, b, neg) == tp.peak_reserve(a, b, neg)
        assert bp.site_peak(a, b, neg) == tp.site_peak(a, b, neg)
        x, y = bp.site_cost(("phase_product", a, b), neg), tp.site_cost(("phase_product", a, b), neg)
        assert (x.base, x.rot) == (y.base, y.rot)


def test_qft_readout_and_joint_overlays_calibrate(band, as_tree):
    P, coherent, _ = band
    tp, tc = as_tree
    assert _numbers(qft_overlay.project(P, coherent, QFT3)) == _numbers(qft_overlay.project(tp, tc, QFT3))
    assert readout_overlay.project(P, coherent) == readout_overlay.project(tp, tc)
    assert _numbers(rq.project(P, coherent, QFT3)) == _numbers(rq.project(tp, tc, QFT3))


def test_the_hybrid_comparator_calibrates(band, as_tree):
    P, coherent, _ = band
    tp, tc = as_tree
    for readout in ("measured", "coherent"):
        b_band = hc.port_binding(hc.board_lp(P), readout=readout)
        b_tree = hc.port_binding(tp, readout=readout)
        assert (b_band.pools, b_band.terms, b_band.static) == (b_tree.pools, b_tree.terms, b_tree.static)
        assert _numbers(co.project(P, coherent, b_band)) == _numbers(co.project(tp, tc, b_tree))


def test_the_aqft_driver_calibrates(band, as_tree):
    P, coherent, _ = band
    tp, tc = as_tree
    for measured in (True, False):
        b, t = ao.project(P, coherent, DRIVER, measured=measured), ao.project(tp, tc, DRIVER, measured=measured)
        assert _numbers(b) == _numbers(t) and b["roles"] == t["roles"]


def test_the_standalone_primitive_calibrates(band, as_tree):
    """The standalone layout (`primitive_overlay._schedule`) over the tree that defers to the bands is the band policy's,
    and so is the primitive priced on it: a tree's standalone price is the one policy's rule, over its own calls."""
    from export_v2 import primitive_overlay as po
    P, _, raw = band
    tp, _ = as_tree
    eng = engine.load()
    import tcost.bloqs  # noqa: F401  (the layout reads eng.tcost.bloqs)
    a = po._schedule(eng, P.with_widths("exact"), 2048)
    b = po._schedule(eng, tp, 2048)
    assert {k: v for k, v in b.items() if k != "paths"} == {k: a[k] for k in b if k != "paths"}
    for carry in (0, 7, 30):
        assert po._peak(a, carry) == po._peak(b, carry)
    fa = eng.fullalg
    view_band = eng.policy_view.view(P.with_widths("exact"), 2048, 1e-2, "t")
    view_tree = tree_view_of(raw)
    sel = {"schema": po.SELECTION_SCHEMA, "scope": "pp", "backend": "catalytic-b2"}
    bits, _ = po.uniform_b(a["sites"], __import__("fractions").Fraction("0.01"))
    words = {f"{(1 << j) - 1}/{1 << j}": "H" for j in range(4, bits + 1)}
    assert po.project(P, view_band, sel, preparation=words) == po.project(tp, view_tree, sel, preparation=words)
    assert fa.HERO_N == 2048


def tree_view_of(raw):
    from export_v2 import tree_view
    return tree_view.pp_view(raw, 2048, 1e-2, "t")


def test_a_mixed_trees_standalone_layout_is_its_own_calls(mixed):
    """Over explicit nodes the layout is the sum over the tree's calls, and the peak the deepest of its paths."""
    from export_v2 import primitive_overlay as po, tree_view
    tp, _ = mixed
    import tcost.bloqs  # noqa: F401
    sched = po._schedule(engine.load(), tp, 2048)
    view = tree_view.pp_view(tp.raw, 2048, 1e-2, "t")
    assert sched["sites"] == view["gate_counts"]["rotation"] and sched["leafCalls"] == view["leaf_calls"]
    assert len(sched["paths"]) > 1
    assert po._peak(sched, 5) == sched["liveBase"] + 5 + max(
        max(p["tablePeak"], p["parentExtra"] + max(p["leafHold"], p["leafProducts"] + 5)) for p in sched["paths"])
    bits, _ = po.uniform_b(sched["sites"], __import__("fractions").Fraction("0.01"))
    words = {f"{(1 << j) - 1}/{1 << j}": "H" for j in range(4, bits + 1)}
    out = po.project(tp, view, {"schema": po.SELECTION_SCHEMA, "scope": "pp", "backend": "catalytic-b2"}, preparation=words)
    assert out["rankedT"] > sched["arithmeticT"] and out["qubits"] > 2 * 2048 and out["sites"] == sched["sites"]


def test_the_step_census_calibrates(band, as_tree):
    P, coherent, _ = band
    tp, tc = as_tree
    for step in ("step2", "step4"):
        b, t = lc.leaf_census(P, coherent, step), lc.leaf_census(tp, tc, step)
        assert (b.calls, b.sites, b.leaves_per_call, b.scale) == (t.calls, t.sites, t.leaves_per_call, t.scale)
        assert Counter(lc.leaf_weights(b.fact)) == Counter(lc.leaf_weights(t.fact))
        assert sorted(b.shared) == sorted(t.shared)


def test_a_mixed_tree_through_every_consumer(mixed):
    """Smoke: explicit nodes of two arities. Each consumer prices, and the answers hang together."""
    tp, tc = mixed
    assert sum(p["rotations"] for p in tc["parts"]) == tc["rotations"]
    assert tc["T"] == tree_overlay.price_full(tp.raw, [1e-2])["priced"][0]["T"]
    q = qft_overlay.project(tp, tc, QFT3)
    assert q["T"] < tc["T"] and q["rotations"] < tc["rotations"]
    r = readout_overlay.project(tp, tc)
    assert r["rounds"] == tc["widths"]["xW"] and r["TBase"] < tc["T_base"]
    j = rq.project(tp, tc, QFT3)
    assert j["T"] < r["T"]
    h = co.project(tp, tc, hc.port_binding(tp, readout="measured"))
    assert h["T"] > 0 and h["qubits"] > 0
    a = ao.project(tp, tc, DRIVER)
    assert a["readoutTBase"] == r["TBase"] and a["rotations"] < r["rotations"]
    # arithmeticCT's twiddles are the tree's own products (`comparator_overlay._approx_split` on the provider)
    work = a["roles"]["work"]
    assert (work["TBase"], work["rotations"]) == co._approx_split(tp, work["width"], 38, tc["negate"])
    c = lc.leaf_census(tp, tc, "step2")
    assert c.sites == int(lc.part_of(tc, "step2")["rotations"])


def test_a_tree_refuses_another_negation(mixed):
    tp, _ = mixed
    with pytest.raises(ValueError, match="negation"):
        tp.peak_reserve(35, 35, "legacy")


def test_the_tree_bands_full_census_is_the_engines(band):
    """The tree's whole-run gate counts and its three cross-check tiers (`tree_overlay.full_census`) on the tree `bands`
    are the engine's own `price_full` figures exactly."""
    _, coherent, raw = band
    c = tree_overlay.full_census(raw, 1e-2)
    for key in ("toffoli", "cnot", "clifford", "lean_grid_leaf_T", "literal_lean_T"):
        assert c[key] == coherent[key], key
    assert c["gate_counts"] == coherent["gate_counts"]
    for tier, want in coherent["cross_checks"].items():
        assert {k: c["cross_checks"][tier].get(k) for k in want} == want, tier
