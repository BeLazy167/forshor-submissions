"""A tree's full board prices the circuit ForShor certifies.

ForShor certifies a tree's balanced reference circuit (`TreePolicySubmission.orderFinding_correct_balanced`): the
reference layout over the tree, each site sized with the larger of the tree's own reserve and its default-rule split's
need (`PhaseProductLowerer.Reference.referenceSiteReserve`), and every site balanced through the tree
(`PhaseProductLowerer.Balanced.balance`, which splits wherever the tree's fit check passes). The full board prices the
engine's census of the reference run with the tree's reserves (`tree_overlay._price_full`). These tests rebuild the
certified circuit's layout and sites from ForShor's definitions, ported here, and require them to be the priced ones:
the same reserve on every register, every site split, and the same block products with the same counts.
"""
from __future__ import annotations

import json
import sys
from collections import Counter
from pathlib import Path

import pytest

EVALUATION = Path(__file__).resolve().parents[2]
if str(EVALUATION) not in sys.path:
    sys.path.insert(0, str(EVALUATION))

from export_v2 import tree_overlay  # noqa: E402
from tree_route import starter  # noqa: E402

FIXTURES = EVALUATION / "tree_route" / "fixtures"


def _sub(a, b):
    return a - b if a > b else 0


def default_plan(L, s):
    from engine.fullalg.l2q_full.policy_peak import default_plan as plan  # the engine's port of Balanced.defaultPlan
    return plan(L, s)


def plan_need(rn, lower, top, xw, zw):
    """ForShor `Balanced.planNeedOf rn`."""
    if not lower:
        r = rn(top, top)
        return _sub(top, xw) + r[0], _sub(top, zw) + r[1]
    (w, t), rest = lower[0], lower[1:]
    r, tail = rn(t, t), plan_need(rn, rest, top, _sub(xw, w), zw)
    return max(_sub(t, w) + r[0], tail[0]), max(_sub(t, zw) + r[1], tail[1])


def site_need(rn, wx, wz):
    """ForShor `Balanced.siteNeedOf rn defaultRule`."""
    if wz < wx:
        p = default_plan(wx, wz)
        return (0, 0) if p is None else plan_need(rn, p[0], p[1], wx, wz)
    if wx < wz:
        p = default_plan(wz, wx)
        if p is None:
            return (0, 0)
        x, z = plan_need(rn, p[0], p[1], wz, wx)
        return z, x
    return (0, 0)


def certified_layout(run, widths):
    """ForShor `PhaseProductLowerer.Reference.referenceWorkspaceNeed` over the tree, as the layout's reserves."""
    from engine.fullalg.l2q_full import policy_ir as pi
    rn = run.holder.reserve_need

    def sr(wx, wz):
        a, b = rn(wx, wz), site_need(rn, wx, wz)
        return max(a[0], b[0]), max(a[1], b[1])

    def qres(n):
        a, b = pi.qft_workspace_need(run.holder, n)
        return a + b

    xw, dw, ww, sw = widths["xW"], widths["yW"], widths["workW"], widths["scratchW"]
    s1, s2, s5, s4 = sr(dw + 1, ww + 1), sr(ww + 1, dw + 2), sr(dw + 2, ww + 1), sr(ww + 1, sw + 1)
    need = {"exponent": qres(xw),
            "data": max(2 + s1[0], 1 + qres(dw + 1), 2 + s2[1], 2 + s5[0]),
            "auxiliary": max(qres(ww), 1 + s1[1], 1 + s2[0], 1 + s4[0], 1 + s5[1]),
            "scratch": max(qres(sw), 1 + s4[1])}
    return {"x": need["exponent"], "y": max(2, need["data"]), "work": max(1, need["auxiliary"]),
            "scratch": max(1, need["scratch"])}


def certified_sites(run, raw_sites, caps):
    """The phase products of the balanced reference circuit through the tree: a site whose capacities hold its split's
    need runs one block product at (t, t) per lower block and at the top (`Balanced.splitGate`); any other site runs the
    product itself. Returns the products and whether every site split."""
    import sympy as sp
    rn = run.holder.reserve_need
    out, all_split = Counter(), True
    for site, k in raw_sites:
        name = site[0]
        if not name.startswith("balanced_"):
            continue
        a, b = int(site[1]), int(site[2])
        cx, cz = (int(sp.sympify(c).subs({s: caps[s.name] for s in sp.sympify(c).free_symbols})) for c in site[3:5])
        product = name[len("balanced_"):]
        need = site_need(rn, a, b)
        wide, narrow = (a, b) if b < a else (b, a)
        plan = default_plan(wide, narrow) if a != b else None
        if plan is not None and need[0] <= cx and need[1] <= cz:
            for _, t in plan[0]:
                out[(product, t, t)] += k
            out[(product, plan[1], plan[1])] += k
        else:
            all_split = False
            out[(product, a, b)] += k
    return out, all_split


CASES = ["ref_mixed", "anneal_free_min_qt", "narrow_live_min_t"]


def _raw(name):
    if name == "bands":
        return starter.EXAMPLES["bands"]()
    return json.loads((FIXTURES / f"{name}.json").read_text(encoding="utf-8"))["raw"]


@pytest.mark.slow
@pytest.mark.parametrize("name", CASES + ["bands"])
def test_the_priced_layout_is_the_certified_layout(name):
    run = tree_overlay.run_of(_raw(name))
    pr, core = run.f.pr, run.fa.core(tree_overlay.N)
    widths = dict(core.widths)
    assert pr.layout_need(run.holder, widths) == certified_layout(run, widths)


@pytest.mark.slow
@pytest.mark.parametrize("name", CASES + ["bands"])
def test_the_priced_sites_are_the_certified_sites(name):
    """Every site splits in the certified circuit, and the priced census's products are its block products, count for
    count (the QFT sites are the same calls on both sides)."""
    run = tree_overlay.run_of(_raw(name))
    pr, core = run.f.pr, run.fa.core(tree_overlay.N)
    caps = pr._caps(run.holder, tuple(sorted(dict(core.widths).items())))
    certified, all_split = certified_sites(run, core.raw_sites, caps)
    assert all_split, "a site of the certified circuit does not split, so the width-only Q would not be its count"
    priced = Counter()
    for (site, m) in pr.expand_sites(run.holder, core.raw_sites, core.balanced_doc, core.widths):
        if site[0] != "qft":
            priced[site] += m
    assert priced == certified


@pytest.mark.slow
@pytest.mark.parametrize("name", CASES)
def test_the_priced_peak_is_the_one_the_kernel_states(name):
    """The full board's Q is the base registers plus the extra `full_peak_extras` gives at the priced exponent width,
    the number `TreePolicyFullQubits.fullQubits` states for both."""
    raw = _raw(name)
    priced = tree_overlay.price_full(raw, [1e-2])
    extras = tree_overlay.full_peak_extras(raw)
    assert len(set(extras.values())) == 1
    assert priced["peak_extra"] == extras[4095]
    assert priced["qubits_peak"] == priced["peak_base_registers"] + extras[4095]
