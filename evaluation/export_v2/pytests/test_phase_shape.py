"""The per-shape phase-step rule (`phase_overlay.shape_plan`, `phase-step-cma-shape-v2`), used only for a step that
declares `max_leaf_bits`: the exact choice, the rotation accounting, the named refusals, and that a step without a
cutoff is priced by the single-shape rule exactly as before."""
from __future__ import annotations

import itertools
import random
import sys
from fractions import Fraction
from pathlib import Path

import pytest

EVALUATION = Path(__file__).resolve().parents[2]
if str(EVALUATION) not in sys.path:
    sys.path.insert(0, str(EVALUATION))

from export_v2 import leaf_census as lc, phase_overlay as po, pp_provider as ppv  # noqa: E402
from tree_route import starter  # noqa: E402


def brute(scs, allowance):
    best = None
    for W in sorted({W for W, _ in scs[0]["grid"]}):
        per = [[(G, *sc["totals"][(W, G)]) for (w, G) in sc["grid"] if w == W] for sc in scs]
        for combo in itertools.product(*per):
            a = sum(o[1] for o in combo)
            u = sum((o[3] for o in combo), Fraction(0))
            if 2 * po.PI_UP * u / (1 << W) <= allowance:
                key = (a, W, tuple(o[0] for o in combo))
                best = key if best is None or key < best else best
    return best


def test_the_choice_is_the_exact_lexicographic_minimum():
    """Fails if the per-W Pareto merge drops a partial choice some completion of which is the minimum."""
    rng = random.Random(7)
    for _ in range(40):
        scs = []
        for _s in range(rng.randint(1, 3)):
            grid = [(W, G) for W in (40, 41, 42) for G in range(rng.randint(0, 2), rng.randint(3, 6))]
            scs.append({"grid": grid, "totals": {wg: (rng.randint(0, 50), rng.randint(0, 3),
                                                      Fraction(rng.randint(1, 1 << 30))) for wg in grid}})
        allowance = Fraction(rng.randint(1, 50), 100)
        want = brute(scs, allowance)
        if want is None:
            with pytest.raises(po.QftOverlayRefused, match="no gradient width"):
                po.choose_shapes("step2", scs, allowance, "x")
            continue
        got = po.choose_shapes("step2", scs, allowance, "x")
        assert (got["ands"], got["W"], got["Gs"]) == want


def test_the_cutoff_is_a_positive_integer():
    assert po.parse_cutoffs({"step2": {"backend": "catalytic", "max_error": "1e-3", "max_leaf_bits": 24}}) == {"step2": 24}
    assert po.parse_cutoffs({"step2": {"backend": "catalytic", "max_error": "1e-3"}}) == {}
    for bad in (0, -3, True, 2.0, "24"):
        with pytest.raises(po.QftOverlayRefused, match="max_leaf_bits"):
            po.parse_phase({"step2": {"backend": "catalytic", "max_error": "1e-3", "max_leaf_bits": bad}})


@pytest.fixture(scope="module")
def mixed():
    tp = ppv.TreeProvider(starter.EXAMPLES["mixed"]())
    return tp, tp.coherent(0.01)


def test_a_cutoff_keeps_the_wider_shapes_as_rotations(mixed):
    """Fails if a rotation shape's sites leave the census, or a catalytic shape loses its own guard."""
    tp, tc = mixed
    part = int(lc.part_of(tc, "step2")["rotations"])
    allowance = po.allowance_of("step2", "1e-3")
    for cut in (1574, 24, 22):
        p = po.shape_plan(tp, tc, "step2", "1e-3", allowance, cut)
        assert p["rule"] == po.SHAPE_RULE and p["maxLeafBits"] == cut
        assert p["sitesRemoved"] + p["rotationSites"] == part
        assert all(e["catalytic"] == (e["n"] <= cut) for e in p["shapes"])
        assert all(e["G"] not in e["grid"]["G"] for e in p["shapes"] if e["catalytic"])
        assert p["bound"] <= allowance
    with pytest.raises(po.QftOverlayRefused, match="leaves no catalytic leaf shape"):
        po.shape_plan(tp, tc, "step2", "1e-3", allowance, 1)


def test_without_a_cutoff_the_single_shape_rule_decides(mixed):
    """No cutoff: the single-shape rule, one guard for every leaf shape on the grid G in [n_max - 12, n_max]. On this
    tree's Step 2 (leaves of 22 to 1574 bits) its cheapest guard lies on that grid's low edge, so it is refused by name;
    declaring max_leaf_bits is what prices such a step."""
    tp, tc = mixed
    steps = po.parse_phase({"step2": {"backend": "catalytic", "max_error": "1e-3"}})
    with pytest.raises(po.QftOverlayRefused, match=r"edge of the grid W in \[32, 64\], G in \[1562, 1574\]"):
        po.phase_plan(tp, tc, steps, cutoffs={})
