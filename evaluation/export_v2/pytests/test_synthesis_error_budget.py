"""The error budget of every synthesis design stays inside the synthesis pool delta / 2.

The run's failure probability is bounded through trace distance: an operator-norm error eps on a unitary contributes at
most eps; a channel at unnormalized diamond distance D contributes at most D / 2. Per design the ledger is rebuilt HERE
from its parts -- not read from the overlay -- and checked:

1. every QFT family's bound is within its declared allowance;
2. allowances + the catalyst's preparation budget + the rotation share <= pool, the share being R eps for a
   Ross-Selinger rotation, R eps for a fallback or mixed-fallback rotation (priced by the engine's law at the run's own
   eps, i.e. synthesised at diamond 2 eps), and R g / 2 for a direct rotation, g the certified diamond target of the table
   point actually used, which must be <= 2 eps;
3. the same with the actual bounds in place of the allowances;
4. pool = delta / 2, so the total stays below delta. Beside the HRS-PP-hybrid the share must fit the synthesis budget
   the hybrid's own ledger leaves.

Production change that would fail this: a law read at another tolerance than the run's, a direct lookup at a coarser point
than 2 eps, or a re-division of the pool.
"""
from fractions import Fraction
import math

import pytest

from export_v2 import fallback_overlay as fo, synthesis_table as st

import _hybrid_support as S

DELTA = Fraction(1, 100)
POOL = DELTA / 2
CAT = {"backend": "catalytic", "target": "approximate", "max_error": "25e-5"}
BAND = {"backend": "ross_selinger", "target": "approximate", "max_error": "25e-5"}
FAM3 = ("data", "work", "scratch")

#: (name, QFT design, synthesis selection) on the measured reference route
DESIGNS = [
    ("fallback", None, {"global": "fallback"}),
    ("mixed fallback", None, {"global": "mixed_fallback"}),
    ("direct", None, {"global": "direct"}),
    ("scratch fallback", None, {"scratch": "fallback"}),
    ("per-site mix", None, {"global": "mixed_fallback", "step2": "direct", "scratch": "ross_selinger", "step1": "fallback"}),
    ("banded + fallback", {f: BAND for f in FAM3}, {"global": "fallback"}),
    ("banded + direct", {f: BAND for f in FAM3}, {"global": "direct"}),
    ("banded, data mixed fallback", {f: BAND for f in FAM3}, {"data": "mixed_fallback"}),
    ("catalytic + global mixed fallback", {f: CAT for f in FAM3}, {"global": "mixed_fallback"}),
    ("catalytic + global direct", {f: CAT for f in FAM3}, {"global": "direct"}),
    ("banded data, catalytic work + per-site mix", {"data": BAND, "work": CAT},
     {"global": "fallback", "step2": "direct", "data": "mixed_fallback", "scratch": "ross_selinger"}),
]


@pytest.fixture(scope="module")
def ref():
    return S.template_policy(), S.coherent_of("template")


def share(out, eps):
    """The rotation share, rebuilt from the sites: R eps for the formula and the laws, R g / 2 for direct."""
    total, grids = Fraction(0), []
    for site, v in out["sites"].items():
        r = int(v["rotations"])
        if not r:
            continue
        if v["method"] == "direct":
            g = max(Fraction(p["eps"]) for p in st.load_table()["points"] if Fraction(p["eps"]) <= 2 * eps)
            grids.append(g)
            total += r * g / 2
        else:
            if v["method"] in fo.LAWS:
                a, b = fo.LAWS[v["method"]]["a"], fo.LAWS[v["method"]]["b"]
                assert v["tPerRotation"] == pytest.approx(a * math.log2(1 / (2 * float(eps))) + b, rel=1e-12), \
                    f"{site}: the law is read at the run's own tolerance"
            total += r * eps
    return total, grids


def prep_share(out):
    """The catalyst's preparation: n rotations at prep / n each fit the preparation budget under every method."""
    prep = out.get("catalystPrep")
    if not prep:
        return
    n, budget = int(prep["rotations"]), Fraction(prep["prepBudget"])
    if prep["method"] == "direct":
        g = Fraction(prep["rate"]["gridEps"])
        assert g <= 2 * budget / n and n * g / 2 <= budget
    else:
        a, b = fo.LAWS[prep["method"]]["a"], fo.LAWS[prep["method"]]["b"]
        assert prep["rate"]["rate"] == pytest.approx(a * math.log2(1 / (2 * float(budget / n))) + b, rel=1e-12)


@pytest.mark.slow
@pytest.mark.parametrize("name,design,rotations", DESIGNS, ids=[d[0] for d in DESIGNS])
def test_every_reference_design_stays_inside_the_synthesis_pool(ref, name, design, rotations):
    from export_v2 import readout_overlay, readout_qft_overlay
    P, coh = ref
    base = readout_qft_overlay.project(P, coh, design) if design else readout_overlay.project(P, coh)
    out = fo.project(base, fo.sites_of(coh, base, rotations, route="reference-measured"), route="reference-measured")
    budget = base.get("budget") or {}
    pool = Fraction(budget["pool"]) if budget else POOL
    eps = fo.exact_eps(base)
    families = base.get("families") or {}
    allowances = sum((Fraction(v["allowance"]) for v in families.values()), Fraction(0))
    bounds = sum((Fraction(v["errorBound"]) for v in families.values()), Fraction(0))
    for f, v in families.items():
        assert Fraction(v["errorBound"]) <= Fraction(v["allowance"]), f
    prep = Fraction(budget.get("prepBudget") or 0)
    rot, grids = share(out, eps)
    # the sites the overlay did not name keep the formula: their share is R eps as well
    rot += (int(base["rotations"]) - sum(int(v["rotations"]) for v in out["sites"].values())) * eps
    prep_share(out)
    assert pool == POOL == DELTA / 2
    assert allowances + prep + rot <= pool and bounds + prep + rot <= pool
    assert all(g <= 2 * eps for g in grids)
    assert out["tExpected"] < base["T"]


@pytest.mark.slow
@pytest.mark.parametrize("method", ["fallback", "mixed_fallback", "direct", "steps"])
def test_every_hybrid_design_stays_inside_the_hybrids_synthesis_budget(ref, method):
    from export_v2 import comparator_overlay as co, hybrid_census as hc, readout_overlay
    P, coh = ref
    base = co.project(P, coh, hc.bind_compiled_hybrid(P, S.doc("B"), verifier_pin=readout_overlay.VERIFIER_PIN,
                                                      lean_source=b"source"))
    rotations = ({"step1": "direct", "step2": "fallback", "step4": "direct", "step5": "mixed_fallback",
                  "global": "mixed_fallback"} if method == "steps" else {"comparator": method, "global": method})
    out = fo.project(base, fo.sites_of(coh, base, rotations, route="hybrid-measured"), route="hybrid-measured")
    eps = fo.exact_eps(base)
    rot, grids = share(out, eps)
    assert Fraction(base["budget"]["pool"]) == POOL
    assert rot <= Fraction(base["budget"]["synthesisBudget"]) and all(g <= 2 * eps for g in grids)
    assert out["tExpected"] < base["T"]
