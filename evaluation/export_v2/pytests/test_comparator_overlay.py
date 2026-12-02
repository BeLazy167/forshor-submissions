"""The hybrid comparator's measured and coherent price (`export_v2/comparator_overlay.py`).

Every test names the production change that would fail it. Policies: standardPolicy2 at the board's exact widths
and the shipped template policy the recorded hybrid exports carry; delta = 1e-2 unless stated.
"""
from fractions import Fraction
import math

import pytest

import _hybrid_support as S
from export_v2 import comparator_overlay as co, hybrid_census as hc, qft_overlay, readout_overlay

pytestmark = pytest.mark.slow
R = 4095
RS_EXACT = {"backend": "ross_selinger", "target": "exact"}
CAT_EXACT = {"backend": "catalytic", "target": "exact"}


def approx(max_error="25e-5", backend="ross_selinger"):
    return {"backend": backend, "target": "approximate", "max_error": max_error}


CAT_APPROX, RS_APPROX = approx(backend="catalytic"), approx("1e-4")
CT85 = hc.Cutoffs(85, 85, 85)


def lp():
    return S.lp_of(S.sp2("exact"))


def bound(readout="measured", cutoffs=hc.EXACT, balanced=True):
    return hc.port_binding(lp(), readout=readout, cutoffs=cutoffs, balanced=balanced)


def price(readout="measured", cutoffs=hc.EXACT, design=None, route=None, delta=1e-2, balanced=True, **kw):
    return co.project(S.sp2("exact"), S.coherent_of("sp2", delta), bound(readout, cutoffs, balanced), design=design,
                      scaled_route=route, **kw)


def cls_of(fn):
    try:
        fn()
    except co.ComparatorRefused as e:
        return e.cls
    return "accepted"


# --------------------------------------------------------------------------- reduce to default, bit for bit


def test_without_the_hybrid_the_overlay_is_not_entered():
    """Comparator omitted / explicit `.scratch` (byte-identical exports): the measured price IS `readout_overlay.project`'s
    and the coherent price IS the frozen result. Production change that would fail this: entering the overlay (or any
    re-pricing) for a document without the hybrid selection."""
    d = S.explicit_scratch()
    P = S.template_policy()
    coh = S.coherent_of("template")
    assert not co.applies(d)
    assert co.price_run(P, coh, d) == readout_overlay.project(P, coh)
    coherent_doc = S.doc("A")
    for k in ("hybrid", hc.COMPARATOR_KEY, hc.APPROX_CT_KEY, "submitted_readout"):
        coherent_doc.pop(k, None)
    assert co.price_run(P, coh, coherent_doc) is coh
    assert co.applies(S.doc("B"))


def test_a_comparator_key_without_the_hybrid_is_refused():
    """A stamped approximate CT or a foreign comparator value is never read as the default. Production change that would
    fail this: `applies` returning False on presence of a key it does not understand."""
    d = S.explicit_scratch()
    d[hc.APPROX_CT_KEY] = {"schema": hc.APPROX_CT_SCHEMA, "t1": 85, "t2": 85, "t5": 85}
    assert cls_of(lambda: co.applies(d)) == "R:hybrid-comparator"
    d = S.explicit_scratch()
    d[hc.COMPARATOR_KEY] = "scratch"
    assert cls_of(lambda: co.applies(d)) == "R:hybrid-comparator"
    assert cls_of(lambda: co.price_run(S.template_policy(), S.coherent_of("template"), S.explicit_scratch(),
                                       selection={"comparator": "HRS-PP-hybrid"})) == "R:hybrid-comparator"
    d = S.explicit_scratch()
    d[hc.SCALED_ROUTE_KEY] = "B-Y"
    assert cls_of(lambda: co.applies(d)) == "R:hybrid-comparator"


def test_no_design_and_exact_ct_is_the_identity_rate():
    """Nothing carved: the rate is the engine's own `ts_per_rotation(delta, R')`. Production change that would fail this:
    dividing a ledger when nothing is designed (a float drift on every default hybrid panel)."""
    fa = S.eng().fullalg
    for ro in ("measured", "coherent"):
        p = price(ro)
        assert p["identity"] and p["tPerRotation"] == fa.sc.ts_per_rotation(1e-2, p["rotations"])
        assert p["eps"] == fa.sc.rotation_eps(1e-2, p["rotations"])
        assert p["T"] == p["TBase"] + p["rotations"] * p["tPerRotation"]


@pytest.mark.parametrize("design", [{"data": RS_EXACT}, {"work": RS_EXACT}, {"comparator": RS_EXACT},
                                    {"data": RS_EXACT, "work": RS_EXACT, "comparator": RS_EXACT}, {"data": None}])
@pytest.mark.parametrize("cutoffs", [hc.EXACT, CT85])
def test_ross_selinger_exact_collapses_to_the_undesigned_price(design, cutoffs):
    """A0 (rows 3, 6, 11, 12): rs/exact means untouched; the price equals the undesigned one bit for bit. Production change
    that would fail this: substituting the exact ladder for an rs/exact family."""
    a, b = price(cutoffs=cutoffs, design=design), price(cutoffs=cutoffs)
    assert a["verdict"] == "A0" and (a["T"], a["TBase"], a["rotations"], a["qubits"]) == \
           (b["T"], b["TBase"], b["rotations"], b["qubits"])


def test_the_measured_census_is_the_readout_patch_of_the_hybrid_core():
    """measured: TBase' = R core.base, R' = R core.rot + (R - 1) (the readout's feed-forward phases); coherent: the exponent
    IQFT kept, TBase' = iqft.base + R core.base. Production change that would fail this: keeping the IQFT on the measured
    route, or dropping the feed-forward rotations."""
    fa = S.eng().fullalg
    coh = S.coherent_of("sp2")
    iq = fa.cc.split(fa.pr.PolicyQFT(lp(), R, fa.HEADLINE))
    m, c = price("measured"), price("coherent")
    assert m["core"] == c["core"]
    assert (m["TBase"], m["rotations"]) == (R * m["core"]["TBase"], R * m["core"]["rotations"] + R - 1)
    assert (c["TBase"], c["rotations"]) == (iq.base + R * c["core"]["TBase"], iq.rot + R * c["core"]["rotations"])
    ro = readout_overlay.project(S.sp2("exact"), coh)
    assert m["readoutTBase"] == ro["TBase"] == coh["T_base"] - iq.base
    assert m["feedForwardRotations"] == ro["rotations"] - (coh["rotations"] - iq.rot) == R - 1


def test_the_per_site_prices_reproduce_the_frozen_reference_census():
    """Like-for-like: the overlay's per-site function reproduces every part of the frozen coherent census before it prices
    anything; a part it cannot reproduce is refused. Production change that would fail this: a per-site pricer that differs
    from the engine's (e.g. another negation convention or a different balanced expansion)."""
    coh = S.coherent_of("sp2")
    assert co.check_reference_parts(lp(), coh) == len([p for p in coh["parts"] if p["site"] != "own"]) == 8
    bad = dict(coh, parts=[dict(p) for p in coh["parts"]])
    bad["parts"][0]["rotations"] += 1
    assert cls_of(lambda: co.check_reference_parts(lp(), bad)) == "R:reference"
    assert cls_of(lambda: co.project(S.sp2("exact"), dict(coh, width_rule="scan"), bound())) == "R:reference"


def test_the_written_census_priced_site_by_site():
    """An independent hand derivation from the §2.1 balanced census (written out, no overlay call except the engine's
    per-site split): the core's (T_base, rotations). Production change that would fail this: the a = -M member priced 0
    (m1b), the phase gradient all rotations (m4), P3 balanced (m8)."""
    fa = S.eng().fullalg
    L = lp()
    spec = fa.HEADLINE

    def split(site):
        c = fa.cc.split(fa.pr.site_bloq(L, site, spec))
        return c.base, c.rot
    pools = hc.pool_need(L, 2048, 2347)
    caps = (pools[0] - 1, pools[1] - 1)
    sites = {}
    for tmpl, a, b, k in (("balanced_cphase_product", 2049, 2348, 1), ("balanced_cphase_product", 2050, 2348, 1),
                          ("balanced_phase_product", 2348, 2050, 5)):
        for (name, x, z), m in fa.pr._expand_balanced(L, (tmpl, a, b, *caps), hc.reference_doc_id()):
            sites[(name, x, z)] = sites.get((name, x, z), 0) + k * m
    for s, k in ((("phase_product", 2, 2050), 1), (("qft", 2347, 0), 6), (("qft", 2049, 0), 8), (("qft", 2050, 0), 4)):
        sites[s] = sites.get(s, 0) + k
    base = sum(k * split(s)[0] for s, k in sites.items()) + 2 * 4 + 2 * 1          # 2 Toffoli, 2 gradient T gates
    rot = sum(k * split(s)[1] for s, k in sites.items()) + 2 * (2050 - 3)
    assert (price()["core"]["TBase"], price()["core"]["rotations"]) == (base, rot)


# --------------------------------------------------------------------------- the ledger (operator-norm unit)


def test_the_ct_term_is_r_times_the_census_allowance_from_the_pool():
    """b_CT = R (ctBound(w, t1) + 2 ctBound(d+1, t2) + ctBound(w, t5)), carved from the pool; the reserved half stays
    delta/2; the ledger closes inside the pool; b_CT is above its formula-free floor and ~2^-75 per round. Production change
    that would fail this: a per-call charge (m7), a factor 2 (e4), carving from the reserved half (e6), 22/7 for 44/7 (e13)."""
    p = price(cutoffs=CT85)
    led = p["budget"]["ledger"]
    want = R * (2 * co.ct_bound(2347, 85) + 2 * co.ct_bound(2049, 85))
    assert Fraction(led["hybridCT"]) == want
    assert Fraction(p["budget"]["reserved"]) == Fraction(1, 200) == Fraction(p["budget"]["pool"])
    floor = R * Fraction(44, 7) * 2 * (co.phase_residual(1173, 1174, 85, 85) + co.phase_residual(1024, 1025, 85, 85))
    assert Fraction(led["hybridCTFloor"]) == floor <= want
    assert R * Fraction(1, 2 ** 77) < want <= R * Fraction(1, 2 ** 75)
    assert Fraction(led["total"]) <= Fraction(p["budget"]["pool"])
    assert Fraction(led["synthesis"]) == p["rotations"] * Fraction(p["eps"])
    assert p["eps"] == qft_overlay._lower_float((Fraction(1, 200) - want) / p["rotations"])
    assert co.ct_bound(64, 1) == 2 and co.ct_bound(2049, None) == 0


def test_cutoffs_at_half_width_are_the_exact_transform():
    """15c: t >= ceil(w/2) => the truncated CT IS the exact one: b_CT = 0, identity rate, the same price bit for bit.
    Production change that would fail this: pricing approx_qft by another recursion than the twiddles of PolicyQFT."""
    a, b = price(cutoffs=hc.Cutoffs(1174, 1025, 1174)), price()
    assert a["identity"] and Fraction(a["budget"]["ledger"]["hybridCT"]) == 0
    assert (a["T"], a["TBase"], a["rotations"], a["qubits"]) == (b["T"], b["TBase"], b["rotations"], b["qubits"])


def test_cross_family_stacking_is_priced_in_one_ledger():
    """Cross-family stacking: t1 = t5 = 85, t2 exact, data cat/approx: one census, one pool; prep = min(pool/10, (pool - claimed)/2)
    with claimed = the data allowance + b_CT. Production change that would fail this: refusing stacking across families
    (e9), or charging the family allowance per call (e2)."""
    p = price(cutoffs=hc.Cutoffs(85, None, 85), design={"data": CAT_APPROX})
    pool = Fraction(1, 200)
    b_ct = Fraction(p["budget"]["ledger"]["hybridCT"])
    assert b_ct == R * 2 * co.ct_bound(2347, 85)
    claimed = Fraction(25, 10 ** 5) + b_ct
    assert Fraction(p["budget"]["prepBudget"]) == min(pool / 10, (pool - claimed) / 2)
    assert Fraction(p["budget"]["allowances"]) == Fraction(25, 10 ** 5)
    assert p["families"]["data"]["members"][0]["kMax"] == 38 and p["catalyst"]["b"] == 39


@pytest.mark.parametrize("design", [{"data": approx("5e-3")}, {"data": approx("3e-3"), "work": approx("2e-3")}])
def test_allowances_that_exhaust_the_pool_are_refused(design):
    """A design that leaves no synthesis budget. Production change that would fail this: pricing a design whose allowances leave no synthesis budget."""
    assert cls_of(lambda: price(design=design)) == "R:budget"


# --------------------------------------------------------------------------- refusals by name (two or more per class)

REFUSALS = [
    ("R:cmp-scratch-family", "measured", hc.EXACT, {"scratch": RS_EXACT}, None),
    ("R:cmp-scratch-family", "measured", CT85, {"scratch": CAT_APPROX, "data": RS_EXACT}, None),
    ("R:cmp-scratch-family", "coherent", hc.EXACT, {"scratch": None}, None),
    ("R:exponent-measured", "measured", hc.EXACT, {"exponent": RS_EXACT}, None),
    ("R:exponent-measured", "measured", hc.EXACT, {"exponent": CAT_APPROX, "data": RS_EXACT}, None),
    ("R:semiclassical", "coherent", hc.EXACT, {"exponent": RS_EXACT, "data": RS_EXACT}, None),
    ("R:semiclassical", "coherent", hc.EXACT, {"exponent": CAT_APPROX, "comparator": CAT_EXACT}, None),
    ("R:semiclassical", "coherent", hc.EXACT, {"data": CAT_APPROX}, None),
    ("R:cmp-approx-inside", "measured", hc.EXACT, {"comparator": RS_APPROX}, None),
    ("R:cmp-approx-inside", "measured", CT85, {"comparator": CAT_APPROX}, "A"),
    ("R:cmp-approx-stacked", "measured", CT85, {"data": CAT_APPROX}, None),
    ("R:cmp-approx-stacked", "measured", CT85, {"work": RS_APPROX}, None),
    ("R:cmp-approx-stacked", "measured", CT85, {"data": CAT_EXACT}, None),
    ("R:cmp-approx-stacked", "measured", hc.Cutoffs(85, 1024, 85), {"data": CAT_APPROX}, None),
    ("R:cmp-approx-stacked", "measured", hc.Cutoffs(85, 1025, 85), {"data": CAT_APPROX}, None),
    ("R:cmp-approx-stacked", "measured", hc.Cutoffs(None, ("leading_bit", 85), None), {"data": RS_APPROX}, None),
    ("R:cmp-scaled-route", "measured", hc.EXACT, {"comparator": CAT_EXACT}, "B-P"),
    ("R:cmp-scaled-route", "measured", hc.EXACT, {"comparator": CAT_EXACT}, "C"),
    ("R:cmp-route-without-catalytic", "measured", hc.EXACT, {"data": CAT_APPROX}, "B-ext"),
    ("R:cmp-route-without-catalytic", "measured", hc.EXACT, None, "B-Y"),
    ("R:cmp-route-without-catalytic", "measured", hc.EXACT, {"comparator": RS_EXACT}, "B-pp"),
    ("R:qft-design", "measured", hc.EXACT, {"step2": {}}, None),
    ("R:qft-design", "measured", hc.EXACT, {"modmul": "reference"}, None),
    ("R:qft-design", "measured", hc.EXACT, {"comparator": {"backend": "fallback", "target": "exact"}}, None),
    ("R:qft-design", "measured", hc.EXACT, {"data": approx("1.5e-6")}, None),
]


@pytest.mark.parametrize("cls,readout,cutoffs,design,route", REFUSALS, ids=[f"{r[0]}-{i}" for i, r in enumerate(REFUSALS)])
def test_refused_by_name(cls, readout, cutoffs, design, route):
    """Each request outside the offered menu is refused by its class, before anything is priced. Production change that
    would fail this: the matching rule removed or reordered (scratch and exponent must be refused before any collapse)."""
    assert cls_of(lambda: price(readout, cutoffs, design, route)) == cls


def test_scratch_is_refused_for_every_value_before_the_collapse():
    """m9: `scratch` refused for every value, rs/exact and None included. Production change that would fail this:
    collapsing rs/exact before the scratch rule."""
    for v in (RS_EXACT, RS_APPROX, CAT_EXACT, CAT_APPROX, None):
        assert cls_of(lambda: co.check_design({"scratch": v}, "measured", bound())) == "R:cmp-scratch-family"


@pytest.mark.parametrize("request_", [{"steps": ["step2"]}, {"steps": ["step2", "step4"], "maxGradientBits": 16}])
def test_selective_kick_is_refused_not_priced_yet(request_):
    """selectiveKick is refused as 'not priced yet' until CMA lands. Production change that would fail this: pricing
    a kick, or ignoring the request."""
    with pytest.raises(co.ComparatorRefused, match="R:cmp-selective-kick: selectiveKick is not priced yet"):
        price(selective_kick=request_)


def test_route_a_is_the_default():
    """`submitted_scaled_catalytic_route` absent = A: a catalytic comparator without a route prices as route A.
    Production change that would fail this: refusing the default, or another route as the default."""
    a, b = price(design={"comparator": CAT_EXACT}), price(design={"comparator": CAT_EXACT}, route="A")
    assert (a["T"], a["qubits"]) == (b["T"], b["qubits"]) and a["families"]["comparator"]["members"][-1]["route"] == "A"


@pytest.mark.parametrize("n,t", [(2, 1), (5, 1), (9, 2), (9, 3), (16, 4), (17, 9), (33, 5), (40, 40)])
def test_leading_bit_cost_is_the_emitted_template_instantiated(n, t):
    """`leading_qft(n, t)` instantiated from the EMITTED template (a recorded export), every CPhase classified by the board's
    controlled-phase rule (And; +1 T at denominator 4; +1 rotation beyond), equals the closed form. Production change that
    would fail this: pricing the leading-bit plan as policy phase products, or a wrong kept-pair set."""
    fa = S.eng().fullalg
    ir = fa.pr.ir_v1
    hdoc = ir.parse_doc(S.doc("E")["hybrid"]["ir"])

    class Mark(ir.Instantiator):
        def _cphase(self, c, tq, th):
            return [{"op": "CP", "angle": th}]
    env = ir._Env({"w": n, "t": t}, {}, {"r": ir.ExtReg(tuple(range(n)), ())}, None)
    leaves = Mark(hdoc, ir.Oracle()).node(env, hdoc.template("leading_qft").body, 10 ** 4)
    base = rot = 0

    def go(gs):
        nonlocal base, rot
        for g in gs:
            if g["op"] == "adj":
                go(g["body"])
            elif g["op"] == "CP":
                a = Fraction(g["angle"]) % 2
                d = a.denominator.bit_length() - 1
                if a and d:
                    base, rot = base + 4 + (d == 2), rot + (d >= 3)
    go(leaves)
    assert (base, rot) == co.leading_cost(n, t)


@pytest.mark.parametrize("w", [9, 40, 2049, 2347])
def test_a_full_leading_bit_plan_is_the_exact_ladder(w):
    """`leadingPlan_full`: at t >= ceil(w/2) the leading-bit plan is the direct (textbook) QFT, so its census is the board's
    unbanded ladder `band_census(w, w - 1)` (whose base the engine's ReferenceQFT reproduces). Production change that would
    fail this: a dropped or duplicated pair in the leading-bit census."""
    assert co.leading_cost(w, w - w // 2) == qft_overlay.band_census(w, w - 1)


def test_a_leading_bit_cut_is_priced_with_its_ctbound():
    """t2 leading_bit 85 (data): census `leading_qft(2049, 85)` x 2 per round, ledger b_CT = R 2 ctBound(2049, 85)
    (`aqftSlot_qftErrorOn`), qubits unchanged (4,789), cheaper than exact. Production change that would fail this: the
    leading-bit cut left exact, or charged another bound."""
    cut = hc.Cutoffs(None, ("leading_bit", 85), None)
    p, ex = price(cutoffs=cut), price()
    assert [r["template"] for r in p["census"] if r["slot"] == "qft2"] == ["leading_qft"]
    assert Fraction(p["budget"]["ledger"]["hybridCT"]) == R * 2 * co.ct_bound(2049, 85)
    assert p["qubits"] == 4789 and p["T"] < ex["T"] and not p["identity"]
    tr = price(cutoffs=hc.Cutoffs(None, 85, None))
    assert Fraction(tr["budget"]["ledger"]["hybridCT"]) == Fraction(p["budget"]["ledger"]["hybridCT"])


MEMBERS85 = hc.Cutoffs(wide=85, carry=85, accum=85, low=85)


def test_comparator_member_cuts_are_priced_with_cmp_allowance():
    """Member cuts at 85 give approx_qft rows at wide x4, carry x2, accum x4, low x2 (the a = -M member exact), and the
    ledger's comparator term b_cmp = R cmpAllowance = R (4 ctBound(2050, 85) + 2 ctBound(2049, 85) + 4 ctBound(2049, 85)
    + 2 * 0 + 2 ctBound(2347, 85)), carved from the pool beside b_CT; qubits unchanged; cheaper than exact. Production
    change that would fail this: member cuts priced exact, b_cmp dropped or per call, the a = -M member charged or cut."""
    p, ex = price(cutoffs=MEMBERS85), price()
    want = R * (4 * co.ct_bound(2050, 85) + 2 * co.ct_bound(2049, 85) + 4 * co.ct_bound(2049, 85) + 2 * co.ct_bound(2347, 85))
    assert Fraction(p["budget"]["ledger"]["comparator"]) == want and Fraction(p["budget"]["ledger"]["hybridCT"]) == 0
    assert R * Fraction(1, 2 ** 75) < want <= R * Fraction(1, 2 ** 73)
    assert not p["identity"] and p["T"] < ex["T"] and p["qubits"] == ex["qubits"] == 4789
    assert {r["slot"]: (r["template"], r.get("t")) for r in p["census"] if r["slot"].startswith("cmp")} == {
        "cmpWide": ("approx_qft", 85), "cmpCarry": ("approx_qft", 85), "cmpAccum": ("approx_qft", 85),
        "cmpLow": ("approx_qft", 85), "cmpLowM": ("scaled_qft", None)}
    assert Fraction(p["budget"]["ledger"]["total"]) <= Fraction(p["budget"]["pool"])
    assert Fraction(p["budget"]["ledger"]["hybridCTFloor"]) <= want


@pytest.mark.parametrize("w,t,exp", [(2347, 85, 73), (2153, 38, 25)])
def test_the_stacked_allowance_meets_the_lean_budgets(w, t, exp):
    """`cmpStacked_allowance_2347` / `_2153`: work/data at t plus every member at t is <= 2^-73 / 2^-25 per round
    (MeasuredBudgets with the comparator). Production change that would fail this: a looser member bound."""
    b = hc.port_binding(lp(), readout="measured", w=w, cutoffs=hc.Cutoffs(t, t, t, wide=t, carry=t, accum=t, low=t))
    per_round = co.ct_allowance(b.rows) + co.cmp_allowance(b.rows)
    assert 0 < co.cmp_allowance(b.rows) and per_round <= Fraction(1, 2 ** exp)


@pytest.mark.parametrize("cutoffs,design,cls", [(MEMBERS85, {"comparator": CAT_EXACT}, "R:cmp-approx-stacked"),
                                                (hc.Cutoffs(low=40), {"comparator": CAT_EXACT}, "R:cmp-approx-stacked"),
                                                (MEMBERS85, {"data": CAT_EXACT}, "accepted"),
                                                (MEMBERS85, {"work": RS_APPROX}, "accepted")])
def test_member_cuts_and_designs(cutoffs, design, cls):
    """Stacking with member cuts: a cut comparator family takes no catalytic comparator choice (same family); data/work designs beside
    member cuts are across families and priced in one ledger. Production change that would fail this: R-S on data/work
    only, or member cuts blocking another family."""
    got = cls_of(lambda: price(cutoffs=cutoffs, design=design))
    assert got == cls


@pytest.mark.parametrize("design", [{"data": CAT_APPROX}, {"comparator": CAT_EXACT}])
def test_designs_are_qualified_at_1e_2_only(design):
    """The hybrid is priced at all four deltas, a design at 1e-2 only. Production change that would
    fail this: a design panel at another delta."""
    route = "A" if "comparator" in design else None
    assert cls_of(lambda: price(design=design, route=route, delta=1e-4)) == "R:design-delta"
    assert price(delta=1e-4)["identity"]


# --------------------------------------------------------------------------- the a = -M member: routes A and B


def test_route_costs_are_n4s_figures():
    """catalytic-scaled §2.3, §6.3: per call at n = 2347, Ands and workspace. Production change that would fail this: the
    scaled member priced as a plain merged QFT (-2,750,685 Ands), the multiplier at an M-dependent count, or B-Y unsigned
    (16,505,448 / 7,040)."""
    want = {"A": (8256747, 4692), "B-Y": (16551240, 7042), "B-ext": (16478094, 5866), "B-pp": (2157458627, 4694)}
    for route, (ands, ws) in want.items():
        c = co.scaled_route_cost(2347, route)
        assert (c["ands"], c["workspace"], c["b"]) == (ands, ws, 2347), route
    a = co.scaled_route_cost(2347, "A")
    assert a["multiplierAnds"] == 2346 * 2345 // 2 == 2750685 and a["mergedAnds"] == 2347 * 2346
    assert cls_of(lambda: co.scaled_route_cost(2347, "B-P")) == "R:cmp-scaled-route"


def test_route_b_y_is_the_in_epoch_class_formula_node_by_node():
    """§6.4: t_Y(m) = 2[(r+1)(m-1) - r(r+1)/2] + (l+1)(2m-1) - l(l+1), i.e. ctrl_add_const_ands x2 and ctrl_add_ands per
    row, summed over the 2,346 split nodes; the top node alone 8,266,130. Production change that would fail this: rows
    over the right half, or a per-node catalyst narrower than m."""
    n = 2347
    nodes = co.node_sizes(n)
    assert sum(nodes.values()) == n - 1

    def t_y(m):
        l, r = m // 2, m - m // 2
        return 2 * ((r + 1) * (m - 1) - r * (r + 1) // 2) + (l + 1) * (2 * m - 1) - l * (l + 1)
    assert t_y(n) == 8266130
    assert sum(k * t_y(m) for m, k in nodes.items()) == co.scaled_route_cost(n, "B-Y")["ands"]


@pytest.mark.parametrize("n", [5, 8, 13, 40])
def test_route_b_pp_and_a_against_brute_force_with_the_engine_adders(n):
    """B-pp: one And plus `ctrl_add_const_ands(m - i - k, a mod 2^(m-i-k))` per partial product, enumerated with the
    engine's adder count for real odd constants; A: the multiplier's constants c_L = ((a' - 1)/2) mod 2^L, a' = 2^n - M,
    never above the N-free bound and equal to it for M = 1 (lower for M = 7 mod 8). Production change that would fail
    this: the B-pp closed form off by a term, or the multiplier priced below its N-free bound."""
    cat, _ = co._cat()
    for M in (1, 3, 7, 11, 2 ** n - 1):
        a = (-M) % (1 << n)
        brute = 0
        for m, k in co.node_sizes(n).items():
            l, r = m // 2, m - m // 2
            brute += k * sum(1 + cat.ctrl_add_const_ands(m - i - j, a % (1 << (m - i - j)))
                             for i in range(l) for j in range(r))
        assert brute == co.scaled_route_cost(n, "B-pp")["ands"], M
        mul = sum(cat.ctrl_add_const_ands(L, ((a - 1) // 2) % (1 << L)) for L in range(1, n))
        bound_ = co.scaled_route_cost(n, "A")["multiplierAnds"]
        assert mul <= bound_ and (mul == bound_) == (M % 8 != 7)


@pytest.mark.parametrize("route,qubits", [("A", 11438), ("B-Y", 13788), ("B-ext", 12612), ("B-pp", 11440)])
@pytest.mark.parametrize("cutoffs", [hc.EXACT, CT85])
def test_catalytic_comparator_rows_7_and_13(route, qubits, cutoffs):
    """Rows 7/13 with the shared-gradient correction: b = 2347 (cmpLow, cmpScaled; not wide's 2050), every a = 1 member the exact
    merged ladder (2(w-1) = 4,692 at cmpLow), the a = -M member by its route; 0 rotations left in the comparator; the
    family's error 0; prep carved once. Production change that would fail this: b taken from `wide` (2050), workspace
    4,098, or cmpScaled left native."""
    p = price(cutoffs=cutoffs, design={"comparator": CAT_EXACT}, route=route)
    assert p["verdict"] == "A" and p["qubits"] == qubits and p["catalyst"]["b"] == 2347
    assert p["timeline"]["designedTerms"]["cmpLow"] == 4692
    assert p["timeline"]["designedTerms"]["cmpLowM"] == co.scaled_route_cost(2347, route)["workspace"]
    assert {m["slot"] for m in p["families"]["comparator"]["members"]} == \
           {"cmpWide", "cmpCarry", "cmpAccum", "cmpLow", "cmpLowM"}
    assert p["families"]["comparator"]["errorBound"] == 0.0 and p["nativeMembers"] == []
    exact = price(cutoffs=cutoffs)
    removed = sum(r["perRound"] * r["rotations"] for r in exact["census"] if r["slot"].startswith("cmp")) * R
    assert exact["rotations"] - p["rotations"] == removed


# --------------------------------------------------------------------------- the emission design's table rows (exact widths)

ROWS = [  # (row, readout, cutoffs, design, route, verdict, qubits, same_as_row)
    (1, "coherent", hc.EXACT, None, None, "A0", 8883, None),
    (2, "measured", hc.EXACT, None, None, "A0", 4789, None),
    (3, "measured", hc.EXACT, {"data": RS_EXACT}, None, "A0", 4789, 2),
    (4, "measured", hc.EXACT, {"data": CAT_APPROX}, None, "A", 4828, None),
    (5, "measured", hc.EXACT, {"work": RS_APPROX}, None, "A", 4789, None),
    (6, "measured", hc.EXACT, {"comparator": RS_EXACT}, None, "A0", 4789, 2),
    (7, "measured", hc.EXACT, {"comparator": CAT_EXACT}, "A", "A", 11438, None),
    (8, "measured", hc.EXACT, {"data": RS_APPROX, "comparator": RS_EXACT}, None, "A", 4789, None),
    (9, "coherent", CT85, None, None, "A0", 8883, None),
    (10, "measured", CT85, None, None, "A0", 4789, None),
    (11, "measured", CT85, {"data": RS_EXACT}, None, "A0", 4789, 10),
    (12, "measured", CT85, {"comparator": RS_EXACT}, None, "A0", 4789, 10),
    (13, "measured", CT85, {"comparator": CAT_EXACT}, "A", "A", 11438, None),
]


@pytest.mark.parametrize("row,readout,cutoffs,design,route,verdict,qubits,same", ROWS, ids=[f"row{r[0]}" for r in ROWS])
def test_the_predicted_menu_rows(row, readout, cutoffs, design, route, verdict, qubits, same):
    """The emission design's table, re-quoted at the board's exact widths (4,789 / 8,883 at xW = 4095; row 4 4,828) and with
    the shared-gradient row-7/13 correction (11,438). Duplicate forms score identically to their collapse targets. Production
    change that would fail this: any rule that changes a verdict, a qubit count or a collapse."""
    p = price(readout, cutoffs, design, route)
    assert (p["verdict"], p["qubits"]) == (verdict, qubits)
    static = {"measured": 33070, "coherent": 49453}[readout] + p["catalystQubits"] + p["workspaceQubits"]
    assert p["layout"]["total"] == static
    if same:
        twin = ROWS[same - 1]
        q = price(twin[1], twin[2], twin[3], twin[4])
        assert (p["T"], p["TBase"], p["rotations"]) == (q["T"], q["TBase"], q["rotations"])


# --------------------------------------------------------------------------- magnitude sanity (DEVELOPING §7.3)


def test_magnitudes():
    """Measured, not predicted (emission-design §5.3): the hybrid is cheaper than the reference at the same delta on both
    routes; approximate CT is not dearer than exact; balanced is not dearer than unbalanced; the catalytic comparator is
    cheaper in T than its rs/exact twin and dearer in qubits; the measured reference's 9,186 against the hybrid's 4,789.
    Production change that would fail this: the hybrid priced as the reference (m11), or a dominated option."""
    coh = S.coherent_of("sp2")
    ref_m = readout_overlay.project(S.sp2("exact"), coh)
    hm, hc_ = price("measured"), price("coherent")
    assert hm["T"] < ref_m["T"] and hc_["T"] < coh["T"]
    assert 0.15 < 1 - hc_["T"] / coh["T"] < 0.30                                   # F-N2-5: about 21%
    assert ref_m["qubits"] == 9186 and hm["qubits"] == 4789
    assert price("measured", CT85)["T"] < hm["T"] and price("coherent", CT85)["T"] < hc_["T"]
    unb = price("measured", balanced=False)
    assert hm["T"] <= unb["T"] and hm["qubits"] < unb["qubits"]
    cat = price(design={"comparator": CAT_EXACT}, route="A")
    assert cat["T"] < hm["T"] and cat["qubits"] > hm["qubits"]
    assert price(design={"comparator": CAT_EXACT}, route="B-pp")["T"] > cat["T"]     # cubic: dominated
    for d in ({"data": CAT_APPROX}, {"work": RS_APPROX}):
        assert price(design=d)["T"] < hm["T"]


# --------------------------------------------------------------------------- the recorded exports, end to end


@pytest.mark.parametrize("key", ["A", "B", "C", "D", "E", "F", "G", "H"])
def test_the_recorded_exports_price_end_to_end(key):
    """bind -> project on the recorded hybrid exports equals project on the closed form of the same policy. Production change that would
    fail this: a projection that reads anything of the block beyond the bound census."""
    P, coh = S.template_policy(), S.coherent_of("template")
    d = S.doc(key)
    p = co.price_run(P, coh, d, verifier_pin=readout_overlay.VERIFIER_PIN, lean_source=b"source")
    b = hc.bind_compiled_hybrid(P, S.doc(key), verifier_pin=readout_overlay.VERIFIER_PIN, lean_source=b"source")
    q = co.project(P, coh, hc.port_binding(S.lp_of(P), readout=b.readout, cutoffs=b.cutoffs), design=b.design,
                   scaled_route=None if b.scaled_route == "A" else b.scaled_route)
    assert (p["T"], p["TBase"], p["rotations"], p["qubits"]) == (q["T"], q["TBase"], q["rotations"], q["qubits"])
    assert p["mode"] == co.MODES[b.readout] and p["ruleSha256"] == co.rule_fingerprint()
    assert p["componentRules"]["readout"] == readout_overlay.rule_fingerprint()
    assert p["evidence"]["censusSha256"] == hc.census_sha256(b.rows)


def test_the_pinned_modules_are_untouched():
    """The pinned readout rule is reused, never edited. Production change that would fail this: folding the hybrid into
    `readout_overlay.py` (rotating the published ruleSha256)."""
    from test_operational_pin import READOUT_RULE_SHA256
    assert readout_overlay.rule_fingerprint() == READOUT_RULE_SHA256
    assert co.rule_fingerprint() not in (READOUT_RULE_SHA256, qft_overlay.rule_fingerprint())
