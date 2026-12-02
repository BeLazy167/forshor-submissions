"""Agreement with the FROZEN independent reference model (outside this repository, named by `HRS_REFMODEL_DIR`) and its mutants re-expressed
against this implementation.

`impl - ref == 0`: symbolically for the census closed form (sympy), and exactly (integers, Fractions) for every quantity
the model computes: census per provider and cutoff, per-round core cost, timeline terms and peaks, pools, statics, ctTail /
ctBound, the ledger terms, the T3 classes, design admission and design qubits; T to 1e-12 (the model rounds eps to the
nearest float, the overlay down, or uses the engine's own identity expression). Known, documented divergences:

* static at P0: the model's 4,401 omits LeafCapacity's data floor 3; Lean (and this port) give 4,402 (recorded in the model's addendum);
* `nativeMembers`: the model keeps the a = -M member native under a catalytic comparator; the named routes retired that,
  so this overlay prices it by a named route and lists no native member. The qubits agree under route A.

The model is imported read-only, its files hash-checked against its frozen record before use; the suite skips if it is absent.
"""
from collections import Counter
from fractions import Fraction
import math

import pytest

import _hybrid_support as S
from export_v2 import comparator_overlay as co, hybrid_census as hc, qft_overlay, readout_overlay

pytestmark = pytest.mark.slow
D, W, W53, R = 2048, 2347, 2153, 4095
DELTA = Fraction(1, 100)
SLOT = {"site4": "site4Low", "cmpScaled": "cmpLowM"}


@pytest.fixture(scope="module")
def m():
    return S.refmodel()


def rcut(m, c: hc.Cutoffs):
    """The model's cutoffs (truncated CT on t1/t2/t5 only: it has no leading-bit cut and no comparator member cuts)."""
    def t(k):
        v = c.cut(k)
        assert v is None or v[0] == "truncated"
        return None if v is None else v[1]
    assert not c.cuts_comparator
    return m.Cutoffs(t("t1"), t("t2"), t("t5"))


def plain(lp, b: hc.Bound) -> Counter:
    out = Counter()
    for r in b.rows:
        if r["template"] in hc.BALANCED:
            for s, k in hc.expand_balanced(lp, (r["template"], r["xw"], r["zw"], *r["caps"])):
                out[s] += r["perRound"] * k
        elif r["template"] == "approx_qft":
            out[("approx_qft", r["xw"], r["t"])] += r["perRound"]
        elif r["template"] in hc.QFT_TEMPLATES:
            out[("qft", r["xw"], 0)] += r["perRound"]
        else:
            out[(r["template"], r["xw"], r["zw"])] += r["perRound"]
    return out


CASES = [("balanced", hc.EXACT), ("balanced", hc.Cutoffs(85, 85, 85)), ("policy", hc.EXACT),
         ("policy", hc.Cutoffs(85, None, 85)), ("balanced", hc.Cutoffs(None, 38, 1174))]


# --------------------------------------------------------------------------- census


def test_the_census_closed_form_is_the_models_symbolically(m):
    """sympy: every row's widths impl - ref == 0 in (d, w), counts equal, odd modulus. Production change that would fail
    this: any width or count of the port."""
    import sympy as sp
    (d, w, _v), ref = m.symbolic_core_rows(even=False)
    mine = hc.grouped(hc.expected_sites(d, w, 0, balanced=False))
    assert len(mine) == len(ref) == 13
    by = {(r["slot"], r["template"]): r for r in mine}
    for r in ref:
        x = by[(SLOT.get(r.slot, r.slot), r.template)]
        assert sp.simplify(x["xw"] - r.xw) == 0 and sp.simplify(x["zw"] - r.zw) == 0, r.slot
        assert x["perRound"] == r.count, r.slot
        fam = hc.SLOT_QFT_FAMILY.get(x["slot"])
        assert (r.family == "pp") == (fam is None) and (fam is None or r.family in (fam, "comparator")), r.slot


@pytest.mark.parametrize("provider,cut", CASES)
@pytest.mark.parametrize("policy", ["sp2", "template"])
def test_census_core_cost_timeline_and_pools_agree(m, policy, provider, cut):
    """At 2048 under each provider and cutoff: plain sites (balanced calls expanded), the per-round (T_base, rotations),
    the 14 timeline terms and the pools are the model's exactly. Production change that would fail this: any per-site
    price, balanced expansion or peak rule that differs."""
    lp = m.standard_policy(2, "exact") if policy == "sp2" else S.lp_of(S.template_policy())
    conv = m.Convention(D, W, R, 0)
    pools = m.core_pool_need(lp, D, W, 0)
    assert hc.pool_need(lp, D, W) == pools
    b = hc.port_binding(lp, readout="measured", cutoffs=cut, balanced=provider == "balanced")
    assert plain(lp, b) == m.plain_sites(lp, m.priced_rows(lp, conv, provider, rcut(m, cut), pools))
    c = co.core_cost(lp, b, S.eng().fullalg.HEADLINE.negate)
    assert (c["TBase"], c["rotations"]) == m.core_cost(lp, conv, provider, rcut(m, cut), pools)
    assert b.terms == m.core_terms(lp, D, W, 0, provider, rcut(m, cut))


@pytest.mark.parametrize("rule", ["scan", "exact"])
@pytest.mark.parametrize("w", [W, W53])
def test_peaks_and_statics_agree(m, rule, w):
    """Measured and coherent peaks (both providers, xW 4095 and 4096) and the static totals at standardPolicy2. Production
    change that would fail this: the helper bit (m5), the recycled control on the coherent route (e10), dataTop (e11)."""
    lp = m.standard_policy(2, rule)
    X, Z = hc.pool_need(lp, D, w)
    for provider in ("balanced", "policy"):
        b = hc.port_binding(lp, readout="measured", balanced=provider == "balanced", w=w)
        assert b.qubits == m.measured_peak(lp, D, w, 0, provider)
        for xW in (4095, 4096):
            c = hc.port_binding(lp, readout="coherent", balanced=provider == "balanced", w=w, xW=xW)
            assert c.qubits == m.coherent_peak(lp, xW, D, w, 0, provider)
    assert hc.static_layout(lp, D, w, X, Z)["total"] == m.static_measured(D, w, X, Z)
    for xW in (4095, 4096):
        assert hc.static_layout(lp, D, w, X, Z, xW=xW)["total"] == m.static_coherent(lp, xW, D, w, X, Z)


def test_the_documented_p0_static_divergence(m):
    """At P0's pools (1, 1) the model gives 4,401, Lean's static_minimal 4,402 (the LeafCapacity data floor).
    The port follows Lean. Production change that would fail this: dropping the floor (agreeing with the model's defect)."""
    P0 = m.empty_policy()
    assert hc.pool_need(P0, D, W) == m.core_pool_need(P0, D, W, 0) == (1, 1)
    assert (hc.static_layout(P0, D, W, 1, 1)["total"], m.static_measured(D, W, 1, 1)) == (4402, 4401)
    assert hc.port_binding(P0, readout="measured", balanced=False).qubits == m.measured_peak(P0, D, W) == 4401


# --------------------------------------------------------------------------- CT error, T3, ledger


def test_ct_tail_and_bound_agree_with_the_models_reconstruction(m):
    """Lean's ctTail (written as CooleyTukey.lean writes it, phaseResidual / highPart) equals the model's independent
    reconstruction exactly: n in [0, 40] x t in [0, 22] and the benchmark widths. Production change that would fail
    this: 22/7 for 44/7 (e13), a dropped node, or the cap at 2."""
    for n in range(0, 41):
        for t in range(0, 23):
            assert co.ct_tail(n, t) == m.ct_tail(n, t) and co.ct_bound(n, t) == m.ct_bound(n, t), (n, t)
    for n in (2049, 2050, 2153, 2347):
        for t in (1, 38, 85, 1024, 1174):
            assert co.ct_bound(n, t) == m.ct_bound(n, t)
    for cut in (hc.Cutoffs(85, 85, 85), hc.Cutoffs(85, None, 85), hc.Cutoffs(40, 90, 120)):
        rows = hc.grouped(hc.expected_sites(D, W, 0, balanced=False, cutoffs=cut))
        assert co.ct_allowance(rows) == m.ct_allowance(D, W, rcut(m, cut))


def test_gradient_classes_agree(m):
    """T3 for odd N (any odd constant). Production change that would fail this: every phase priced as a rotation (m4), or
    the classification taken at the even representative (e1)."""
    for n in (3, 4, 7, 12, 2050):
        want = {k: v for k, v in m.gradient_classes(n, m.gradient_constant()).items() if v}
        assert {k: v for k, v in co.gradient_classes(n).items() if v} == want


@pytest.mark.parametrize("readout", ["measured", "coherent"])
@pytest.mark.parametrize("provider,cut", [("balanced", hc.EXACT), ("balanced", hc.Cutoffs(85, 85, 85)), ("policy", hc.EXACT)])
def test_whole_run_price_and_ledger_agree(m, readout, provider, cut):
    """TBase and rotations exactly, T to 1e-12, b_CT and the reserved half exactly, eps within one float rounding of the
    model's. Production change that would fail this: the census patch, the feed-forward rotations, the exponent IQFT, or
    the CT term's unit."""
    P = m.standard_policy(2, "exact")
    pools = m.core_pool_need(P, D, W, 0)
    ref = m.price(P, m.Convention(D, W, R, 0), readout, DELTA, provider, rcut(m, cut), pools)
    mine = co.project(S.sp2("exact"), S.coherent_of("sp2"),
                      hc.port_binding(S.lp_of(S.sp2()), readout=readout, cutoffs=cut, balanced=provider == "balanced"))
    assert (mine["TBase"], mine["rotations"]) == (ref["TBase"], ref["rotations"])
    assert (mine["core"]["TBase"], mine["core"]["rotations"]) == ref["core"]
    assert math.isclose(mine["T"], ref["T"], rel_tol=1e-12)
    L = ref["ledger"]
    assert Fraction(mine["budget"]["ledger"]["hybridCT"]) == L["b_ct"]
    assert Fraction(mine["budget"]["reserved"]) == L["reserved"] and Fraction(mine["budget"]["pool"]) == L["pool"]
    assert math.isclose(mine["eps"], float(L["eps"]), rel_tol=1e-15)


def test_family_ledger_agrees(m):
    """Cross-family stacking (t1 = t5 = 85, data cat/approx 25e-5): the family allowance as a family TOTAL, the
    prep share and b_CT equal the model's ledger at the overlay's own rotation count. Production change that would fail
    this: per-call charging (e2), CT from the reserved half (e6), the whole delta to the pool (e14)."""
    cut = hc.Cutoffs(85, None, 85)
    p = co.project(S.sp2("exact"), S.coherent_of("sp2"), hc.port_binding(S.lp_of(S.sp2()), readout="measured", cutoffs=cut),
                   design={"data": {"backend": "catalytic", "target": "approximate", "max_error": "25e-5"}})
    L = m.ledger(DELTA, m.Convention(D, W, R, 0), p["rotations"], rcut(m, cut), {"data": Fraction(25, 10 ** 5)},
                 gradient=True)
    assert Fraction(p["budget"]["prepBudget"]) == L["prep"]
    assert Fraction(p["budget"]["ledger"]["hybridCT"]) == L["b_ct"]
    assert Fraction(p["budget"]["allowances"]) == sum(L["families"].values())
    assert Fraction(p["budget"]["synthesisBudget"]) == L["rest"]
    assert p["eps"] == qft_overlay._lower_float(L["eps"])


# --------------------------------------------------------------------------- design admission and qubits


def Q(m, v):
    return None if v is None else m.QftChoice(v["backend"], v["target"], v.get("max_error"))


RS_EXACT = {"backend": "ross_selinger", "target": "exact"}
RS_APPROX = {"backend": "ross_selinger", "target": "approximate", "max_error": "1e-4"}
CAT_EXACT = {"backend": "catalytic", "target": "exact"}
CAT_APPROX = {"backend": "catalytic", "target": "approximate", "max_error": "25e-5"}
ADMISSION = [({}, "coherent", hc.EXACT), ({}, "measured", hc.EXACT), ({"data": RS_EXACT}, "measured", hc.EXACT),
             ({"data": CAT_APPROX}, "measured", hc.EXACT), ({"work": RS_APPROX}, "measured", hc.EXACT),
             ({"comparator": RS_EXACT}, "measured", hc.EXACT), ({"comparator": CAT_EXACT}, "measured", hc.EXACT),
             ({"data": RS_APPROX, "comparator": RS_EXACT}, "measured", hc.EXACT),
             ({}, "coherent", hc.Cutoffs(85, 85, 85)), ({}, "measured", hc.Cutoffs(85, 85, 85)),
             ({"comparator": CAT_EXACT}, "measured", hc.Cutoffs(85, 85, 85)),
             ({"scratch": RS_EXACT}, "measured", hc.EXACT), ({"scratch": CAT_APPROX}, "measured", hc.Cutoffs(85, 85, 85)),
             ({"exponent": RS_EXACT}, "measured", hc.EXACT), ({"exponent": RS_EXACT, "data": RS_EXACT}, "coherent", hc.EXACT),
             ({"data": CAT_APPROX}, "coherent", hc.EXACT), ({"comparator": RS_APPROX}, "measured", hc.EXACT),
             ({"comparator": CAT_APPROX}, "measured", hc.EXACT),
             ({"data": CAT_APPROX}, "measured", hc.Cutoffs(85, 85, 85)), ({"work": RS_APPROX}, "measured", hc.Cutoffs(85, 85, 85)),
             ({"data": CAT_EXACT}, "measured", hc.Cutoffs(85, 85, 85)), ({"data": RS_EXACT}, "measured", hc.Cutoffs(85, 85, 85)),
             ({"data": CAT_APPROX}, "measured", hc.Cutoffs(85, None, 85)), ({"work": RS_APPROX}, "measured", hc.Cutoffs(None, 85, None)),
             ({"data": CAT_APPROX}, "measured", hc.Cutoffs(85, 1024, 85))]


def verdicts(m, cases=ADMISSION):
    out = []
    for design, readout, cut in cases:
        try:
            ref = m.check_design({k: Q(m, v) for k, v in design.items()}, readout, rcut(m, cut), D, W)["verdict"]
        except m.Refused as e:
            ref = e.cls
        route = "A" if design.get("comparator") == CAT_EXACT else None
        b = hc.port_binding(S.lp_of(S.sp2()), readout=readout, cutoffs=cut)
        try:
            mine = co.check_design(design, readout, b, route)["verdict"]
        except co.ComparatorRefused as e:
            mine = e.cls
        out.append((mine, ref))
    return out


def test_design_admission_agrees(m):
    """The menu rows and the refusal classes, verdict for verdict (scratch and exponent before any collapse, rule R-S
    same-family only, approximate comparator refused). Production change that would fail this: scratch accepted (m9),
    stacking refused across families (e9), a reordered rule."""
    got = verdicts(m)
    assert [a for a, _ in got] == [b for _, b in got]
    assert Counter(b for _, b in got)["A"] >= 6


@pytest.mark.parametrize("w,t,cmp_log2,stacked_log2", [(W, 85, -73.856, -73.441), (W53, 38, -25.809, -25.394)])
def test_comparator_member_terms_agree(m, w, t, cmp_log2, stacked_log2):
    """The overlay's cmpAllowance, re-derived from the census rows of the cut members, equals the model's
    `cmp_allowance` exactly (the a = -M member 0), and the stacked total (work/data + members) equals the model's
    ct_allowance + cmp_allowance, at log2 -73.856 / -73.441 (w 2347, t 85) and -25.809 / -25.394 (w 2153, t 38) as
    The model's addendum records against Lean. The model's own `ledger` refuses comparator cutoffs (its phase-3 rule), so the ledger
    is compared through these terms. Production change that would fail this: a member width or count wrong in b_cmp."""
    cut = hc.Cutoffs(t, t, t, wide=t, carry=t, accum=t, low=t)
    rows = hc.port_binding(S.lp_of(S.sp2()), readout="measured", w=w, cutoffs=cut).rows
    assert co.cmp_allowance(rows) == m.cmp_allowance(D, w, 0, t, t, t, t)
    assert co.ct_allowance(rows) == m.ct_allowance(D, w, m.Cutoffs(t, t, t))
    total = co.ct_allowance(rows) + co.cmp_allowance(rows)
    assert round(math.log2(co.cmp_allowance(rows)), 3) == cmp_log2 and round(math.log2(total), 3) == stacked_log2
    for one in ("wide", "carry", "accum", "low"):
        c = hc.Cutoffs(**{one: t})
        rows = hc.port_binding(S.lp_of(S.sp2()), readout="measured", w=w, cutoffs=c).rows
        assert co.cmp_allowance(rows) == m.cmp_allowance(D, w, 0, **{{"wide": "tW", "carry": "tD", "accum": "tA",
                                                                         "low": "tL"}[one]: t})


def test_the_documented_rule_rs_divergence(m):
    """Rule R-S on a cut whose bound is 0 (t2 = 1025 >= ceil(2049/2)): the frozen model (spec reading, 'truncated iff
    ctBound > 0') prices data cat/approx; Lean (`approxCTNotStacked`, and the intake) refuses ANY cut family with a non-default
    choice, and the overlay follows Lean, the build-time authority. Production change that would fail this: admitting a
    selection Lean refuses."""
    cut = hc.Cutoffs(85, 1025, 85)
    assert m.check_design({"data": Q(m, CAT_APPROX)}, "measured", rcut(m, cut), D, W)["verdict"] == "A"
    with pytest.raises(co.ComparatorRefused) as e:
        co.check_design({"data": CAT_APPROX}, "measured", hc.port_binding(S.lp_of(S.sp2()), readout="measured", cutoffs=cut))
    assert e.value.cls == "R:cmp-approx-stacked"


@pytest.mark.parametrize("choice", [RS_EXACT, CAT_APPROX])
def test_the_documented_coherent_exponent_divergence(m, choice):
    """The exponent QFT family beside the coherent readout: the frozen model predates it and refuses
    the exponent family alone beside the coherent readout (R:semiclassical, its rule "designs beside the semiclassical
    readout only"); the overlay follows Lean's relaxed rule (`Shor.OptIn.attestableOn`, `semiclassicalOnly`) and admits it
    (A0 for rs/exact, A otherwise). The model is frozen, so the divergence is recorded here, not patched;
    with any other family beside it both still refuse (the ADMISSION row above). Production change that would fail this:
    admitting the exponent family beside the coherent readout in the model's place without the Lean rule, or refusing it."""
    with pytest.raises(m.Refused) as e:
        m.check_design({"exponent": Q(m, choice)}, "coherent", rcut(m, hc.EXACT), D, W)
    assert e.value.cls == "R:semiclassical"
    got = co.check_design({"exponent": choice}, "coherent", hc.port_binding(S.lp_of(S.sp2()), readout="coherent"))
    assert got["verdict"] == ("A0" if choice == RS_EXACT else "A")


@pytest.mark.parametrize("design,route", [({"data": CAT_APPROX}, None), ({"work": RS_APPROX}, None),
                                          ({"comparator": CAT_EXACT}, "A"), ({"data": RS_APPROX, "comparator": CAT_EXACT}, "A"),
                                          ({"data": CAT_APPROX, "work": RS_APPROX}, None)])
def test_design_qubits_and_bands_agree(m, design, route):
    """Measured qubits under a design (rows 4, 5, 7 at exact widths: 4,828 / 4,789 / 11,438) and the band depths, family by
    family. Production change that would fail this: families by width (m10), b from `wide` for the comparator."""
    P = m.standard_policy(2, "exact")
    conv = m.Convention(D, W, R, 0)
    ref = m.design_qubits(P, conv, {k: Q(m, v) for k, v in design.items()}, "balanced")
    p = co.project(S.sp2("exact"), S.coherent_of("sp2"), hc.port_binding(S.lp_of(S.sp2()), readout="measured"),
                   design=design, scaled_route=route)
    assert (p["qubits"], p["catalystQubits"]) == (ref["qubits"], ref["gradient"])
    for f, v in design.items():
        if v["backend"] == "ross_selinger" and v["target"] == "exact":
            continue
        kmax = {mm["slot"]: mm["kMax"] for mm in p["families"][f]["members"] if "kMax" in mm}
        want = {SLOT.get(s, s): k for s, k in m.family_kmax(f, Q(m, v), conv).items()}
        assert kmax == want
        assert p["families"][f]["calls"] == m.family_calls(D, W, 0, f, R) - (2 * R if f == "comparator" else 0)


# --------------------------------------------------------------------------- the model's mutants, against THIS implementation


@pytest.fixture(scope="module")
def targets(m):
    """The model's numbers, computed once (the model is never mutated)."""
    P = m.standard_policy(2, "exact")
    Ps = m.standard_policy(2, "scan")
    conv = m.Convention(D, W, R, 0)
    pools = m.core_pool_need(P, D, W, 0)
    t = {"pools": pools, "sites": {}, "core": {}, "price": {}, "terms": {}}
    for prov, cut in CASES[:3]:
        t["sites"][(prov, cut)] = m.plain_sites(P, m.priced_rows(P, conv, prov, rcut(m, cut), pools))
        t["core"][(prov, cut)] = m.core_cost(P, conv, prov, rcut(m, cut), pools)
        t["terms"][(prov, cut)] = m.core_terms(P, D, W, 0, prov, rcut(m, cut))
        for ro in ("measured", "coherent"):
            r = m.price(P, conv, ro, DELTA, prov, rcut(m, cut), pools)
            t["price"][(ro, prov, cut)] = (r["TBase"], r["rotations"], r["T"], r["ledger"]["b_ct"])
    t["scan_terms"] = m.core_terms(Ps, D, W, 0, "policy")
    t["peaks"] = (m.measured_peak(P, D, W, 0, "balanced"), m.coherent_peak(P, 4095, D, W, 0, "balanced"),
                  m.measured_peak(Ps, D, W, 0, "policy"))
    Xs, Zs = m.core_pool_need(Ps, D, W, 0)
    t["static"] = (m.static_measured(D, W, *pools), m.static_coherent(P, 4095, D, W, *pools),
                   m.static_measured(D, W, Xs, Zs))
    t["verdicts"] = [b for _, b in verdicts(m)]
    t["design_q"] = {k: m.design_qubits(P, conv, {f: Q(m, v) for f, v in d.items()}, "balanced")["qubits"]
                     for k, d in (("row4", {"data": CAT_APPROX}), ("row5", {"work": RS_APPROX}),
                                  ("row7", {"comparator": CAT_EXACT}))}
    t["ct"] = {(n, tt): m.ct_bound(n, tt) for n in (9, 33, 147, 2049, 2347) for tt in (1, 4, 38, 85)}
    t["gradient"] = {n: {k: v for k, v in m.gradient_classes(n, m.gradient_constant()).items() if v} for n in (5, 2050)}
    t["family_ledger"] = m.ledger
    return t


def _mine_price(readout, cut, prov="balanced", design=None, route=None):
    return co.project(S.sp2("exact"), S.coherent_of("sp2"),
                      hc.port_binding(hc.board_lp(S.sp2()), readout=readout, cutoffs=cut, balanced=prov == "balanced"),
                      design=design, scaled_route=route)


def _inv_census(m, t):
    lp = hc.board_lp(S.sp2())
    return all(plain(lp, hc.port_binding(lp, readout="measured", cutoffs=cut, balanced=prov == "balanced"))
               == t["sites"][(prov, cut)] for prov, cut in CASES[:3])


def _inv_core(m, t):
    lp = hc.board_lp(S.sp2())
    neg = S.eng().fullalg.HEADLINE.negate
    return all((lambda c: (c["TBase"], c["rotations"]))(co.core_cost(lp, hc.port_binding(
        lp, readout="measured", cutoffs=cut, balanced=prov == "balanced"), neg)) == t["core"][(prov, cut)]
        for prov, cut in CASES[:3])


def _inv_price(m, t):
    for (ro, prov, cut), (tb, rot, T, b_ct) in t["price"].items():
        p = _mine_price(ro, cut, prov)
        if (p["TBase"], p["rotations"]) != (tb, rot) or not math.isclose(p["T"], T, rel_tol=1e-12):
            return False
        if Fraction(p["budget"]["ledger"]["hybridCT"]) != b_ct:
            return False
    return _mine_price("measured", hc.EXACT)["qubits"] == t["peaks"][0]


def _inv_qubits(m, t):
    lp, lps = hc.board_lp(S.sp2()), S.lp_of(S.sp2("scan"), "scan")
    return (hc.port_binding(lp, readout="measured").qubits, hc.port_binding(lp, readout="coherent").qubits,
            hc.port_binding(lps, readout="measured", balanced=False).qubits) == t["peaks"] == (4789, 8883, 5553)


def _inv_terms(m, t):
    lp, lps = hc.board_lp(S.sp2()), S.lp_of(S.sp2("scan"), "scan")
    scan = hc.port_binding(lps, readout="measured", balanced=False).terms
    return scan == t["scan_terms"] and all(
        hc.port_binding(lp, readout="measured", cutoffs=cut, balanced=prov == "balanced").terms
        == t["terms"][(prov, cut)] for prov, cut in CASES[:3])


def _inv_static(m, t):
    lp, lps = hc.board_lp(S.sp2()), S.lp_of(S.sp2("scan"), "scan")
    X, Z = hc.pool_need(lp, D, W)
    return (hc.static_layout(lp, D, W, X, Z)["total"], hc.static_layout(lp, D, W, X, Z, xW=4095)["total"],
            hc.static_layout(lps, D, W, *hc.pool_need(lps, D, W))["total"]) == t["static"] == (33070, 49453, 90414)


def _inv_ledger(m, t):
    p = _mine_price("measured", hc.Cutoffs(85, 85, 85))
    return (Fraction(p["budget"]["reserved"]) == DELTA / 2 and Fraction(p["budget"]["ledger"]["total"]) <= DELTA / 2
            and Fraction(p["budget"]["ledger"]["hybridCT"]) == t["price"][("measured", "balanced", hc.Cutoffs(85, 85, 85))][3])


def _inv_family_ledger(m, t):
    cut = hc.Cutoffs(85, None, 85)
    p = _mine_price("measured", cut, design={"data": CAT_APPROX})
    L = t["family_ledger"](DELTA, m.Convention(D, W, R, 0), p["rotations"], rcut(m, cut), {"data": Fraction(25, 10 ** 5)},
                           gradient=True)
    return (Fraction(p["budget"]["prepBudget"]) == L["prep"] and Fraction(p["budget"]["synthesisBudget"]) == L["rest"]
            and Fraction(p["budget"]["reserved"]) == L["reserved"])


def _inv_ct(m, t):
    return all(co.ct_bound(n, tt) == v for (n, tt), v in t["ct"].items())


def _inv_gradient(m, t):
    return all({k: v for k, v in co.gradient_classes(n).items() if v} == g for n, g in t["gradient"].items())


def _inv_verdicts(m, t):
    return [a for a, _ in verdicts_mine()] == t["verdicts"]


def verdicts_mine():
    out = []
    for design, readout, cut in ADMISSION:
        route = "A" if design.get("comparator") == CAT_EXACT else None
        b = hc.port_binding(hc.board_lp(S.sp2()), readout=readout, cutoffs=cut)
        try:
            out.append((co.check_design(design, readout, b, route)["verdict"], None))
        except co.ComparatorRefused as e:
            out.append((e.cls, None))
    return out


def _inv_design_qubits(m, t):
    got = {"row4": _mine_price("measured", hc.EXACT, design={"data": CAT_APPROX})["qubits"],
           "row5": _mine_price("measured", hc.EXACT, design={"work": RS_APPROX})["qubits"],
           "row7": _mine_price("measured", hc.EXACT, design={"comparator": CAT_EXACT}, route="A")["qubits"]}
    return got == t["design_q"] == {"row4": 4828, "row5": 4789, "row7": 11438}


def _inv_routes(m, t):
    want = {"A": (8256747, 4692), "B-Y": (16551240, 7042), "B-ext": (16478094, 5866), "B-pp": (2157458627, 4694)}
    if any((co.scaled_route_cost(W, r)["ands"], co.scaled_route_cost(W, r)["workspace"]) != v for r, v in want.items()):
        return False
    if co.scaled_route_cost(W, "A")["multiplierAnds"] != 2750685:
        return False
    q = {r: _mine_price("measured", hc.EXACT, design={"comparator": CAT_EXACT}, route=r) for r in want}
    default = _mine_price("measured", hc.EXACT, design={"comparator": CAT_EXACT})
    return ({r: (p["qubits"], p["catalyst"]["b"]) for r, p in q.items()}
            == {"A": (11438, 2347), "B-Y": (13788, 2347), "B-ext": (12612, 2347), "B-pp": (11440, 2347)}
            and (default["qubits"], default["T"]) == (q["A"]["qubits"], q["A"]["T"]))


def _inv_leading(m, t):
    """The leading-bit cut: the closed form at the values instantiated from the emitted template (33, 5) and the full plan
    (the unbanded ladder); priced with ctBound."""
    if co.leading_cost(33, 5) != (811, 132) or co.leading_cost(40, 20) != qft_overlay.band_census(40, 39):
        return False
    p = _mine_price("measured", hc.Cutoffs(None, ("leading_bit", 85), None))
    return Fraction(p["budget"]["ledger"]["hybridCT"]) == R * 2 * co.ct_bound(2049, 85) and \
        p["T"] < _mine_price("measured", hc.EXACT)["T"]


def _inv_selection(m, t):
    """Comparator member cuts are charged the model's cmp_allowance (x R); an intake selection that is not the document's
    is refused."""
    p = _mine_price("measured", hc.Cutoffs(wide=85, carry=85, accum=85, low=40))
    if Fraction(p["budget"]["ledger"]["comparator"]) != R * m.cmp_allowance(D, W, 0, 85, 85, 85, 40):
        return False
    from test_hybrid_census import intake_selection
    d = S.doc("E")
    sel = dict(intake_selection(d), scaled_route="B-Y")
    try:
        co.bind_compiled_hybrid(S.template_policy(), d, verifier_pin=co.VERIFIER_PIN, lean_source=b"s", selection=sel)
        return False
    except hc.HybridRefused as e:
        return e.cls == "R:hybrid-selection"


def _inv_identity(m, t):
    p = _mine_price("measured", hc.EXACT)
    return p["identity"] and p["tPerRotation"] == S.eng().fullalg.sc.ts_per_rotation(0.01, p["rotations"])


def _inv_binding(m, t):
    from test_hybrid_census import _mut_convention_v, _mut_p3_balanced, _mut_p4_twice
    P = S.template_policy()
    try:
        hc.bind_compiled_hybrid(P, S.doc("B"), verifier_pin=readout_overlay.VERIFIER_PIN, lean_source=b"s")
        hc.bind_compiled_hybrid(P, S.doc("C"), verifier_pin=readout_overlay.VERIFIER_PIN, lean_source=b"s")
    except Exception:
        return False
    for mut in (_mut_convention_v, _mut_p3_balanced, _mut_p4_twice):
        d = S.doc("B")
        mut(d)
        try:
            hc.bind_compiled_hybrid(P, d, verifier_pin=readout_overlay.VERIFIER_PIN, lean_source=b"s")
            return False
        except hc.HybridRefused:
            pass
    return True


def _inv_refusals(m, t):
    b = hc.port_binding(hc.board_lp(S.sp2()), readout="measured")
    for design in ({"scratch": RS_EXACT}, {"scratch": None}):
        try:
            co.check_design(design, "measured", b)
            return False
        except co.ComparatorRefused as e:
            if e.cls != "R:cmp-scratch-family":
                return False
    try:
        co.project(S.sp2("exact"), S.coherent_of("sp2"), b, selective_kick={"steps": ["step2"]})
        return False
    except co.ComparatorRefused as e:
        return e.cls == "R:cmp-selective-kick"


INVARIANTS = {k[5:]: v for k, v in globals().items() if k.startswith("_inv_")}


_CACHED = (co._split, co._approx_split, co.ct_tail, co.scaled_route_cost)


def _clear():
    for f in _CACHED:
        f.cache_clear()


def run_invariants(m, t):
    _clear()
    failed = []
    for name, fn in INVARIANTS.items():
        try:
            ok = fn(m, t)
        except Exception:
            ok = False
        if not ok:
            failed.append(name)
    _clear()
    return failed


def _wrap_sites(mp, fn):
    orig = hc.expected_sites

    def expected_sites(*a, **k):
        return tuple(fn(list(orig(*a, **k))))
    mp.setattr(hc, "expected_sites", expected_sites)


def _m1(mp):
    _wrap_sites(mp, lambda s: [x for x in s if x.template != "scaled_qft"])


def _m1b(mp):
    orig = co.row_cost
    mp.setattr(co, "row_cost", lambda lp, row, neg: (0, 0) if row["template"] == "scaled_qft" else orig(lp, row, neg))


def _m2(mp):
    def f(s):
        idx = [i for i, x in enumerate(s) if x.slot == "site4Low"][:2]
        return [x for i, x in enumerate(s) if i not in idx]
    _wrap_sites(mp, f)


def _m3(mp):
    _wrap_sites(mp, lambda s: s[:18] + s[24:])


def _m4(mp):
    mp.setattr(co, "gradient_classes", lambda n: {"clifford": 0, "t": 0, "rotation": n})


def _m5(mp):
    mp.setattr(hc, "measured_base", lambda d, w: d + w + 3)


def _m6(mp):
    mp.setattr(hc, "check_valuation", lambda v: None)


def _m7(mp):
    orig = co.ct_allowance
    mp.setattr(co, "ct_allowance", lambda rows: orig(rows) / R)


def _m8(mp):
    from dataclasses import replace

    def f(s):
        caps = next(x.caps for x in s if x.caps is not None) if any(x.caps for x in s) else None
        return [replace(x, template="balanced_phase_product", caps=caps) if x.slot == "site3" and caps else x for x in s]
    _wrap_sites(mp, f)


def _m9(mp):
    orig = co.check_design
    mp.setattr(co, "check_design", lambda design, *a, **k: orig(
        None if design is None else {f: v for f, v in design.items() if f != "scratch"}, *a, **k))


def _m10(mp):
    orig = hc.family_rows

    def family_rows(rows, family):
        anchor = {"data": "qft2", "work": "qft1"}.get(family)
        if anchor is None:
            return orig(rows, family)
        width = next(r["xw"] for r in rows if r["slot"] == anchor)
        return [r for r in rows if r["template"] in hc.QFT_TEMPLATES and r["xw"] == width]
    mp.setattr(hc, "family_rows", family_rows)
    QFS = dict(hc.QFT_FAMILY_SLOTS, data=("qft2", "cmpCarry", "cmpAccum"), work=("qft1", "qft5", "cmpLow"))
    mp.setattr(hc, "QFT_FAMILY_SLOTS", QFS)


def _m11(mp):
    orig = co.project

    def project(policy, coherent, bound, **kw):
        out = orig(policy, coherent, bound, **kw)
        if bound.readout == "measured" and not isinstance(policy, S.eng().fullalg.lpol.PhasePolicy):
            ref = readout_overlay.project(policy, coherent)
            out.update(T=ref["T"], TBase=ref["TBase"], rotations=ref["rotations"], qubits=ref["qubits"])
        return out
    mp.setattr(co, "project", project)


def _e1(mp):
    mp.setattr(co, "gradient_classes", lambda n: {"clifford": n - 1, "t": 1, "rotation": 0})


def _e2(mp):
    orig = co._apply_design

    def apply(lp, bound, costs, admitted, negate):
        out = orig(lp, bound, costs, admitted, negate)
        out["claimed"] = sum((Fraction(qft_overlay.allowance_of(f, e["maxError"])) * e["calls"]
                              for f, e in out["families"].items() if e["maxError"]), Fraction(0))
        return out
    mp.setattr(co, "_apply_design", apply)


def _e4(mp):
    orig = co.ct_allowance
    mp.setattr(co, "ct_allowance", lambda rows: 2 * orig(rows))


def _e5(mp):
    mp.setattr(hc, "BOARD_WIDTH_RULE", "scan")


def _ledger_mut(mp, fn):
    orig = co.ledger

    def ledger(delta, rotations, **k):
        return fn(orig, delta, rotations, k)
    mp.setattr(co, "ledger", ledger)


def _e6(mp):
    def fn(orig, delta, rotations, k):
        b = k["b_ct"]
        out = orig(delta, rotations, **dict(k, b_ct=Fraction(0), designed=k["designed"] or b > 0))
        out["reserved"] -= b
        return out
    _ledger_mut(mp, fn)


def _e7(mp):
    from collections import Counter as C
    orig = hc._twiddles

    def tw(n, t):
        return C({(a - 1, b - 1) if t is not None else (a, b): k for (a, b), k in orig(n, t).items()})
    mp.setattr(hc, "_twiddles", tw)


def _e8(mp):
    from dataclasses import replace
    fa = S.eng().fullalg

    def f(s):
        need = fa.pr.layout_need(hc.board_lp(S.sp2()), {"xW": 4095, "yW": 2048, "workW": 2347, "scratchW": 4398})
        return [replace(x, caps=(need["y"], need["work"])) if x.caps is not None else x for x in s]
    _wrap_sites(mp, f)


def _e9(mp):
    orig = co.check_design

    def check_design(design, readout, bound, route=None):
        live = {f: v for f, v in (design or {}).items() if v is not None and v != RS_EXACT}
        if bound.cutoffs.any and live:
            co.refuse("R:cmp-approx-stacked", "approximate CT stacked on a designed family")
        return orig(design, readout, bound, route)
    mp.setattr(co, "check_design", check_design)


def _e10(mp):
    mp.setattr(hc, "coherent_base", lambda xW, d, w: xW + d + w + 4)


def _e11(mp):
    orig = hc.static_layout

    def static(lp, d, w, X, Z, xW=None):
        out = orig(lp, d, w, X, Z, xW)
        out["registers"]["data"] -= 1
        out["registers"]["work"] -= 1
        out["total"] -= 2
        return out
    mp.setattr(hc, "static_layout", static)


def _e12(mp):
    orig = hc.row_term
    fa = S.eng().fullalg

    def row_term(lp, row):
        if row["template"] in ("qft", "scaled_qft"):
            return max(2 + fa.ppk.site_peak(lp, a, b, hc._impl()) for (a, b) in hc.twiddles(row["xw"]))
        return orig(lp, row)
    mp.setattr(hc, "row_term", row_term)


def _e13(mp):
    mp.setattr(co, "PI_UP_RATIONAL", Fraction(22, 7))


def _e14(mp):
    def fn(orig, delta, rotations, k):
        out = orig(delta, rotations, **k)
        out["pool"], out["reserved"] = out["pool"] * 2, Fraction(0)
        return out
    _ledger_mut(mp, fn)


def _c1(mp):
    orig = co.scaled_route_cost

    def cost(n, route):
        out = dict(orig(n, route))
        if route == "A":
            out["ands"] -= out["multiplierAnds"]
        return out
    mp.setattr(co, "scaled_route_cost", cost)


def _c2(mp):
    orig = co._apply_design

    def apply(*a):
        out = orig(*a)
        if out["b"] == 2347:
            out["b"] = 2050
        return out
    mp.setattr(co, "_apply_design", apply)


def _c3(mp):
    orig = co._apply_design

    def apply(*a):
        out = orig(*a)
        for s in ("cmpLow", "cmpLowM"):
            if s in out["workspace"]:
                out["workspace"][s] = 4098
        return out
    mp.setattr(co, "_apply_design", apply)


def _c4(mp):
    orig = co.scaled_route_cost

    def cost(n, route):
        out = dict(orig(n, route))
        if route == "A":
            out["multiplierAnds"] -= 1
            out["ands"] -= 1
        return out
    mp.setattr(co, "scaled_route_cost", cost)


def _x1(mp):
    orig = hc.walked_sites
    mp.setattr(hc, "walked_sites", lambda ev: tuple(s[:5] + (False,) for s in orig(ev)))


def _x2(mp):
    def fn(orig, delta, rotations, k):
        return orig(delta, rotations, **dict(k, designed=True))
    _ledger_mut(mp, fn)


def _x3(mp):
    mp.setattr(co, "leading_cost", lambda n, t: qft_overlay.band_census(n, n - 1))


def _x4(mp):
    mp.setattr(co, "cmp_allowance", lambda rows: Fraction(0))


def _x5(mp):
    orig = hc.bind_compiled_hybrid
    mp.setattr(hc, "bind_compiled_hybrid", lambda *a, selection=None, **k: orig(*a, **k))


def _x6(mp):
    mp.setattr(hc, "DEFAULT_SCALED_ROUTE", "B-Y")


MUTANTS = {
    "m1": ("scaled_qft omitted from the census", _m1), "m1b": ("scaled_qft priced 0", _m1b),
    "m2": ("P4 x2 instead of x4", _m2), "m3": ("adjoint stream body dropped", _m3),
    "m4": ("every phase-gradient phase a rotation", _m4), "m5": ("base without the Step-4 helper", _m5),
    "m6": ("v != 0 not refused", _m6), "m7": ("CT allowance per call (no xR)", _m7),
    "m8": ("P3 retargeted to balanced", _m8), "m9": ("scratch family accepted", _m9),
    "m10": ("data/work families by width", _m10), "m11": ("priced as the reference", _m11),
    "e1": ("gradient classified at the even representative", _e1), "e2": ("family max_error charged per call", _e2),
    "e4": ("factor 2 on the CT term", _e4), "e5": ("scan widths for the board figure", _e5),
    "e6": ("CT term carved from the reserved half", _e6), "e7": ("truncated twiddle without the +1 growth", _e7),
    "e8": ("balanced caps from the reference layout (H3)", _e8), "e9": ("stacking refused across families", _e9),
    "e10": ("coherent base keeps the recycled control", _e10), "e11": ("static without dataTop / helper", _e11),
    "e12": ("QFT twiddles balanced in the timeline", _e12), "e13": ("ctBound with 22/7", _e13),
    "e14": ("whole delta to the pool", _e14),
    "c1": ("a = -M priced as a plain merged QFT (route A without the multiplier)", _c1),
    "c2": ("gradient b from wide (2050)", _c2), "c3": ("comparator workspace 4,098 (wide's)", _c3),
    "c4": ("multiplier at an M-dependent count", _c4),
    "x1": ("walker loses the direction under adj", _x1), "x2": ("ledger divided when nothing is designed", _x2),
    "x3": ("leading-bit cut priced as the exact ladder", _x3), "x4": ("comparator member cuts charged nothing (b_cmp dropped)", _x4),
    "x5": ("the intake's selection ignored", _x5), "x6": ("default a = -M route not A", _x6),
}


def test_the_unmutated_implementation_passes_every_invariant(m, targets):
    assert run_invariants(m, targets) == []


@pytest.mark.parametrize("name", sorted(MUTANTS))
def test_every_mutant_bites(m, targets, monkeypatch, name, record_property):
    """Each mutant (the model's m1-m11 and e1-e14 re-expressed against this implementation, plus N4's catalytic-member
    mutants c1-c4 and two of this lane's) must fail at least one invariant. Production change that would fail this: an
    invariant that no longer guards the rule the mutant breaks."""
    MUTANTS[name][1](monkeypatch)
    failed = run_invariants(m, targets)
    record_property("failed", ",".join(failed))
    print(f"MUTANT {name}: {MUTANTS[name][0]} -> fails {failed}")
    assert failed, f"mutant {name} ({MUTANTS[name][0]}) survives"
