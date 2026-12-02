"""forshor_aqft's driver on the reference multiplication (`export_v2/aqft_overlay.py`).

The census and the bound are checked against an independent enumeration written from the Lean definitions
(`truncPlan`/`truncPairs`, `CrossPair.order`, `truncTail`, `truncCPCount`; ApproxQFT/Construction/Truncated.lean), the
refusals against ForShor's rule names, and (slow) one priced driver against a recomputation from the frozen parts.
"""
from fractions import Fraction
import gzip
import json
from pathlib import Path

import pytest

from export_v2 import aqft_overlay as ao, comparator_overlay as co

DATA = Path(__file__).parent / "data"


def brute_plan(n, keep):
    """Every cross pair of the CT recursion on n qubits as (node size s, i, j), right half first as `truncPlan`."""
    if n < 2:
        return []
    l, r = n // 2, n - n // 2
    here = [(n, i, j) for i in range(l) for j in range(r) if keep(n, i, j)]
    return brute_plan(r, keep) + here + brute_plan(l, keep)


def order(s, i, j):
    return s - (i + j)          # CrossPair.order = regSize r - (i + j)


@pytest.mark.parametrize("n", [2, 3, 5, 8, 13, 31, 64])
@pytest.mark.parametrize("m", [1, 2, 3, 4, 7, 100])
def test_classic_census_is_truncPlan(n, m):
    """Kept pairs per reduced denominator equal the enumeration of `truncPairs`, and their total is Lean's
    `truncCPCount`. Change that fails it: keeping `order < m`, or swapping the halves' widths."""
    pairs = brute_plan(n, lambda s, i, j: order(s, i, j) <= m)
    hist = {}
    for s, i, j in pairs:
        hist[s - 1 - i - j] = hist.get(s - 1 - i - j, 0) + 1
    assert ao.classic_pairs(n, m) == hist
    assert len(pairs) == ao.trunc_cp_count(n, m)
    base, rot = ao.classic_cost(n, m)
    assert base == 4 * len(pairs) + hist.get(2, 0)
    assert rot == sum(c for d, c in hist.items() if d >= 3)


@pytest.mark.parametrize("n", [2, 4, 9, 16, 33])
def test_full_classic_is_full_directCT(n):
    """At m >= n and t >= ceil(n/2) both plans are the full direct plan (`leadingPlan_full`), so their prices agree."""
    assert ao.classic_cost(n, n) == co.leading_cost(n, n)
    assert ao.trunc_bound(n, n) == 0 == co.ct_bound(n, n)


@pytest.mark.parametrize("n", [3, 6, 17, 40])
def test_trunc_bound_is_the_omitted_phase_sum(n):
    """`truncTail n m` is the sum of 2^-order over the omitted pairs of the plan (orderSum counts the textbook ladder,
    whose multiset of orders the CT recursion keeps). Change that fails it: an off-by-one in the order filter."""
    for m in range(1, n + 2):
        omitted = brute_plan(n, lambda s, i, j: order(s, i, j) > m)
        tail = sum((Fraction(1, 2 ** order(s, i, j)) for s, i, j in omitted), Fraction(0))
        assert ao.trunc_bound(n, m) == min(Fraction(2), Fraction(44, 7) * tail)
    assert all(ao.trunc_bound(n, m + 1) <= ao.trunc_bound(n, m) for m in range(1, n))


def body(**roles):
    return {"schema": ao.SCHEMA, **roles}


def test_parse_driver():
    assert ao.parse_driver(body(work={"choice": "classic", "m": 5})) == {"work": ("classic", 5)}
    assert ao.parse_driver(body(dataCarry={"choice": "directCT", "t": 9}, work={"choice": "arithmeticCT", "t": 3})) \
        == {"work": ("arithmeticCT", 3), "dataCarry": ("directCT", 9)}


@pytest.mark.parametrize("bad, cls", [
    ({"schema": "x", "work": {"choice": "classic", "m": 5}}, "R:aqft-format"),
    (body(), "R:aqft-format"),
    (body(work={"choice": "classic", "m": 0}), "R:aqft-parameter"),
    (body(work={"choice": "classic", "t": 5}), "R:aqft-format"),
    (body(work={"choice": "banded", "m": 5}), "R:aqft-format"),
    (body(exponent={"choice": "classic", "m": 5}), "R:aqft-format"),
    (body(work={"choice": "directCT", "t": True}), "R:aqft-parameter"),
])
def test_parse_driver_refuses(bad, cls):
    with pytest.raises(ao.AqftOverlayRefused, match=cls):
        ao.parse_driver(bad)


@pytest.mark.parametrize("driver, cls", [
    ({"scratch": ("approximate", 3)}, "R:aqft-format"),
])
def test_reference_cells_off_the_lean_peak_are_refused_by_forshors_names(driver, cls):
    with pytest.raises(ao.AqftOverlayRefused, match=cls):
        ao.check_reference(driver)
    ao.check_reference({"work": ("classic", 3), "dataCarry": ("directCT", 9), "scratch": ("classic", 5)})
    ao.check_reference({"work": ("arithmeticCT", 3), "dataCarry": ("arithmeticCT", 9), "scratch": ("directCT", 5)})
    ao.check_reference({"scratch": ("arithmeticCT", 3)})


# --------------------------------------------------------------------------- engine-backed (slow)


@pytest.fixture(scope="module")
def priced():
    from export_v2 import engine
    from intake_v2 import policy_from_document
    eng = engine.load()
    compiled = json.loads(gzip.decompress((DATA / "readout_submitted_931bbf1.json.gz").read_bytes()))
    policy = policy_from_document(eng, compiled["document"]).with_widths("exact")
    return policy, eng.fullalg.price_full(policy, 2048, 1e-2, detail=True)


@pytest.mark.slow
@pytest.mark.parametrize("roles", [
    {"scratch": {"choice": "classic", "m": 60}},
    {"work": {"choice": "directCT", "t": 85}, "scratch": {"choice": "directCT", "t": 85}},
    {"work": {"choice": "directCT", "t": 85}},
    {"dataCarry": {"choice": "classic", "m": 40}},
    {"work": {"choice": "classic", "m": 60}, "dataCarry": {"choice": "directCT", "t": 64}},
    {"work": {"choice": "arithmeticCT", "t": 85}},
    {"work": {"choice": "arithmeticCT", "t": 38}, "dataCarry": {"choice": "arithmeticCT", "t": 85},
     "scratch": {"choice": "classic", "m": 60}},
    {"scratch": {"choice": "arithmeticCT", "t": 85}},
    {"work": {"choice": "arithmeticCT", "t": 85}, "dataCarry": {"choice": "arithmeticCT", "t": 85},
     "scratch": {"choice": "arithmeticCT", "t": 38}},
])
def test_priced_driver_recomputes_from_the_frozen_parts(priced, roles):
    """Recompute T from the measured census, the role sites' exact split and the closed forms; the qubits do not move
    (a phase product sets the measured peak). Change that fails it: substituting once per round instead of per call,
    or not carving the allowance."""
    from export_v2 import engine, readout_overlay
    policy, coherent = priced
    fa = engine.load().fullalg
    out = ao.project(policy, coherent, body(**roles))
    m = readout_overlay.project(policy, coherent)
    lp = fa.to_l2q_full(policy, "exact")
    base, rot, allowance = m["TBase"], m["rotations"], Fraction(0)
    w = coherent["widths"]
    width = {"work": w["workW"], "dataCarry": w["yW"] + 1, "scratch": w["scratchW"]}
    for role, v in roles.items():
        n, p = width[role], v.get("m", v.get("t"))
        ex = fa.cc.split(fa.pr.PolicyQFT(lp, n, fa.HEADLINE))
        b1, r1 = (ao.classic_cost(n, p) if v["choice"] == "classic" else co.leading_cost(n, p) if v["choice"] == "directCT"
                  else co._approx_split(lp, n, p, coherent["negate"]))
        calls = (4 if role == "scratch" else 2) * m["rounds"]
        base += (b1 - ex.base) * calls
        rot += (r1 - ex.rot) * calls
        allowance += calls * (ao.trunc_bound(n, p) if v["choice"] == "classic" else co.ct_bound(n, p))
        assert out["roles"][role]["calls"] == calls
    eps = (Fraction(fa.sc.ROTATION_FRACTION) * Fraction("1e-2") - allowance) / rot
    assert out["TBase"] == base and out["rotations"] == rot
    assert abs(out["eps"] - float(eps)) <= 1e-12 * float(eps)
    assert out["T"] == base + rot * fa.sc.ts_per_rotation_eps(out["eps"])
    assert out["qubits"] == m["qubits"] and out["workspaceQubits"] == 0
    assert out["leanPeakExtra"] == m["peakExtra"]


DESIGNS = [
    {"data": {"backend": "catalytic", "target": "exact"}},
    {"data": {"backend": "ross_selinger", "target": "approximate", "max_error": "1e-4"}},
    {"scratch": {"backend": "catalytic", "target": "approximate", "max_error": "1e-5"}},
]


@pytest.mark.slow
@pytest.mark.parametrize("design", DESIGNS)
def test_driver_beside_a_design_is_one_division(priced, design):
    """Item 6: the design's census patch is `qft_overlay.price_design`'s from the driver's census (called, not restated),
    and the pool is divided ONCE with both ledgers carved: eps = (pool - driver - families - prep) / R'. Reductions: the
    census equals `readout_qft_overlay`'s joint census moved by the driver's role patch, and with the driver's allowance
    put back the division is readout_qft_overlay's own. Changes that fail it: dividing the pool twice (driver alone, then
    design alone), or not carving the driver's allowance."""
    from export_v2 import engine, readout_qft_overlay as rq, qft_overlay as qo
    policy, coherent = priced
    fa = engine.load().fullalg
    driver = body(work={"choice": "directCT", "t": 85})
    alone = ao.project(policy, coherent, driver)
    both = ao.project(policy, coherent, driver, design=design)
    plain = rq.project(policy, coherent, design)
    d = both["design"]
    # the census: the design's patch on top of the driver's
    assert both["TBase"] - alone["TBase"] == plain["TBase"] - plain["readoutTBase"]
    assert both["rotations"] - alone["rotations"] == plain["rotations"] - plain["readoutRotations"]
    assert d["families"] == plain["families"] and d["substituted"] == plain["substituted"]
    # one division
    pool = Fraction(fa.sc.ROTATION_FRACTION) * Fraction("1e-2")
    driver_allowance = Fraction(both["budget"]["allowance"])
    claimed = Fraction(d["budget"]["allowances"])
    prep = Fraction(d["budget"]["prepBudget"])
    assert claimed == Fraction(plain["budget"]["allowances"]) and driver_allowance == Fraction(alone["budget"]["allowance"])
    want_prep = min(pool / 10, (pool - driver_allowance - claimed) / 2) if plain["catalysed"] else Fraction(0)
    rest = pool - driver_allowance - claimed - want_prep
    assert prep == want_prep and Fraction(both["budget"]["synthesisBudget"]) == rest == Fraction(d["budget"]["synthesisBudget"])
    assert both["eps"] == qo._lower_float(rest / both["rotations"]) == d["eps"]
    prep_t = d["catalyst"]["T"] if d["catalyst"] else 0.0
    assert both["T"] == both["TBase"] + both["rotations"] * fa.sc.ts_per_rotation_eps(both["eps"]) + prep_t == d["T"]
    assert both["eps"] < plain["eps"] or both["rotations"] != plain["rotations"]
    # the qubits: the measured count, the catalyst register, and the sites' workspace
    assert both["qubits"] == both["readoutQubits"] + d["catalystQubits"] + both["workspaceQubits"]
    assert both["workspaceQubits"] >= d["workspaceQubits"]
    block = ao.panel_block(both)
    assert block["design"] == d and "design" not in ao.panel_block(alone)


@pytest.mark.slow
def test_driver_beside_a_design_refuses_by_name(priced):
    policy, coherent = priced
    driver = body(work={"choice": "directCT", "t": 85})
    with pytest.raises(ao.AqftOverlayRefused, match="R:aqft-stacked"):
        ao.project(policy, coherent, driver, design={"work": {"backend": "catalytic", "target": "exact"}})
    with pytest.raises(ao.AqftOverlayRefused, match="R:aqft-design"):
        ao.project(policy, coherent, driver, design={"exponent": {"backend": "catalytic", "target": "exact"}})
    with pytest.raises(ao.AqftOverlayRefused, match="R:aqft-design|R:aqft-budget"):
        ao.project(policy, coherent, driver, design={"data": {"backend": "ross_selinger", "target": "approximate",
                                                              "max_error": "5e-3"}})


CATALYTIC_STEP = {"backend": "catalytic", "max_error": "1e-5"}


@pytest.mark.parametrize("measured", [True, False])
@pytest.mark.parametrize("step", ["step1", "step2", "step4", "step5"])
def test_design_plan_refuses_a_catalytic_step_by_name(step, measured):
    """The review repro: `parse_design` admits catalytic step keys but its plan holds families only, so the step was
    dropped from the driver's price with no refusal. ForShor's `aqftCatalyticStep` refuses the pair; so does the pricer."""
    driver = {"work": ("directCT", 85)}
    design = {"data": {"backend": "catalytic", "target": "approximate", "max_error": "1e-4"}, step: CATALYTIC_STEP}
    with pytest.raises(ao.AqftOverlayRefused, match=rf"R:aqft-catalytic-step: .*\['{step}'\]"):
        ao.design_plan(driver, design, measured)
    with pytest.raises(ao.AqftOverlayRefused, match="R:aqft-catalytic-step"):
        ao.design_plan(driver, {step: CATALYTIC_STEP}, measured)
    assert ao.design_plan(driver, {"data": design["data"]}, measured) == {"data": ("catalytic", "approximate", "1e-4")}


@pytest.mark.slow
def test_driver_beside_a_catalytic_step_is_refused_not_priced(priced):
    policy, coherent = priced
    driver = body(work={"choice": "directCT", "t": 85})
    for design in ({"data": {"backend": "catalytic", "target": "exact"}, "step2": CATALYTIC_STEP}, {"step5": CATALYTIC_STEP}):
        with pytest.raises(ao.AqftOverlayRefused, match="R:aqft-catalytic-step"):
            ao.project(policy, coherent, driver, design=design)


@pytest.mark.slow
def test_driver_beside_a_design_on_the_coherent_run(priced):
    """The coherent run: `qft_overlay.parse_design`'s plan (exponent allowed), the same one division."""
    policy, coherent = priced
    both = ao.project(policy, coherent, body(dataCarry={"choice": "classic", "m": 60}),
                      design={"exponent": {"backend": "catalytic", "target": "exact"}}, measured=False)
    assert both["mode"] == ao.COHERENT_MODE and both["design"]["substituted"] == ["exponent"]
    assert both["qubits"] == both["readoutQubits"] + both["design"]["catalystQubits"] + both["workspaceQubits"]


# --------------------------------------------------------------------------- the hybrid: the driver's cuts


def hybrid_doc(driver, own=None):
    d = {"submitted_comparator": "HRS-PP-hybrid", ao.KEY: driver}
    if own is not None:
        d[ao.APPROX_CT_KEY] = own
    return d


def test_fold_into_hybrid_is_forshors_mergeInto():
    """`AqftDriver.mergeInto`: work -> t1, t5; dataCarry -> t2; directCT -> leading_bit, arithmeticCT -> truncated; the
    submission's own cutoffs kept. A document without the driver is returned as is."""
    doc = hybrid_doc(body(work={"choice": "directCT", "t": 12}, dataCarry={"choice": "arithmeticCT", "t": 9}))
    assert ao.fold_into_hybrid(doc)[ao.APPROX_CT_KEY] == {
        "schema": ao.APPROX_CT_SCHEMA, "t1": {"cut": "leading_bit", "t": 12}, "t5": {"cut": "leading_bit", "t": 12},
        "t2": {"cut": "truncated", "t": 9}}
    own = {"schema": ao.APPROX_CT_SCHEMA, "t2": {"cut": "truncated", "t": 85}, "wide": {"cut": "truncated", "t": 9}}
    folded = ao.fold_into_hybrid(hybrid_doc(body(work={"choice": "directCT", "t": 12}), own))[ao.APPROX_CT_KEY]
    assert folded == {**own, "t1": {"cut": "leading_bit", "t": 12}, "t5": {"cut": "leading_bit", "t": 12}}
    plain = {"submitted_comparator": "HRS-PP-hybrid"}
    assert ao.fold_into_hybrid(plain) is plain
    # Classic m in the hybrid's slots is the `classic` cut (template classic_qft), t carrying m
    doc = hybrid_doc(body(work={"choice": "classic", "m": 60}, dataCarry={"choice": "directCT", "t": 9}))
    assert ao.fold_into_hybrid(doc)[ao.APPROX_CT_KEY] == {
        "schema": ao.APPROX_CT_SCHEMA, "t1": {"cut": "classic", "t": 60}, "t5": {"cut": "classic", "t": 60},
        "t2": {"cut": "leading_bit", "t": 9}}


@pytest.mark.parametrize("doc, cls", [
    (hybrid_doc(body(scratch={"choice": "directCT", "t": 3})), "R:aqft-hybrid-scratch"),
    (hybrid_doc(body(work={"choice": "directCT", "t": 3}),
                {"schema": ao.APPROX_CT_SCHEMA, "t5": {"cut": "truncated", "t": 9}}), "R:aqft-stacked"),
    ({ao.KEY: body(work={"choice": "directCT", "t": 3})}, "R:aqft-format"),
])
def test_fold_into_hybrid_refuses_by_forshors_names(doc, cls):
    with pytest.raises(ao.AqftOverlayRefused, match=cls):
        ao.fold_into_hybrid(doc)


@pytest.mark.slow
def test_emitted_reference_driver_is_priced_through_price_views():
    """The document ForShor printed for `submittedAqftDriver := { work := .directCT 85, dataCarry := .classic 60 }` on
    the reference multiplication (a development build, `--balanced --readout submitted`): its key binds and
    `price_views` prices it by this rule, equal to `project` on the same frozen result; the default path is untouched."""
    from export_v2 import engine, pricing
    from intake_v2 import policy_from_document
    eng = engine.load()
    doc = json.loads(gzip.decompress((DATA / "aqft_reference_driver_A.json.gz").read_bytes()))
    assert doc[ao.KEY] == body(work={"choice": "directCT", "t": 85}, dataCarry={"choice": "classic", "m": 60})
    policy = policy_from_document(eng, doc)
    views = pricing.price_views(policy, "driver", "1e-2", ["full"], measured=True, aqft=doc[ao.KEY])
    full = views["full"]["full"]
    again = ao.project(policy.with_widths("exact"), eng.fullalg.price_full(policy.with_widths("exact"), 2048, 1e-2,
                                                                          detail=True), doc[ao.KEY])
    assert full["aqft"]["T"] == again["T"] and full["aqft"]["qubits"] == again["qubits"]
    assert full["aqft"]["T"] < full["readout"]["T"] and full["aqft"]["qubits"] == full["readout"]["qubits"]
    coherent = pricing.price_views(policy, "driver", "1e-2", ["full"], measured=False, aqft=doc[ao.KEY])["full"]["full"]
    assert coherent["aqft"]["mode"] == ao.COHERENT_MODE and "readout" not in coherent


@pytest.mark.slow
def test_emitted_reference_driver_beside_a_coherent_exponent_design_through_price_views():
    """The coherent reference driver beside the coherent `exponent` design (Lean admits the pair: `attestableOn` with
    the exponent family alone, and the driver on the reference multiplication). `price_views` prices the design inside
    the driver's block, one division, equal to `project` on the same frozen result; the panel carries no separate
    `qft` block and ranks the driver's price. Changes that fail it: dropping the design beside the driver, or pricing
    it a second time as `fullRun.qft`."""
    from export_v2 import engine, mapping, pricing
    from intake_v2 import policy_from_document
    eng = engine.load()
    doc = json.loads(gzip.decompress((DATA / "aqft_reference_driver_A.json.gz").read_bytes()))
    design = {"exponent": {"backend": "catalytic", "target": "exact"}}
    policy = policy_from_document(eng, doc)
    full = pricing.price_views(policy, "driver", "1e-2", ["full"], measured=False, aqft=doc[ao.KEY],
                               design=design)["full"]["full"]
    exact = policy.with_widths("exact")
    again = ao.project(exact, eng.fullalg.price_full(exact, 2048, 1e-2, detail=True), doc[ao.KEY], design,
                       measured=False)
    alone = pricing.price_views(policy, "driver", "1e-2", ["full"], measured=False, aqft=doc[ao.KEY])["full"]["full"]
    assert full["aqft"]["mode"] == ao.COHERENT_MODE and full["aqft"]["design"]["substituted"] == ["exponent"]
    assert (full["aqft"]["T"], full["aqft"]["qubits"]) == (again["T"], again["qubits"])
    assert full["aqft"]["T"] != alone["aqft"]["T"] and "design" not in alone["aqft"]
    assert not any(k in full for k in ("qft", "readoutQft", "readout"))
    assert mapping.ranked_price_of(full) is full["aqft"]


@pytest.mark.slow
def test_emitted_hybrid_driver_binds_and_prices_on_the_hybrid_route():
    """The document ForShor printed for the hybrid with `{ work := .directCT 85, dataCarry := .arithmeticCT 85 }`: its
    block carries the merged cuts (t1 = t5 leading_bit 85, t2 truncated 85), and the folded document binds and prices on
    the unedited hybrid route (stacked provider)."""
    from export_v2 import comparator_overlay as cmp, engine
    from intake_v2 import policy_from_document
    eng = engine.load()
    doc = json.loads(gzip.decompress((DATA / "aqft_hybrid_driver_B.json.gz").read_bytes()))
    folded = ao.fold_into_hybrid(doc)
    assert folded[ao.APPROX_CT_KEY] == doc["hybrid"]["approx_ct"]
    policy = policy_from_document(eng, doc).with_widths("exact")
    coherent = eng.fullalg.price_full(policy, 2048, 1e-2, detail=True)
    src = (DATA / "aqft_hybrid_driver_B.Policy.lean").read_bytes()
    out = cmp.price_run(policy, coherent, folded, verifier_pin=cmp.VERIFIER_PIN, lean_source=src)
    assert out["provider"] == "stacked" and out["mode"] == "hrs-pp-hybrid-measured"
    with pytest.raises(Exception):
        cmp.price_run(policy, coherent, doc, verifier_pin=cmp.VERIFIER_PIN, lean_source=src)


@pytest.mark.slow
def test_coherent_driver_recomputes_from_the_coherent_census(priced):
    """The coherent chain (Lean `aqftCoherent_dist`, `aqftCoherent_fact`): the same substitution on the coherent census
    itself (the exponent IQFT kept), 2 calls per multiplication x xW multiplications; the qubits do not move."""
    from export_v2 import engine
    policy, coherent = priced
    fa = engine.load().fullalg
    roles = {"work": {"choice": "directCT", "t": 85}, "dataCarry": {"choice": "classic", "m": 60}}
    out = ao.project(policy, coherent, body(**roles), measured=False)
    lp = fa.to_l2q_full(policy, "exact")
    w = coherent["widths"]
    base, rot, allowance = coherent["T_base"], coherent["rotations"], Fraction(0)
    for role, n in (("work", w["workW"]), ("dataCarry", w["yW"] + 1)):
        v = roles[role]
        p = v.get("m", v.get("t"))
        ex = fa.cc.split(fa.pr.PolicyQFT(lp, n, fa.HEADLINE))
        b1, r1 = (ao.classic_cost(n, p) if v["choice"] == "classic" else co.leading_cost(n, p) if v["choice"] == "directCT"
                  else co._approx_split(lp, n, p, coherent["negate"]))
        calls = 2 * w["xW"]
        base += (b1 - ex.base) * calls
        rot += (r1 - ex.rot) * calls
        allowance += calls * (ao.trunc_bound(n, p) if v["choice"] == "classic" else co.ct_bound(n, p))
    assert out["mode"] == ao.COHERENT_MODE and out["TBase"] == base and out["rotations"] == rot
    assert out["eps"] == ao.qft_overlay._lower_float((Fraction(fa.sc.ROTATION_FRACTION) * Fraction("1e-2") - allowance) / rot)
    assert out["qubits"] == coherent["qubits_peak"] and out["T"] < coherent["T"]
