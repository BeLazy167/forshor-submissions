"""Catalytic phase-product steps: the declaration, the choice of (W, G), the census patch, the joint carve of the pool,
the shared gradient, the qubits, and every refusal.

The policy is the recorded compiled semiclassical fixture `readout_submitted_931bbf1`, priced by the frozen engine at
n = 2048, delta = 1e-2, with the three QFT families catalytic at 25e-5 where a test says so. Every test names the
production change that would fail it.
"""
from collections import Counter
from fractions import Fraction
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys

import pytest

from export_v2 import engine, full_run_design, leaf_census, phase_overlay as po, qft_overlay, readout_qft_overlay as rq

DATA = Path(__file__).parent / "data"
#: An independent reference model of the rule, located by $SYNTHESIS_BENCH; without it the cross-check is skipped.
BENCH = Path(os.environ.get("SYNTHESIS_BENCH") or "/nonexistent")
CAT = {"backend": "catalytic", "target": "approximate", "max_error": "25e-5"}
QFT3 = {f: CAT for f in ("data", "work", "scratch")}


def step(max_error):
    return {"backend": "catalytic", "max_error": max_error}


def body(qft=None, **phase):
    b = {"schema": full_run_design.DESIGN_SCHEMA, "modmul": "reference", "qft": qft or {}}
    if phase:
        b["phase_product"] = phase
    return {"schema": full_run_design.SELECTION_SCHEMA, "design": b}


@pytest.fixture(scope="module")
def priced():
    from intake_v2 import policy_from_document

    eng = engine.load()
    compiled = json.loads(gzip.decompress((DATA / "readout_submitted_931bbf1.json.gz").read_bytes()))
    policy = policy_from_document(eng, compiled["document"]).with_widths("exact")
    return policy, eng.fullalg.price_full(policy, 2048, 1e-2, detail=True)


@pytest.fixture(scope="module")
def baseline(priced):
    return rq.project(*priced, QFT3)


# --------------------------------------------------------------------------- the declaration


def test_explicit_default_steps_equal_omission():
    """`{"backend": "ross_selinger"}` is the default route: the converted design is the one without it, and a body
    asking for nothing else still converts to None. Production change that would fail this: carrying the default step
    into the design (which would then reach pricing), or refusing it."""
    rs = {"backend": "ross_selinger"}
    every = {s: rs for s in full_run_design.PHASE_STEPS}
    assert full_run_design.design_of(body(QFT3, **every)) == full_run_design.design_of(body(QFT3)) == QFT3
    assert full_run_design.design_of(body(None, **every)) is None
    assert full_run_design.design_of(body(None)) is None


def test_a_catalytic_step_joins_the_flat_design():
    got = full_run_design.design_of(body(QFT3, step2=step("1e-3"), step1={"backend": "ross_selinger"}))
    assert got == {**QFT3, "step2": step("1e-3")}
    assert full_run_design.design_of(body(None, step4=step("1e-3"))) == {"step4": step("1e-3")}
    assert po.parse_phase(got) == {"step2": ("1e-3", Fraction(1, 1000))}


@pytest.mark.parametrize("value,reason", [
    ({"backend": "catalytic"}, "needs a 'max_error'"),
    ({"backend": "catalytic", "max_error": "0.001"}, "compiled form"),
    ({"backend": "catalytic", "max_error": "1e+3"}, "compiled form"),
    ({"backend": "catalytic", "max_error": "0e-3"}, "not an error allowance"),
    ({"backend": "catalytic", "max_error": "1e-3", "W": 40}, "unexpected keys"),
])
def test_a_malformed_catalytic_step_is_refused_by_name(value, reason):
    with pytest.raises(po.PhaseOverlayRefused, match=reason) as error:
        po.parse_phase({"step2": value})
    assert "'step2'" in str(error.value)


@pytest.mark.parametrize("value", [{"backend": "fallback"}, {"backend": "selective_kick"}, {"backend": "catalytic"},
                                   {"backend": "ross_selinger", "max_error": "1e-3"}, "catalytic", None])
def test_other_step_routes_still_refused(value):
    """Every route but catalytic (or the bare default) stays refused by name, as `phase-product`. Production change
    that would fail this: widening the step reader beyond the catalytic backend."""
    for s in full_run_design.PHASE_STEPS:
        with pytest.raises(ValueError, match="phase-product step backend") as error:
            full_run_design.design_of(body(QFT3, **{s: value}))
        assert s in str(error.value)
    with pytest.raises(qft_overlay.QftOverlayRefused, match="names the phase-product step 'step2'"):
        qft_overlay.parse_design({"step2": {"backend": "fallback"}})


def test_a_step_under_qft_is_refused():
    with pytest.raises(ValueError, match="'step2', which is not a QFT family"):
        full_run_design.design_of(body({"step2": step("1e-3")}))


# --------------------------------------------------------------------------- review focus 4 and 5


def test_joint_pool_exhausted():
    """The families' and the steps' allowances are carved together: 3 x 25e-5 + 45e-4 >= the pool 5e-3 is refused at
    conversion, naming both kinds. Production change that would fail this: checking either kind alone."""
    with pytest.raises(ValueError) as error:
        full_run_design.design_of(body(QFT3, step2=step("45e-4")))
    text = str(error.value)
    assert "families' max_error allowances" in text and "phase-product steps' max_error allowances" in text
    assert "'step2': '45e-4'" in text and "leaves no synthesis budget" in text
    full_run_design.design_of(body(QFT3, step2=step("4e-3")))          # positive control: 4.75e-3 < 5e-3


def test_phase_product_requires_reference_and_measured(priced):
    """Only the reference multiplier admits a catalytic step, and only beside the semiclassical readout. Production
    change that would fail this: pricing a split-compare step on reference numbers, or a coherent run with the step."""
    for multiplier in ("split_compare", "quotient_stream"):
        sel = body(QFT3, step2=step("1e-3"))
        sel["design"]["modmul"] = multiplier
        with pytest.raises(ValueError, match="not the reference topology"):
            full_run_design.design_of(sel)
    with pytest.raises(qft_overlay.QftOverlayRefused, match="beside the semiclassical readout only"):
        qft_overlay.project(*priced, {**QFT3, "step2": step("1e-3")})
    with pytest.raises(rq.ReadoutQftRefused, match="beside the semiclassical readout only"):
        rq._joint(*priced, {"step2": step("1e-3")}, readout=False)


# --------------------------------------------------------------------------- the choice and the patch


@pytest.mark.slow
def test_single_step_parity(priced, baseline):
    """The two single-step points of the analysis this method comes from, at its allowances. The (W, G), the Ands and
    the bound are exact; T moves from the shared baseline by the analysis's own delta plus the shell's (its T was the
    board product's). Its absolute T was on an older QFT rule (b = 40), so the delta is what compares.
    Recorded: Step 2 T = 998,484,579,678.11, Step 4 T = 932,454,059,221.63, baseline 1,020,219,052,649.46."""
    want = {"step2": ("75e-5", 42, 16, 11369014020, 0.0007069668480069178, -16021948027),
            "step4": ("245e-5", 43, 15, 45842296500, 0.0024426112945648303, -64914893538)}
    assert baseline["T"] == pytest.approx(1020219052649.4625, rel=1e-12)
    for s, (me, W, G, ands, bound, dt) in want.items():
        j = rq.project(*priced, {**QFT3, s: step(me)})
        b = j["phaseSteps"]["steps"][s]
        assert (b["W"], b["G"], b["ands"]) == (W, G, ands)
        assert float(Fraction(b["bound"])) == bound
        assert b["shellDeltaT"] == -248 * b["leaves"]
        assert j["T"] - baseline["T"] == pytest.approx(dt + b["shellDeltaT"], rel=1e-6)
    assert rq.project(*priced, {**QFT3, "step2": step("75e-5")})["T"] == pytest.approx(998484579678.11, rel=1e-12)
    assert rq.project(*priced, {**QFT3, "step4": step("245e-5")})["T"] == pytest.approx(932454059221.63, rel=1e-12)


@pytest.mark.slow
def test_census_patch_and_qubits(priced, baseline):
    """TBase moves by the shell delta and 4 sum Ands, the rotations by the step's sites, and Q by b and the leaf's live
    set on Step 2's phase (411 + 62 - 412 = 61 at W = 42). Production change that would fail this: dropping the shell
    delta, not removing the rotations, or quoting Q without the leaf."""
    j = rq.project(*priced, {**QFT3, "step2": step("75e-5")})
    b = j["phaseSteps"]["steps"]["step2"]
    assert j["TBase"] - baseline["TBase"] == b["shellDeltaT"] + 4 * b["ands"] == b["shellDeltaT"] + b["rowsT"]
    assert baseline["rotations"] - j["rotations"] == b["sitesRemoved"] == 506756250 == 22 * b["leaves"]
    assert b["leafShapes"] == [[11, 11, 5625, 1936, 2184]] and b["leafQubits"] == 22 + max(23, 42 - 2)
    assert (j["catalystQubits"], j["workspaceQubits"]) == (42, 61)
    assert j["qubits"] == j["readoutQubits"] + 42 + 61 == 9311


@pytest.mark.slow
def test_ledger_holds(priced):
    j = rq.project(*priced, {**QFT3, "step2": step("75e-5"), "step4": step("245e-5")})
    bud = j["budget"]
    pool = Fraction(bud["pool"])
    assert Fraction(bud["allowances"]) == 3 * Fraction(1, 4000) + Fraction(75, 10**5) + Fraction(245, 10**5)
    assert Fraction(bud["phaseAllowances"]) == Fraction(320, 10**5)
    bounds = sum(Fraction(v["bound"]) for v in j["phaseSteps"]["steps"].values())
    qft = sum(Fraction(f["errorBound"]) for f in j["families"].values())
    assert bounds + qft + Fraction(bud["prepBudget"]) + j["rotations"] * Fraction(j["eps"]) <= pool
    assert bud["ledger"]["phaseApproximation"] >= float(bounds)
    assert Fraction(bud["synthesisBudget"]) == pool - Fraction(bud["allowances"]) - Fraction(bud["prepBudget"])


@pytest.mark.slow
def test_shared_b_is_max(priced):
    """One register: b = max(families' k_max + 1, steps' W). Production change that would fail this: a second register
    per step, or b taken from the families alone."""
    wide = rq.project(*priced, {**QFT3, "step4": step("245e-5")})
    assert wide["catalyst"]["b"] == wide["phaseSteps"]["steps"]["step4"]["W"] == 43
    loose = rq.project(*priced, {**QFT3, "step2": step("4e-3")})
    W = loose["phaseSteps"]["steps"]["step2"]["W"]
    assert W < 41 and loose["catalyst"]["b"] == 41
    assert loose["catalyst"]["phaseSteps"] == ["step2"] and loose["catalyst"]["families"] == ["data", "scratch", "work"]


@pytest.mark.slow
def test_phase_only_creates_catalyst(priced):
    """A catalysed step with no catalytic QFT family creates the catalyst alone: prep is carved and b = W."""
    j = rq.project(*priced, {"step2": step("1e-3")})
    s = j["phaseSteps"]["steps"]["step2"]
    assert j["catalyst"]["b"] == s["W"] and j["catalyst"]["families"] == []
    assert Fraction(j["budget"]["prepBudget"]) == Fraction(1, 2000) and j["catalyst"]["T"] > 0
    assert j["families"] == {} and j["identity"] is False


@pytest.mark.slow
def test_allowance_too_small_refused(priced):
    with pytest.raises(rq.ReadoutQftRefused, match="'step2': no gradient width .* allowance is too small"):
        rq.project(*priced, {**QFT3, "step2": step("1e-12")})


@pytest.mark.slow
def test_grid_edge_refused(priced):
    """A minimum on the grid's edge is refused, never clamped (a narrower grid would only pick a dearer point)."""
    with pytest.raises(po.PhaseOverlayRefused, match=r"\(W, G\) = \(42, 16\).*grid edge; reported, not priced"):
        po.step_plan(*priced, "step2", "75e-5", Fraction(75, 10**5),
                     grid=[(W, G) for W in range(42, 47) for G in range(12, 21)])
    ok = po.step_plan(*priced, "step2", "75e-5", Fraction(75, 10**5),
                      grid=[(W, G) for W in range(40, 47) for G in range(12, 21)])
    assert (ok["W"], ok["G"]) == (42, 16)


@pytest.mark.slow
def test_per_call_steps_sum_their_calls(priced, monkeypatch):
    """Steps 1 and 5 have one turn set per round: every call is enumerated, `perCall` is published, and its sums are
    the step's totals. Run on the first three rounds (the full run is the intake-time enumeration). Production change
    that would fail this: pricing every round at round 0's turns."""
    policy, coherent = priced
    full = leaf_census.leaf_census(policy, coherent, "step1")
    rounds = 3
    pc = full.per_call
    cut = leaf_census.Census("step1", rounds, full.sites // full.calls * rounds, full.leaves_per_call,
                             per_call=leaf_census._Rounds(pc._weights, pc._rs[:rounds], pc._N), fact=full.fact)
    row = dict(leaf_census.part_of(coherent, "step1"), rotations=cut.sites)
    monkeypatch.setattr(leaf_census, "leaf_census", lambda *a, **k: cut)
    monkeypatch.setattr(leaf_census, "part_of", lambda *a, **k: row)
    p = po.step_plan(policy, coherent, "step1", "5e-6", Fraction(5, 10**6), n_workers=2)
    assert len(p["perCall"]) == rounds
    assert sum(a for a, _ in p["perCall"]) == p["ands"] and sum(u for _, u in p["perCall"]) == p["units"]
    assert len({a for a, _ in p["perCall"]}) > 1, "the rounds' turns differ, so their Ands do"
    assert p["controlled"] and p["leafQubits"] == 22 + max(23, 22 + p["W"] - 2)
    one = po.step_plan(policy, coherent, "step1", "5e-6", Fraction(5, 10**6), n_workers=1)
    assert one == p, "the result does not depend on the number of workers"
    assert len(p["constantsSha256"]) == 64 and len(p["roots"]) == rounds


@pytest.mark.slow
def test_vectorised_equals_scalar(priced):
    """The integer per-round path (one mulmod per weight, no Fraction) agrees exactly with the census's exact turns on 5
    sampled rounds of each per-round step: the grid counts, and every constant K the digest hashes."""
    import math
    import random

    policy, coherent = priced
    grid = po.default_grid(22)
    f_top = max(W + G for W, G in grid) + 1
    fs = sorted({W + G for W, G in grid})
    for s in ("step1", "step5"):
        c = leaf_census.leaf_census(policy, coherent, s)
        items, rs, N = c.per_call.terms()
        reduced, ms = po._reduced(items, N), [m for *_, m in items]
        for e in random.Random(s).sample(range(c.calls), 5):
            fast, _digest = po._rounds_worker((reduced, ms, [rs[e]], N, f_top, fs, grid))[0]
            leaves = c.per_call[e]
            slow = po._grid_counts(po._columns(po._floors(leaves, f_top), [x.mult for x in leaves], f_top, fs), grid)
            assert fast == slow, (s, e)
            zs = po._round_floors(reduced, rs[e], N, f_top)
            assert zs == [((rs[e] * num) % (N * den) << f_top) // (N * den) for num, den, *_ in items], (s, e)
            for (num, den, *_), z in list(zip(items, zs))[:200]:
                tau = (Fraction(rs[e], N) * Fraction(num, den)) % 1
                for F in (42, 58, 78):
                    k = f_top - F
                    assert ((z + (1 << (k - 1))) >> k) % (1 << F) == math.floor(tau * (1 << F) + Fraction(1, 2)) % (1 << F)
    # the exact path, taken for a rational weight
    N, r = 1000003 * 999983, 123456789
    items = [(7, 3, 11, 11, 1), (5, 1, 11, 11, 1), (2**70 + 1, 9, 11, 11, 1)]
    want = [((Fraction(r, N) * Fraction(n, d)) % 1 * 2**79).__floor__() for n, d, *_ in items]
    assert po._round_floors(po._reduced(items, N), r, N, 79) == want


def _counts(zs, W, G, bits):
    """(sum Ands, nu_lo) of leaves with turn words `zs` at (W, G), from first principles."""
    F, k = W + G, bits - W - G
    ands = nu = 0
    for z in zs:
        K = ((z + (1 << (k - 1))) >> k) % (1 << F)
        d, j = ((3 * K) ^ K) >> 1, 0
        while d:
            if d & 1 and j < F:
                ands += max(F - max(j, G) - 2, 0)
                nu += j < G
            d >>= 1
            j += 1
    return ands, nu


def _census_words(census, scale, bits):
    """Every leaf's turn word from the published factored census alone, in canonical order."""
    import itertools

    out = []
    for sub in census["subs"]:
        for choice in itertools.product(*[[Fraction(v) for v in lv] for lv in sub["levels"]]):
            w = Fraction(int(sub["mult"]))
            for c in choice:
                w *= c
            out.append(((scale * w) % 1 * (1 << bits)).__floor__())
    return out


def _draw(seed, n, k):
    from hashlib import sha256

    out, t = [], 0
    while len(out) < min(k, n):
        v = int(sha256(f"{seed}:{t}".encode()).hexdigest(), 16) % n
        out += [v] if v not in out else []
        t += 1
    return out


@pytest.mark.slow
def test_the_published_block_rederives(priced, monkeypatch):
    """Everything a reader re-derives, from the published `phaseSteps` block and the board instance alone: every leaf's
    turn from the factored census, the Merkle roots, the drawn calls and leaves, each opening's path, and the sums.
    Production change that would fail this: publishing numbers the published census does not produce."""
    from hashlib import sha256

    from export_v2.phase_rounds import merkle_root, merkle_verify

    policy, coherent = priced
    full = leaf_census.leaf_census(policy, coherent, "step5")
    pc = full.per_call
    rounds = 12
    cut = leaf_census.Census("step5", rounds, full.sites // full.calls * rounds, full.leaves_per_call,
                             per_call=leaf_census._Rounds(pc._weights, pc._rs[:rounds], pc._N), fact=full.fact)
    real_census, real_part = leaf_census.leaf_census, leaf_census.part_of
    monkeypatch.setattr(leaf_census, "leaf_census",
                        lambda p, c, s, *a, **k: cut if s == "step5" else real_census(p, c, s, *a, **k))
    monkeypatch.setattr(leaf_census, "part_of", lambda c, s: dict(real_part(c, s), rotations=cut.sites)
                        if s == "step5" else real_part(c, s))
    j = rq.project(policy, coherent, {**QFT3, "step2": step("75e-5"), "step5": step("2e-5")})
    block = j["phaseSteps"]
    assert block["rule"] == po.RULE_PHASE and block["piUp"] == str(po.PI_UP)

    s2 = block["steps"]["step2"]
    N = int(s2["census"]["instance"]["N"])
    words = _census_words(s2["census"], Fraction(s2["census"]["scale"]), s2["turnBits"])
    assert len(words) == s2["census"]["leaves"] == s2["leaves"] // s2["calls"]
    assert merkle_root(words) == s2["root"]
    a, nu = _counts(words, s2["W"], s2["G"], s2["turnBits"])
    assert (a * s2["calls"], nu * s2["calls"]) == (s2["ands"], s2["nuLo"])
    assert [o["leaf"] for o in s2["openings"]] == _draw(s2["root"], len(words), 32)
    for o in s2["openings"]:
        assert int(o["z"], 16) == words[o["leaf"]] and merkle_verify(s2["root"], o["leaf"], words[o["leaf"]], len(words), o["path"])
    assert Fraction(s2["census"]["scale"]) == Fraction(N, 2 ** (coherent["widths"]["workW"] + coherent["widths"]["yW"] + 1))
    assert s2["shellDeltaT"] == sum(s2["calls"] * m * (sh - bd) for _lx, _lz, m, sh, bd in s2["leafShapes"])
    assert (s2["phase"], s2["phaseExtra"]) == (3, 411)

    s5 = block["steps"]["step5"]
    assert len(s5["perCall"]) == rounds and sum(x[0] for x in s5["perCall"]) == s5["ands"]
    assert sha256("".join(f"{e}:{h}\n" for e, (_a, _nu, h) in enumerate(s5["perCall"])).encode()).hexdigest() \
        == s5["constantsSha256"]
    a_inst = int(s5["census"]["instance"]["a"])
    drawn = []
    i = 0
    while len(drawn) < 8:
        e = int(sha256(f"{s5['constantsSha256']}:{i}".encode()).hexdigest(), 16) % rounds
        drawn += [e] if e not in drawn else []
        i += 1
    assert sorted({o["call"] for o in s5["openings"]}) == sorted(drawn)
    for e in drawn:
        c = pow(a_inst, 2 ** e, N)
        r = (1 - pow(c, -1, N)) % N
        zs = _census_words(s5["census"], Fraction(r, N), s5["turnBits"])
        assert merkle_root(zs) == s5["perCall"][e][2], e
        assert list(_counts(zs, s5["W"], s5["G"], s5["turnBits"])) == s5["perCall"][e][:2], e
        mine = [o for o in s5["openings"] if o["call"] == e]
        assert [o["leaf"] for o in mine] == _draw(f"{s5['constantsSha256']}:{e}", len(zs), 4)
        for o in mine:
            assert int(o["z"], 16) == zs[o["leaf"]] and merkle_verify(s5["perCall"][e][2], o["leaf"], zs[o["leaf"]], len(zs), o["path"])
    ws = max(s2["phaseExtra"] + s2["leafQubits"], s5["phaseExtra"] + s5["leafQubits"],
             *(f["workspaceQubits"] for f in j["families"].values()))
    assert j["workspaceQubits"] == max(0, ws - j["peakExtra"])


# --------------------------------------------------------------------------- against the frozen reference model


def _bench_choice(leaves, allowance, grid):
    if not (BENCH / "src" / "synthback" / "cma_ref.py").exists():
        pytest.skip("the independent reference model is absent; set SYNTHESIS_BENCH to cross-check")
    script = ("import json, sys\nfrom fractions import Fraction\nfrom synthback import cma_ref\n"
              "d = json.load(sys.stdin)\n"
              "c = cma_ref.step_choice([(Fraction(t), n, m) for t, n, m in d['leaves']], Fraction(d['a']),"
              " [tuple(x) for x in d['grid']])\n"
              "print(json.dumps({k: str(v) for k, v in c.items()}))\n")
    out = subprocess.run([sys.executable, "-B", "-c", script], input=json.dumps(
        {"leaves": [[str(x.tau), x.lx + x.lz, x.mult] for x in leaves], "a": str(allowance), "grid": grid}),
        capture_output=True, text=True, check=True, env={**os.environ, "PYTHONPATH": str(BENCH / "src")})
    return json.loads(out.stdout)


@pytest.mark.slow
def test_choice_matches_cma_ref(priced):
    """Three steps' choices against a frozen independent reference model, run as a separate process: Steps 2 and 4,
    and Step 5's round 0, on a grid around each optimum (the reference is scalar and slow)."""
    policy, coherent = priced
    cases = [("step2", Fraction(75, 10**5), None), ("step4", Fraction(245, 10**5), None),
             ("step5", Fraction(5, 10**6), 0)]
    for s, a, rnd in cases:
        c = leaf_census.leaf_census(policy, coherent, s)
        leaves = list(c.shared) if rnd is None else list(c.per_call[rnd])
        times = c.calls if rnd is None else 1
        grid = [(W, G) for W in range(36, 48) for G in range(11, 21)]
        f_top = max(W + G for W, G in grid) + 1
        n_mult = Counter()
        for x in leaves:
            n_mult[x.lx + x.lz] += x.mult
        totals = po._grid_totals(po._columns(po._floors(leaves, f_top), [x.mult for x in leaves], f_top,
                                             sorted({W + G for W, G in grid})), n_mult, grid)
        totals = po._sum_totals({}, totals, times)
        mine = po._choose(s, totals, a, str(a), grid)
        ref = _bench_choice([leaf_census.Leaf(x.tau, x.lx, x.lz, x.mult * times) for x in leaves], a, grid)
        assert (str(mine["W"]), str(mine["G"]), str(mine["ands"]), str(mine["units"]), str(mine["bound"])) == \
            (ref["W"], ref["G"], ref["ands"], ref["units"], ref["bound"]), s


def test_mixed_leaf_widths():
    """Each leaf's error units use its own n = lx + lz, and the leaf's live set its own lz. Production change that would
    fail this: one n for the whole step."""
    leaves = [leaf_census.Leaf(Fraction(12345, 98765), 10, 11, 3), leaf_census.Leaf(Fraction(1, 7), 11, 11, 2),
              leaf_census.Leaf(Fraction(5, 9), 11, 9, 1)]
    grid = [(40, 16)]
    n_mult = Counter({21: 3, 22: 2, 20: 1})
    t = po._grid_totals(po._columns(po._floors(leaves, 57), [x.mult for x in leaves], 57, [56]), n_mult, grid)
    _ands, nu, units = t[(40, 16)]
    assert units == 3 * Fraction(2) ** (21 - 18) + 2 * Fraction(2) ** (22 - 18) + Fraction(2) ** (20 - 18) + nu
    assert po.leaf_qubits(11, 9, 40, False) == 20 + max(19, 38)
    assert po.leaf_qubits(11, 9, 8, False) == 20 + 19


def test_two_word_columns_equal_the_exact_ones():
    """The numpy two-word digit columns equal the big-integer ones at every F of the spec grid, on random turn words
    and on the words next to every carry (all ones, powers of two, the top). Production change that would fail this: a
    lost carry between the two words."""
    import random

    rng = random.Random(9)
    fs = sorted({W + G for W, G in po.default_grid(22)})
    f_top = max(fs) + 1
    zs = [rng.getrandbits(f_top) for _ in range(3000)]
    zs += [(1 << f_top) - 1, 0, 1, 1 << 63, (1 << 64) - 1, 1 << 64, (1 << (f_top - 1)), (1 << (f_top - 1)) - 1]
    zs += [((1 << b) - 1) for b in range(1, f_top + 1)] + [(1 << b) for b in range(f_top)]
    ms = [rng.randint(1, 50) for _ in zs]
    fast, exact = po._columns(zs, ms, f_top, fs), po._columns_exact(zs, ms, f_top, fs)
    for F in fs:
        assert list(fast[F]) == list(exact[F]), F


def test_workers_do_not_import_the_callers_main(tmp_path):
    """A caller script with no `if __name__ == "__main__"` guard can run the multi-process enumeration, and gets the
    single-process answer. Production change that would fail this: workers that re-import the caller's `__main__`."""
    script = tmp_path / "caller.py"
    script.write_text(
        "import json, sys\n"
        f"sys.path.insert(0, {str(Path(__file__).resolve().parents[2])!r})\n"
        "from export_v2 import phase_overlay as po\n"
        "items = [(3 + 7 * i, 1, 11, 11, 1 + i % 3) for i in range(50)]\n"
        "N, rs = 1000003 * 999983, list(range(5, 45))\n"
        "grid = [(W, G) for W in range(32, 36) for G in range(10, 13)]\n"
        "a = po.enumerate_rounds(items, rs, N, grid, 3)\n"
        "b = po.enumerate_rounds(items, rs, N, grid, 1)\n"
        "print(json.dumps(a == b and len(a) == len(rs)))\n")
    done = subprocess.run([sys.executable, "-B", str(script)], capture_output=True, text=True, timeout=300)
    assert done.returncode == 0, done.stderr[-2000:]
    assert done.stdout.strip() == "true"


def test_k_from_one_floor_is_exact():
    """K_F from one high-precision floor equals direct round-half-up at every F, including exact halves."""
    import math
    import random

    rng = random.Random(5)
    taus = [Fraction(1, 2), Fraction(1, 8), Fraction(3, 2**40), Fraction(2**57 - 1, 2**57)]
    taus += [Fraction(rng.randrange(1, 10**15), 10**15 + 37) for _ in range(200)]
    f_top = 79
    for t in taus:
        z = (t.numerator << f_top) // t.denominator
        for F in range(40, 79):
            k = f_top - F
            assert ((z + (1 << (k - 1))) >> k) % (1 << F) == math.floor(t * (1 << F) + Fraction(1, 2)) % (1 << F)


def test_rule_fingerprint_covers_the_leaf_and_the_census():
    fp = po.rule_fingerprint()
    assert len(fp) == 64 and fp == po.rule_fingerprint()
    assert po.RULE_PHASE == "phase-step-cma-v1"
