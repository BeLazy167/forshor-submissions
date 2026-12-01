"""The HRS-PP-hybrid comparator, priced on the frozen engine: measured and coherent projections.

This module does not grant publication authority by itself, and it is NOT an epoch input (it lives in `export_v2` for
the reason `qft_overlay` does). It edits no other module: `readout_overlay.py` is a cross-repository byte pin and is
imported, never edited; `qft_overlay`'s helpers (band, merged additions, catalyst preparation, site excess) are reused.
The census it prices comes from `hybrid_census` (a bound compiled block, or the closed form for predictions).

THE PRICE (one census patch, ONE division of the pool; emission-design §4.2)
-----------------------------------------------------------------------------------------------------
Per round, `core = sum over census rows of perRound * cost(row) + ops`, every row priced by the engine's own bloqs:

  qft(w), scaled_qft(w)   split(PolicyQFT(w)); the a = -M member has the census of qft(w) (lemma 10s, census_scaledQFTLowering)
  approx_qft(w, t)        sum over the split nodes of split(PolicyPhaseProduct(min(l,t)+1, min(r,t)+1)); swaps and H Clifford
  classic_qft(w, m)       ApproxQFT's truncPlan (forshor_aqft's classic m): the cross pairs of order <= m, the same
                          direct CPhase rule as leading_qft (`aqft_overlay.classic_cost`); bound truncBound(w, m)
  leading_qft(w, t)       ApproxQFT's leadingPlan: per node min(l,t) min(r,t) direct CPhase gates, each priced as the
                          board's banded ladder prices a controlled phase (one And; +1 T at denominator 4; +1 rotation beyond)
  (c)phase_product        split(site_bloq); a balanced call is expanded through the frozen reference's balanced body at the
                          call's capacities (pools - 1, hazard H3), as the engine expands its own
  phase_gradient(n)       T3 rule, odd N: angle_i = -2^(i+1) N / 2^n (units of pi) has denominator 2^(n-1-i), so i >= n-2 is
                          Clifford, i = n-3 one T, the other n - 3 one rotation each at the run's rate
  Toffoli                 split(Toffoli()).base; H, X, CNOT Clifford

Before anything is substituted the same per-site function is applied to the REFERENCE run and must reproduce every part
of the frozen coherent census exactly (rotations, and T in the engine's float association): the like-for-like check.

  coherent  TBase' = iqft.base + R core.base,   R' = iqft.rot + R core.rot           (the reference exponent IQFT kept)
  measured  start from `readout_overlay.project` (pinned, reused): TBase' = R core.base, R' = R core.rot + (R - 1)

Then the design (QFT families) and the approximate CT patch the same census, and the pool is divided once:

  pool = rho delta (rho = 1/2), reserved = delta - pool          stepErr; the exact hybrid core adds nothing there
  b_CT = R * sum over cut work/data rows perRound * ctBound(w, t)  ctBound = min 2 (44/7 ctTail), operator norm (operator-norm unit);
                                                                   both cuts (approxCTWith_qftErrorOn, aqftSlot_qftErrorOn)
  b_cmp = R * cmpAllowance = R (4 ctBound(d+2,tW) + 2 ctBound(d+1,tD) + 4 ctBound(d+1,tA) + 2*0 + 2 ctBound(w-v,tL))
                                                                   the cut comparator members; the a = -M member 0;
                                                                   flag-carry Step 3: 2 ctBound(d+2,tW) for the wide
                                                                   term (`cmpAllowanceFlag`): b_cmp is read off the rows
  claimed = sum of the families' max_error (family TOTALS) + b_CT + b_cmp
  prep = min(pool / 10, (pool - claimed) / 2) iff a catalyst exists
  rest = pool - claimed - prep > 0, eps = rest / R' (rounded down), T = TBase' + R' ts_per_rotation_eps(eps) + prep_T(b)

With no design and no truncated transform nothing is carved, and the rate is the engine's own `ts_per_rotation(delta, R')`.

QFT FAMILIES ON THE HYBRID (by SLOT, never by width: hazard H4)
-----------------------------------------------------------------------------------------------------
  work        qft1, qft5            2 calls per round at w
  data        qft2                  2 calls per round at d + 1
  comparator  cmpWide, cmpCarry, cmpAccum, cmpLow   (4, 2, 4, 2 per round at d + 2, d + 1, d + 1, w - v; cmpWide 2 under
              the flag-carry Step 3, the flag-carry Step 3, `submitted_hybrid_step3`)
  cmpScaled   cmpLowM, the a = -M member (2 per round at w - v); exact only

`scratch` is refused for every value before any collapse; `exponent` as under the readout rule beside the measured
readout (`R:exponent-measured`). Designs are offered beside the semiclassical readout, except the `exponent` family alone,
which is offered beside the coherent readout: the coherent hybrid keeps the reference exponent IQFT (one call, width
xW), and that one site is substituted exactly as `qft_overlay` substitutes it on the reference run (band or merged
additions, its allowance in the same pool, its workspace on the exponent term of the timeline). ross_selinger/exact is "untouched" (A0). Rule R-S: a family is truncated iff
ctBound(width, t) > 0 for one of its rows; an approximate or catalytic choice on a truncated family is refused, across
families it is priced (one census, one pool). An approximate QftChoice on the comparator family is refused
(`R:cmp-approx-inside`: it would approximate the a = -M member); its a = 1 members are cut through the approximate CT
(wide/carry/accum/low) and charged b_cmp. A family
counts as cut when it carries a cutoff at all (Lean's `approxCTNotStacked`), whatever its bound.

THE CATALYTIC COMPARATOR
-----------------------------------------------------------------------------------------------------
cat/exact on `comparator`: the a = 1 members become the board's exact merged QFT (`qft_overlay.merged_plan(w, w - 1)`:
w(w - 1) Ands, workspace 2(w - 1)); the shared gradient is b = max(k + 1) = w - v (cmpLow). The a = -M member takes one of
the four offered routes, named by `submitted_scaled_catalytic_route` (absent = A):

  A      MulOddConst(n, -M mod 2^n) then the merged exact QFT: (n-1)(n-2)/2 + n(n-1) Ands (the multiplier at its N-free
         bound, every constant nonzero), workspace max(2n - 3, 2(n - 1))
  B-Y    the faithful CT recursion with the board's `LeafY` at every node: sum over the split nodes of
         `leaf.leaf_cost_class(floor(m/2)+1, ceil(m/2)+1, b=n, "dyadic", m, False, route="Y")`, workspace 3n + 1
  B-ext  the recursion, the right half zero-extended and multiplied in place: per node 2 sum_{i<r} ctrl_add_const_ands(m-1-i)
         + sum_{i<l} ctrl_add_ands(m-i, m-i), workspace l + 2m - 1 at the top node
  B-pp   one doubly-controlled constant kick per partial product: per node sum_{i<l,k<r} (1 + ctrl_add_const_ands(m-i-k)),
         workspace 2m

All four are exact on the shared b = n gradient: 0 rotations, ledger term 0; T = 4 per And. A route other than A without a
catalytic comparator family is refused (`R:cmp-route-without-catalytic`, Lean's `scaledRouteNeedsCatalytic`).

The intake's entry is `bind_compiled_hybrid(policy, printed, verifier_pin=VERIFIER_PIN, lean_source=bytes, selection=…)`
(`intake_v2.bind_comparator`); it binds the census and admits the compiled design and route.

selectiveKick: hooks only (`hybrid_census.selective_kick_inventory`); a request is refused as not priced yet.

FAIL CLOSED. Every refusal is a `ComparatorRefused` (a `qft_overlay.QftOverlayRefused`, so a `ValueError`) whose message
starts with its class, e.g. `R:cmp-scratch-family: ...`.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from typing import Any, Dict, Optional, Tuple

from . import engine, epoch, hybrid_census as hc, qft_overlay, readout_overlay
from .canon import epoch_of
from .mapping import DELTA_VALUES, DESIGN_DELTA

EPOCH = "ab1f8887b1b50e56"
RULE = "hrs-pp-hybrid-v1"
MODES = {"measured": "hrs-pp-hybrid-measured", "coherent": "hrs-pp-hybrid-coherent"}
SCALED_ROUTES = ("A", "B-Y", "B-ext", "B-pp")
DESIGN_FAMILIES = ("data", "work", "comparator")
PI_UP_RATIONAL = Fraction(44, 7)                 # 2 pi < 44/7: the factor ctBound uses
CENSUS_TRUST = ("census from the hybrid block, walked and checked equal to the closed form hybridRows(d, w, 0) "
                "(forshor-hrs-hybrid census theorem, kernel-checked at d = 2048); per-site prices are the engine's "
                "(PolicyQFT, PolicyPhaseProduct, the balanced body), checked against the frozen reference census")


#: The verifier pin the intake passes to `bind_compiled_hybrid` (`intake_v2.bind_comparator`). It is the readout rule's:
#: the measured hybrid binds the reference round with `readout_overlay.bind_compiled_readout` first.
VERIFIER_PIN = readout_overlay.VERIFIER_PIN


class ComparatorRefused(qft_overlay.QftOverlayRefused):
    """A hybrid request this overlay will not price; `cls` is its refusal class."""

    @property
    def cls(self) -> str:
        return str(self).split(": ", 1)[0]


def refuse(cls: str, why: str):
    raise ComparatorRefused(f"{cls}: {why}")


def need(condition, cls: str, why: str) -> None:
    if not condition:
        refuse(cls, why)


def rule_fingerprint():
    return sha256(Path(__file__).read_bytes()).hexdigest()


def component_rules():
    return {"readout": readout_overlay.rule_fingerprint(), "qft": qft_overlay.rule_fingerprint(),
            "census": sha256(Path(hc.__file__).read_bytes()).hexdigest()}


def _fa():
    return engine.load().fullalg


# ============================================================================ CT error (Lean's ctTail, operator-norm unit)
def _high_part(w: int, u: int, x: int) -> int:
    return (x >> (w - u)) << (w - u)


def phase_residual(a: int, b: int, u: int, v: int) -> Fraction:
    """`phaseResidual a b u v` (CooleyTukey.lean): the largest turn the truncated twiddle drops at a node of halves a, b."""
    full = ((1 << a) - 1) * ((1 << b) - 1)
    kept = _high_part(a, u, (1 << a) - 1) * _high_part(b, v, (1 << b) - 1)
    return Fraction(full - kept, 1 << (a + b))


@lru_cache(maxsize=None)
def ct_tail(n: int, t: int) -> Fraction:
    """`ctTail n t` (CooleyTukey.lean:69), written as Lean writes it."""
    if n < 2:
        return Fraction(0)
    l, r = n // 2, n - n // 2
    return ct_tail(r, t) + phase_residual(l, r, min(l, t), min(r, t)) + ct_tail(l, t)


def ct_bound(n: int, t: Optional[int]) -> Fraction:
    """`ctBound n t = min 2 (44/7 ctTail n t)`, operator norm per call; t = None is the exact CT (0)."""
    return Fraction(0) if t is None else min(Fraction(2), PI_UP_RATIONAL * ct_tail(int(n), int(t)))


CUT_TEMPLATES = ("approx_qft", "leading_qft", "classic_qft")


def row_cut(row) -> bool:
    """A row of a cut slot (truncated `approx_qft`, leading-bit `leading_qft` or the driver's `classic_qft`)."""
    return row["template"] in CUT_TEMPLATES


def row_bound(row) -> Fraction:
    """A cut row's operator-norm bound per call: `ctBound(w, t)` for the CT cuts, `truncBound(w, m)` for `classic_qft`
    (Lean `classicSlot_qftErrorOn`, forshor_aqft's `FourierChoice.bound`)."""
    if row["template"] == "classic_qft":
        from . import aqft_overlay
        return aqft_overlay.trunc_bound(int(row["xw"]), int(row["t"]))
    return ct_bound(row["xw"], row["t"])


def row_truncated(row) -> bool:
    """A CT-cut row whose bound is positive (t < ceil(w/2)); at t >= ceil(w/2) both cuts are the exact transform (15c,
    `leadingPlan_full`). `classic_qft` has no leading-bit residual floor and is not counted here."""
    return row["template"] in ("approx_qft", "leading_qft") and ct_bound(row["xw"], row["t"]) > 0


def ct_allowance(rows) -> Fraction:
    """Per round: sum over the cut rows of perRound * ctBound(width, t) (= ctBound(w,t1) + 2 ctBound(d+1,t2) +
    ctBound(w,t5) on the emitted census). Both cuts carry ctBound: the truncated CT by `approxCTWith_qftErrorOn`, the
    leading-bit plan by `aqftSlot_qftErrorOn` (ProviderInstances.lean:631, `QFTErrorOn … (ctBound (regSize r) t)`; per
    node `leadingMiddle_error`, 44/7 phaseResidual). Re-derived from the census rows, never from a printed number."""
    return sum((r["perRound"] * row_bound(r) for r in rows if row_cut(r) and not r["slot"].startswith("cmp")),
               Fraction(0))


def cmp_allowance(rows) -> Fraction:
    """Per round, the comparator's share (`cmpAllowance`, integration/ComparatorApproxCore.lean:265):
    4 ctBound(d+2, tW) + 2 ctBound(d+1, tD) + 4 ctBound(d+1, tA) + 2 * 0 + 2 ctBound(w-v, tL), the a = -M member exact.
    Re-derived from the census rows of the cut members (`cmpAllowance_2347`: <= 2^-73 at 85, with the work/data terms)."""
    return sum((r["perRound"] * ct_bound(r["xw"], r["t"]) for r in rows if row_cut(r) and r["slot"].startswith("cmp")),
               Fraction(0))


def ct_floor(rows) -> Fraction:
    """S6 floor, per round: 44/7 times the top node's residual of every truncated row (a per-call or pi-less producer
    falls below it)."""
    out = Fraction(0)
    for r in rows:
        if row_truncated(r):
            n, t = int(r["xw"]), int(r["t"])
            l, rr = n // 2, n - n // 2
            out += r["perRound"] * min(Fraction(2), PI_UP_RATIONAL * phase_residual(l, rr, min(l, t), min(rr, t)))
    return out


# ============================================================================ per-site prices (engine bloqs)
@lru_cache(maxsize=None)
def _split(lp, site: Tuple, negate: str) -> Tuple[int, int]:
    fa = _fa()
    c = fa.cc.split(fa.pr.site_bloq(lp, site, fa.HEADLINE.with_(negate=negate)))
    return int(c.base), int(c.rot)


@lru_cache(maxsize=None)
def _approx_split(lp, n: int, t: int, negate: str) -> Tuple[int, int]:
    base = rot = 0
    for (a, b), k in hc.twiddles(n, t).items():
        tb, tr = _split(lp, ("phase_product", a, b), negate)
        base, rot = base + k * tb, rot + k * tr
    return base, rot


def _pairs_at(a: int, b: int, s: int) -> int:
    """#{(i, j) : i < a, j < b, i + j = s}."""
    if s < 0 or s > a + b - 2:
        return 0
    return min(s, a - 1, b - 1, a + b - 2 - s) + 1


@lru_cache(maxsize=None)
def leading_cost(n: int, t: int) -> Tuple[int, int]:
    """(T_base, rotations) of `leading_qft(n, t)` (ApproxQFT's `leadingPlan`): per split node of size m = l + r it
    applies `CPhase(left[l-a+i], right[r-b+j], 2 * 2^((l-a+i)+(r-b+j)) / 2^m)` (pi units) for i < a = min(l, t),
    j < b = min(r, t); no policy product. The phase of pair (i, j) has reduced denominator 2^d, d = a + b - 1 - (i + j) >= 1.
    A controlled phase is priced as the board's banded ladder prices one (`qft_overlay.band_census`, `ReferenceQFT`): one
    And (4 T), plus 1 T at d = 2, plus one rotation at d >= 3 (d = 1 is a controlled S: the And alone)."""
    base = rot = 0
    for m, k in node_sizes(n).items():
        l, r = m // 2, m - m // 2
        a, b = min(l, t), min(r, t)
        d1, d2 = _pairs_at(a, b, a + b - 2), _pairs_at(a, b, a + b - 3)
        base += k * (4 * a * b + d2)
        rot += k * (a * b - d1 - d2)
    return base, rot


def toffoli_t() -> int:
    from qualtran.bloqs.basic_gates import Toffoli
    return int(_fa().cc.split(Toffoli()).base)


def gradient_classes(n: int) -> Dict[str, int]:
    """T3 for odd N: phase i has angle -2^(i+1) N / 2^n (pi units), reduced denominator 2^(n-1-i)."""
    out = {"clifford": 0, "t": 0, "rotation": 0}
    for i in range(int(n)):
        e = n - 1 - i
        out["clifford" if e <= 1 else ("t" if e == 2 else "rotation")] += 1
    return out


def row_cost(lp, row, negate: str) -> Tuple[int, int]:
    """(T_base, rotations) of ONE call of a census row."""
    tmpl, a, b = row["template"], int(row["xw"]), int(row["zw"])
    if tmpl in ("qft", "scaled_qft"):
        return _split(lp, ("qft", a, 0), negate)
    if tmpl == "approx_qft":
        return _approx_split(lp, a, int(row["t"]), negate)
    if tmpl == "leading_qft":
        return leading_cost(a, int(row["t"]))
    if tmpl == "classic_qft":
        from . import aqft_overlay
        return aqft_overlay.classic_cost(a, int(row["t"]))
    if tmpl in ("phase_product", "cphase_product"):
        return _split(lp, (tmpl, a, b), negate)
    if tmpl in hc.BALANCED:
        base = rot = 0
        for (name, x, z), m in hc.expand_balanced(lp, (tmpl, a, b, *row["caps"])):
            sb, sr = _split(lp, (name, x, z), negate)
            base, rot = base + m * sb, rot + m * sr
        return base, rot
    refuse("R:hybrid-census", f"no price rule for template {tmpl!r}")


def core_cost(lp, bound: hc.Bound, negate: str) -> Dict[str, Any]:
    """One controlled multiplication: per-row costs, the skeleton, and the total (T_base, rotations)."""
    base = rot = 0
    rows = []
    for r in bound.rows:
        b1, r1 = row_cost(lp, r, negate)
        rows.append({**r, "TBase": b1, "rotations": r1})
        base, rot = base + r["perRound"] * b1, rot + r["perRound"] * r1
    ops = bound.ops
    tof = ops["Toffoli"] * toffoli_t()
    g_t = g_rot = 0
    for g in ops["phase_gradient"]:
        cls = gradient_classes(g["n"])
        g_t += g["calls"] * cls["t"]
        g_rot += g["calls"] * cls["rotation"]
    return {"rows": rows, "TBase": base + tof + g_t, "rotations": rot + g_rot, "toffoliT": tof,
            "gradientT": g_t, "gradientRotations": g_rot}


def check_reference_parts(lp, coherent) -> int:
    """Like-for-like: the per-site function applied to the reference run reproduces every frozen part exactly. Returns the
    number of parts checked."""
    fa = _fa()
    c = fa.core(fa.HERO_N)
    tpr = coherent["T_per_rotation"]
    parts = [p for p in coherent["parts"] if p["site"] != "own"]
    need(len(parts) == len(c.raw_sites), "R:reference", "the coherent parts are not the reference core's calls")
    for p, (site, k) in zip(parts, c.raw_sites):
        name = site[0]
        need((p["site"], p["xw"], p["count"]) == (name, site[1], k), "R:reference",
             f"coherent part {p['part']!r} is not the reference call {site}")
        total = fa.cc.ZERO
        for sub, m in fa.pr.expand_sites(lp, ((site, 1),), c.balanced_doc, c.widths):
            sb, sr = _split(lp, sub, coherent["negate"])
            total = total + fa.cc.TCost(sb, sr).scale(m)
        total = total.scale(k)
        need(int(p["rotations"]) == total.rot and p["T"] == total.base + total.rot * tpr, "R:reference",
             f"the per-site prices do not reproduce the frozen part {p['part']!r}; the hybrid is not priced on a census "
             f"pricer that cannot reproduce the reference")
    return len(parts)


# ============================================================================ the a = -M member under a catalytic comparator
def node_sizes(n: int) -> Dict[int, int]:
    """The split nodes (size >= 2) of the CT recursion on n qubits, with multiplicity."""
    out, todo = {}, {int(n): 1}
    while todo:
        m = max(todo)
        k = todo.pop(m)
        if m < 2:
            continue
        out[m] = out.get(m, 0) + k
        for h in (m // 2, m - m // 2):
            todo[h] = todo.get(h, 0) + k
    return out


def _cat():
    engine.load()
    from l2q_full.catalysis import catalyst, leaf
    return catalyst, leaf


@lru_cache(maxsize=None)
def scaled_route_cost(n: int, route: str) -> Dict[str, Any]:
    """{ands, workspace, b, realization} of ONE a = -M transform on n qubits under the catalytic comparator."""
    cat, leaf = _cat()
    n = int(n)
    nodes = node_sizes(n)
    if route == "A":
        mul = sum(cat.ctrl_add_const_ands(L, 1) for L in range(1, n))
        merged = qft_overlay.merged_plan(n, n - 1)["ands"]
        return {"ands": mul + merged, "multiplierAnds": mul, "mergedAnds": merged, "workspace": max(2 * n - 3, 2 * (n - 1)),
                "b": n, "realization": "MulOddConst(n, -M mod 2^n) then the merged exact QFT on the shared gradient; the "
                                       "multiplier at its N-free bound; exact on b = n"}
    if route == "B-Y":
        ands = 0
        for m, k in nodes.items():
            c = leaf.leaf_cost_class(m // 2 + 1, m - m // 2 + 1, n, "dyadic", m, False, route="Y")
            need(c.route == "Y" and c.err_op == 0.0, "R:cmp-scaled-route", f"LeafY at node {m} is not exact")
            ands += k * c.ands
        need(leaf._y_acc(n // 2 + 1, n - n // 2 + 1, n, n) == n, "R:cmp-scaled-route", "LeafY accumulator is not m wide")
        return {"ands": ands, "workspace": 3 * n + 1, "b": n,
                "realization": "the CT recursion, each cross phase the board's LeafY (signed operands zero-extended by one "
                               "qubit each), dyadic of resolution m <= b: exact"}
    if route == "B-ext":
        ands = 0
        for m, k in nodes.items():
            l, r = m // 2, m - m // 2
            mul = 2 * sum(cat.ctrl_add_const_ands(m - 1 - i, 1) for i in range(r))
            rows = sum(cat.ctrl_add_ands(m - i, m - i, False) for i in range(l))
            ands += k * (mul + rows)
        return {"ands": ands, "workspace": n // 2 + 2 * n - 1, "b": n,
                "realization": "the CT recursion, the right half zero-extended to m bits and multiplied in place by a "
                               "(route A's multiplier steps, done and undone), then unscaled merged rows into the gradient"}
    if route == "B-pp":
        ands = 0
        for m, k in nodes.items():
            l, r = m // 2, m - m // 2
            # sum_{i<l, j<r} (1 + ctrl_add_const_ands(m - i - j, odd)) = sum (m - i - j), every L = m - i - j >= 2
            ands += k * (l * r * m - r * l * (l - 1) // 2 - l * r * (r - 1) // 2)
        return {"ands": ands, "workspace": 2 * n, "b": n,
                "realization": "the CT recursion, one doubly-controlled constant kick per partial product (And, then "
                               "CtrlAddConstIntoCatalyst(m - i - k, a mod 2^(m-i-k))): exact, cubic"}
    refuse("R:cmp-scaled-route", f"route {route!r} for the a = -M member is not one of {list(SCALED_ROUTES)}")


# ============================================================================ the design
def _value(family: str, value) -> Tuple[str, str, Optional[str]]:
    """One family's choice in the compiled form, by `qft_overlay.parse_design`'s own value rules."""
    try:
        plan = qft_overlay.parse_design({"data": value})
    except qft_overlay.QftOverlayRefused as error:
        refuse("R:qft-design", str(error).replace("'data'", repr(family)))
    return plan.get("data")


def check_design(design, readout: str, bound: hc.Bound, scaled_route: Optional[str] = None) -> Dict[str, Any]:
    """Admit a full-run design beside the hybrid. Returns {'verdict': 'A'|'A0', 'plan': {family: (backend, target,
    max_error)}, 'nativeMembers': []} or raises `ComparatorRefused`. scratch and exponent are refused BEFORE any collapse."""
    design = {} if design is None else design
    need(hasattr(design, "keys") and hasattr(design, "__getitem__"), "R:qft-design",
         f"a QFT design must be a mapping of families; got {type(design).__name__}")
    from .phase_overlay import STEPS as PHASE_STEPS, is_catalytic_step
    steps = sorted(k for k, v in design.items() if k in PHASE_STEPS and is_catalytic_step(v))
    need(not steps, "R:cmp-catalytic-step",
         f"the phase-product step(s) {steps}: a catalytic step is priced on the reference multiplier's Step 1/2/4/5 "
         "products, and the hybrid builds its own (Lean's `Shor.OptIn.comparatorCatalyticStep`)")
    if "scratch" in design:
        refuse("R:cmp-scratch-family", f"QFT family 'scratch' ({design['scratch']!r}): the hybrid has no scratch "
                                       f"register, so every value is refused, ross_selinger/exact included")
    if "exponent" in design:
        if readout == "measured":
            try:
                from . import readout_qft_overlay
                readout_qft_overlay.check_design_under_readout({"exponent": design["exponent"]})
            except qft_overlay.QftOverlayRefused as error:
                refuse("R:exponent-measured", str(error))
        need(all(v is None for k, v in design.items() if k != "exponent"), "R:semiclassical",
             "a full-run design is offered beside the semiclassical readout only; beside the coherent readout the exponent "
             "QFT family alone is offered")
    named = {k: v for k, v in design.items() if v is not None and k != "exponent"}
    if named and readout != "measured":
        refuse("R:semiclassical", "a full-run design is offered beside the semiclassical readout only")
    rest = {k: v for k, v in design.items() if k != "comparator"}
    try:
        plan = qft_overlay.parse_design(rest)
    except qft_overlay.QftOverlayRefused as error:
        refuse("R:qft-design", str(error))
    cmp = _value("comparator", design["comparator"]) if design.get("comparator") is not None else None
    for f, (_b, target, max_error) in list(plan.items()) + ([("comparator", cmp)] if cmp else []):
        if target == "approximate":
            try:
                qft_overlay.allowance_of(f, max_error)
            except qft_overlay.QftOverlayRefused as error:
                refuse("R:qft-design", str(error))
    live = {f: v for f, v in plan.items() if v[:2] != ("ross_selinger", "exact")}
    if cmp is not None and cmp[:2] != ("ross_selinger", "exact"):
        need(cmp[1] == "exact", "R:cmp-approx-inside",
             f"QFT family 'comparator' ({design['comparator']!r}): an approximate QftChoice on the comparator family applies "
             f"to every member, the a = -M transform included, which is exact only (Lean's comparatorFamilyExact); the a = 1 "
             f"members are approximated through submitted_hybrid_approx_ct instead")
        need(cmp[0] == "catalytic", "R:qft-design", f"QFT family 'comparator': {cmp!r}")
        live["comparator"] = cmp
    for f in ("data", "work", "comparator"):
        if f in live and any(row_cut(r) for r in hc.family_rows(bound.rows, f)):
            refuse("R:cmp-approx-stacked",
                   f"QFT family {f!r} ({design[f]!r}) on a family the hybrid's approximate CT already cuts (Lean's "
                   f"approxCTNotStacked): stacking is priced across families and refused within one")
    route = hc.DEFAULT_SCALED_ROUTE if scaled_route is None else scaled_route
    need(route in SCALED_ROUTES, "R:cmp-scaled-route",
         f"route {route!r} for the a = -M member is not one of {list(SCALED_ROUTES)}")
    if "comparator" not in live:
        need(route == hc.DEFAULT_SCALED_ROUTE, "R:cmp-route-without-catalytic",
             f"route {route} builds the a = -M member under a catalytic comparator family, and the design has none "
             f"(Lean's scaledRouteNeedsCatalytic)")
    scaled_route = route
    if live:
        try:
            qft_overlay.check_budget({f: v for f, v in live.items()})
        except qft_overlay.QftOverlayRefused as error:
            refuse("R:budget", str(error))
    return {"verdict": "A" if live else "A0", "plan": live, "nativeMembers": [], "scaledRoute": scaled_route}


def _delta(delta) -> Tuple[str, Fraction]:
    keys = [k for k, v in DELTA_VALUES.items() if v == delta]
    need(len(keys) == 1, "R:delta", f"delta {delta!r} is not one of the boards' deltas")
    return keys[0], Fraction(keys[0])


def _apply_design(lp, bound, costs, admitted, negate, iqft=None) -> Dict[str, Any]:
    """The design's census patch. Returns base/rotation deltas, family entries, error bounds, catalyst width and the
    per-slot workspace replacing each designed slot's timeline term.

    `iqft` is the coherent run's exponent IQFT `(T_base, rotations)` (one call at width xW; None on the measured run, which
    has none): the `exponent` family's one member, slot `exponent`, priced as every other member is."""
    fa = _fa()
    R = bound.rounds
    by_slot = {}
    for r in costs["rows"]:
        by_slot.setdefault(r["slot"], []).append(r)
    d_base = d_rot = 0
    families, bounds, workspace, b_needed, claimed = {}, {}, {}, 0, Fraction(0)
    for family, (backend, target, max_error) in sorted(admitted["plan"].items()):
        if family == "exponent":
            need(iqft is not None and bound.readout == "coherent", "R:exponent-measured",
                 "the exponent QFT family names the coherent run's exponent IQFT, which the measured readout removes")
            # One call per run (not per round): perRound 1 and R = 1 below make count = calls = 1.
            rows = [{"slot": "exponent", "xw": bound.xW, "perRound": 1, "TBase": int(iqft[0]), "rotations": int(iqft[1])}]
        else:
            rows = [r for r in costs["rows"] if r["slot"] in hc.QFT_FAMILY_SLOTS[family]]
        per = 1 if family == "exponent" else R
        calls = per * sum(r["perRound"] for r in rows)
        allowance = qft_overlay.allowance_of(family, max_error) if target == "approximate" else Fraction(0)
        widths = sorted({int(r["xw"]) for r in rows})
        entry = {"backend": backend, "target": target, "maxError": max_error, "allowance": str(allowance),
                 "calls": calls, "members": [], "nativeMembers": []}
        error = Fraction(0)
        if target == "approximate":
            need(len(widths) == 1, "R:qft-design", f"family {family!r} has members of widths {widths}")
        for r in rows:
            w, count = int(r["xw"]), per * r["perRound"]
            depth = qft_overlay.band_depth(w, calls, allowance)
            k = depth - 1
            need(k >= 1, "R:qft-design", f"QFT family {family!r}: max_error {max_error!r} admits a band of depth {depth}")
            member = {"slot": r["slot"], "width": w, "count": count, "kMax": k,
                      "exactTBase": r["TBase"], "exactRotations": r["rotations"]}
            if backend == "ross_selinger":
                bb, br = qft_overlay.band_census(w, k)
                from l2q_full.bloqs.qft import ReferenceQFT
                eb = fa.cc.split(ReferenceQFT(w, k_max=k))
                need(int(eb.base) == bb and int(eb.rot) <= br, "R:qft-design",
                     f"ReferenceQFT({w}, k_max={k}) splits as ({eb.base}, {eb.rot}), not covered by ({bb}, {br})")
                d_base += (bb - r["TBase"]) * count
                d_rot += (br - r["rotations"]) * count
                workspace[r["slot"]] = None
                member.update(construction="banded", bandedTBase=bb, bandedRotations=br)
            else:
                p = qft_overlay.merged_plan(w, k)
                d_base += (4 * p["ands"] - r["TBase"]) * count
                d_rot -= r["rotations"] * count
                b_needed = max(b_needed, k + 1)
                workspace[r["slot"]] = p["workspace"]
                member.update(construction="bandedMerged" if k < w - 1 else "merged", mergedAnds=p["ands"],
                              mergedTBase=4 * p["ands"], workspaceQubits=p["workspace"])
            error = max(error, qft_overlay.band_error(w, calls, depth))
            entry["members"].append(member)
        if family == "comparator":
            route = admitted["scaledRoute"]
            for r in by_slot.get("cmpLowM", []):
                n, count = int(r["xw"]), R * r["perRound"]
                c = scaled_route_cost(n, route)
                d_base += (4 * c["ands"] - r["TBase"]) * count
                d_rot -= r["rotations"] * count
                b_needed = max(b_needed, c["b"])
                workspace["cmpLowM"] = c["workspace"]
                entry["members"].append({"slot": "cmpLowM", "width": n, "count": count, "a": "-M", "route": route,
                                         "ands": c["ands"], "TBaseCall": 4 * c["ands"], "workspaceQubits": c["workspace"],
                                         "b": c["b"], "exactTBase": r["TBase"], "exactRotations": r["rotations"],
                                         "realization": c["realization"], "errorBound": 0.0})
        need(error <= allowance, "R:qft-design", f"family {family!r}: bound {float(error)!r} exceeds {max_error!r}")
        entry["errorBound"] = qft_overlay._upper_float(error)
        bounds[family] = error
        claimed += allowance
        families[family] = entry
    return {"dBase": d_base, "dRot": d_rot, "families": families, "bounds": bounds, "workspace": workspace,
            "b": b_needed, "claimed": claimed}


# ============================================================================ the ledger
def ledger(delta: float, rotations: int, *, families: Fraction, bounds: Dict[str, Fraction], b_ct: Fraction,
           catalytic: bool, designed: bool, b_cmp: Fraction = Fraction(0)) -> Dict[str, Any]:
    """S1: delta = reserved + pool, pool = rho delta; the reserved half holds stepErr (the exact hybrid core adds nothing
    there). The pool pays the families' allowances (family totals), the CT term b_CT, the comparator term b_cmp, the
    gradient preparation and R' eps. With nothing designed and no truncated transform the division is the engine's own."""
    fa = _fa()
    _key, exact = _delta(delta)
    pool = Fraction(fa.sc.ROTATION_FRACTION) * exact
    reserved = exact - pool
    identity = not designed and b_ct == 0 and b_cmp == 0
    claimed = families + b_ct + b_cmp
    prep = Fraction(0)
    if identity:
        rate, eps, rest = fa.sc.ts_per_rotation(delta, rotations), fa.sc.rotation_eps(delta, rotations), pool
    else:
        if catalytic:
            prep = min(pool / 10, (pool - claimed) / 2)
        rest = pool - claimed - prep
        need(rest > 0, "R:budget", f"the allowances {float(claimed)!r} leave no synthesis budget out of the pool "
                                   f"{float(pool)!r}")
        eps = qft_overlay._lower_float(rest / rotations)
        rate = fa.sc.ts_per_rotation_eps(eps)
    total = sum(bounds.values(), Fraction(0)) + b_ct + b_cmp + prep + rotations * Fraction(eps)
    # The identity path is the engine's own float division (eps = pool / R' to the nearest float), as on every default
    # panel; everywhere else eps is rounded down and the ledger must close inside the pool (S2-S4).
    need(identity or total <= pool, "R:ledger", f"the error ledger {float(total)!r} exceeds the pool {float(pool)!r}")
    need(reserved + pool == exact, "R:ledger", "S1: reserved + pool is not delta")
    return {"identity": identity, "rate": rate, "eps": eps, "prep": prep, "rest": rest, "reserved": reserved,
            "pool": pool, "total": total}


# ============================================================================ the projection
def _check_coherent(fa, coherent) -> None:
    need(epoch_of(epoch.model_of()) == EPOCH, "R:epoch",
         f"the hybrid rule is qualified against engine model {EPOCH} only; this tree's model is "
         f"{epoch_of(epoch.model_of())}")
    need(coherent["n"] == fa.HERO_N and coherent["width_rule"] == "exact" and coherent["negate"] == fa.HEADLINE.negate
         and coherent["delta"] in DELTA_VALUES.values(), "R:reference", "the hybrid rule needs the current exact "
                                                                       "reference price")
    need("parts" in coherent and coherent["parts"], "R:reference", "the hybrid rule needs the per-part census (detail=True)")


def _lp(policy):
    return hc.board_lp(policy)


def project(policy, coherent, bound: hc.Bound, *, design=None, scaled_route=None, selective_kick=None) -> Dict[str, Any]:
    """Price the hybrid run (`bound.readout`: measured or coherent) from the frozen coherent result `coherent` of the same
    policy (`fullalg.price_full(policy, 2048, delta, detail=True)`). One census, one division."""
    fa = _fa()
    _check_coherent(fa, coherent)
    if selective_kick is not None:
        refuse("R:cmp-selective-kick", "selectiveKick is not priced yet: it is sequenced after the phase-step catalysis "
                                       "(CMA) plumbing; its rows are enumerated (selective_kick_inventory) but not "
                                       "priced")
    lp = _lp(policy)
    negate = coherent["negate"]
    widths = coherent["widths"]
    need((widths["yW"], widths["workW"], widths["xW"]) == (bound.d, bound.w, bound.xW) and bound.rounds == bound.xW,
         "R:hybrid-convention", "the bound census is not at the reference run's widths")
    delta_key, delta = _delta(coherent["delta"])
    if bound.selected:
        need(design is None and scaled_route is None, "R:hybrid-selection",
             "a census bound from a compiled export carries its own design and route; they are not overridden")
        design, scaled_route = bound.design, bound.scaled_route
    admitted = check_design(design, bound.readout, bound, scaled_route)
    if admitted["plan"]:
        need(delta_key == DESIGN_DELTA, "R:design-delta",
             f"a full-run design is qualified at delta {DESIGN_DELTA} only, not {delta_key}")
    checked = check_reference_parts(lp, coherent)
    R = bound.rounds
    costs = core_cost(lp, bound, negate)
    iq = fa.cc.split(fa.pr.PolicyQFT(lp, R, fa.HEADLINE.with_(negate=negate)))
    measured = None
    if bound.readout == "measured":
        measured = readout_overlay.project(policy, coherent) if not isinstance(policy, fa.lpol.PhasePolicy) else None
        if measured is not None:
            ff = int(measured["rotations"]) - (int(coherent["rotations"]) - int(measured["iqftRotations"]))
            need(int(measured["rounds"]) == R and ff == R - 1 and int(measured["iqftTBase"]) == int(iq.base),
                 "R:reference", "the readout's census patch is not the reference's")
        base, rotations = R * costs["TBase"], R * costs["rotations"] + (R - 1)
    else:
        iqfts = [p for p in coherent["parts"] if p["site"] == "qft" and p["xw"] == R and p["count"] == 1]
        need(len(iqfts) == 1 and iqfts[0]["rotations"] == iq.rot, "R:reference", "the coherent reference needs one "
                                                                                 "exponent IQFT")
        base, rotations = int(iq.base) + R * costs["TBase"], int(iq.rot) + R * costs["rotations"]

    patch = _apply_design(lp, bound, costs, admitted, negate,
                          iqft=None if bound.readout == "measured" else (int(iq.base), int(iq.rot)))
    base += patch["dBase"]
    rotations += patch["dRot"]
    need(base >= 0 and rotations >= 1, "R:hybrid-census", f"invalid census ({base}, {rotations})")

    b_ct = R * ct_allowance(bound.rows)
    b_cmp = R * cmp_allowance(bound.rows)
    floor = R * ct_floor(bound.rows)
    need(b_ct + b_cmp >= floor, "R:ledger", "the CT charges fall below their formula-free floor (S6)")
    L = ledger(coherent["delta"], rotations, families=patch["claimed"], bounds=patch["bounds"], b_ct=b_ct, b_cmp=b_cmp,
               catalytic=bool(patch["b"]), designed=bool(admitted["plan"]))
    identity, rate, eps, prep, rest = L["identity"], L["rate"], L["eps"], L["prep"], L["rest"]
    reserved, pool, ledger_total = L["reserved"], L["pool"], L["total"]
    catalyst, prep_t = None, 0.0
    if patch["b"]:
        cs, _ = qft_overlay._catalysis()
        b = patch["b"]
        need(b >= qft_overlay.B_MIN and 0 < prep / (b - 3) < 1, "R:catalyst", f"a catalyst of {b} qubits")
        prep_t = float(cs.catalyst_prep_T(b, float(prep)))
        catalyst = {"backend": "catalytic", "families": sorted(patch["families"]), "b": b, "registerQubits": b,
                    "prepBudget": str(prep), "prepRotations": b - 3, "prepT": prep_t, "T": prep_t,
                    "bRule": "b = max over the catalytic members of k_max + 1; the a = -M member contributes n = w - v"}
    T = base + rotations * rate + prep_t

    terms = dict(bound.terms)
    peak_extra = bound.peak_extra
    excess = 0
    # The sequential sites the designed workspace is compared against. On the coherent run the exponent IQFT is one of
    # them (`exponentQftPeak`, part of `peakExtra`), so its term is included there: beside the coherent readout the only
    # designed family is `exponent`, and the excess is then measured from the coherent run's own peak extra.
    sites = dict(terms)
    if bound.readout == "coherent":
        sites["exponent"] = int(bound.exponent_qft_peak)
    if patch["workspace"]:
        excess = qft_overlay.site_excess(sites, max(sites.values()), patch["workspace"],
                                         lambda c, m: need(c, "R:qubits", m))
    b_q = catalyst["b"] if catalyst else 0
    qubits = bound.base + peak_extra + excess + b_q
    new_terms = dict(terms)
    designed_exponent = None
    for slot, ws in patch["workspace"].items():
        if slot == "exponent":
            designed_exponent = max(sites[slot], 1) if ws is None else ws
            continue
        new_terms[slot] = max(terms[slot], 1) if ws is None else ws
    layout = {"registers": dict(bound.static["registers"]), "total": bound.static["total"] + b_q + excess,
              "staticTotal": bound.static["total"], "rule": bound.static["rule"]}
    if b_q:
        layout["registers"]["catalyst"] = b_q
    out = {
        "mode": MODES[bound.readout], "pricingRule": RULE, "ruleSha256": rule_fingerprint(),
        "componentRules": component_rules(), "epoch": EPOCH, "delta": delta_key,
        "T": T, "TBase": int(base), "rotations": int(rotations), "tPerRotation": rate, "eps": eps,
        "core": {"TBase": costs["TBase"], "rotations": costs["rotations"], "toffoliT": costs["toffoliT"],
                 "gradientT": costs["gradientT"], "gradientRotations": costs["gradientRotations"]},
        "census": costs["rows"], "ops": bound.ops, "provider": bound.provider, "approxCT": bound.cutoffs.to_json(),
        "timeline": {"base": bound.base, "terms": terms, "designedTerms": new_terms, "peakExtra": peak_extra,
                     "exponentQftPeak": bound.exponent_qft_peak,
                     **({"designedExponentQftPeak": designed_exponent} if designed_exponent is not None else {})},
        "qubits": qubits, "workspaceQubits": excess, "catalystQubits": b_q, "layout": layout,
        "families": patch["families"], "nativeMembers": admitted["nativeMembers"], "verdict": admitted["verdict"],
        "scaledRoute": admitted["scaledRoute"], "design": design,
        "catalyst": catalyst, "identity": identity, "referencePartsChecked": checked,
        "budget": {"delta": delta_key, "reserved": str(reserved), "pool": str(pool), "allowances": str(patch["claimed"]),
                   "prepBudget": str(prep), "synthesisBudget": str(rest),
                   "ledger": {"hybridCT": str(b_ct), "hybridCTFloor": str(floor), "comparator": str(b_cmp),
                              "qftFamilies": {f: str(v) for f, v in patch["bounds"].items()},
                              "gradientPrepare": str(prep), "synthesis": str(rotations * Fraction(eps)),
                              "total": str(ledger_total)}},
        "censusTrust": CENSUS_TRUST, "evidence": bound.evidence,
    }
    if bound.step3 != hc.DEFAULT_STEP3:          # Absent for the hybrid as built, so its output is unchanged
        out["step3"] = bound.step3
    if bound.readout == "measured":
        out.update(rounds=R, iqftTBase=int(iq.base), iqftRotations=int(iq.rot), feedForwardRotations=R - 1,
                   readoutTBase=measured["TBase"] if measured else None)
    else:
        out.update(rounds=R, iqftTBase=int(iq.base), iqftRotations=int(iq.rot))
    return out


# ============================================================================ the route
def applies(document) -> bool:
    """Whether a compiled export selects the hybrid. Absent selection = the default (`.scratch` stamps nothing, so an
    explicit `.scratch` export is byte-identical to omission): the overlay is not entered. Anything else is refused."""
    present = [k for k in (hc.COMPARATOR_KEY, hc.APPROX_CT_KEY, hc.SCALED_ROUTE_KEY, hc.STEP3_KEY, "hybrid")
               if k in document]
    if not present:
        return False
    need(document.get(hc.COMPARATOR_KEY) == hc.COMPARATOR and "hybrid" in document, "R:hybrid-comparator",
         f"the export carries {present} but does not select {hc.COMPARATOR!r} with its hybrid block")
    return True


def bind_compiled_hybrid(policy, document, *, verifier_pin, lean_source, selection=None) -> hc.Bound:
    """The intake's entry (`intake_v2.bind_comparator`): bind the compiled hybrid export (`hybrid_census`), then admit its
    compiled design and route here, so a selection this overlay would refuse is refused at binding, by name."""
    bound = hc.bind_compiled_hybrid(policy, document, verifier_pin=verifier_pin, lean_source=lean_source,
                                    selection=selection)
    admitted = check_design(bound.design, bound.readout, bound, bound.scaled_route)
    bound.evidence["verdict"] = admitted["verdict"]
    return bound


def price_run(policy, coherent, document, *, verifier_pin=None, lean_source=None, selection=None, selective_kick=None):
    """The full-run price of a compiled export. Without a hybrid selection the overlay is NOT entered: the measured run is
    `readout_overlay.project` exactly and the coherent run is the frozen `coherent` result itself. With one, the design and
    the route are the document's own (`submitted_full_run`, `submitted_scaled_catalytic_route`)."""
    if not applies(document):
        need(selection is None and selective_kick is None, "R:hybrid-comparator",
             "a comparator option without the hybrid comparator")
        if document.get("schema") == hc.MEASURED_SCHEMA:
            return readout_overlay.project(policy, coherent)
        return coherent
    bound = bind_compiled_hybrid(policy, document, verifier_pin=verifier_pin, lean_source=lean_source, selection=selection)
    return project(policy, coherent, bound, selective_kick=selective_kick)
