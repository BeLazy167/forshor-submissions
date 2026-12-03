"""The HRS-PP-hybrid comparator's `hybrid` block: walker, census binding and the Python ports.

This module binds evidence; it does not grant publication authority by itself, and it is NOT an epoch input (it lives
in `export_v2`, like `readout_overlay`). It imports the engine read-only and edits nothing under `evaluation/engine/`.
The caller of `bind_compiled_hybrid` must obtain the document directly from the trusted verifier for the exact source.

WHAT IS CHECKED, IN ORDER (`bind_compiled_hybrid`)
-----------------------------------------------------------------------------------------------------
1. `submitted_comparator == "HRS-PP-hybrid"` on the document and in the block, and `hybrid.schema`.
2. The convention: an odd modulus (valuation 0) and the widths of `fullalg.core(HERO_N)`. The board's representative
   modulus 2^2047 is EVEN (valuation 2047); a census taken there is another circuit (P4c, lowWork = 300), so any
   valuation other than 0 is refused by name (hazard H1).
3. The readout: on the measured route `readout_overlay.bind_compiled_readout` runs first, unchanged, on the reference
   `ir`; on the coherent route the retained reference templates must equal the frozen reference document's.
4. The policy: the document's bands are the priced policy's.
5. The hybrid templates are exactly the seven built ones, with their signatures; none shadows a reference template.
6. The walk of the entry template by `_HybridWalker` (a subclass of the engine's symbolic walker) gives, position by
   position, the block's site list (template, widths, direction), and its multiset equals the block's grouped rows.
7. That site list equals this module's closed form `expected_sites(d, w, 0, ...)` (the Python port of
   `Hybrid.hybridRows`), slot by slot. Families are attributed by SLOT, never by width (hazard H4).
8. Pools, balanced capacities (pools - 1, hazard H3), the balanced-split record and the leaf-op skeleton equal the ports.
9. The comparator selection (the intake binding): `submitted_hybrid_approx_ct` (`forshor.hybrid-approx-ct/v2`: per slot
   `{"cut": "truncated" | "leading_bit" | "classic", "t"}`, the driver's `classic` on t1/t2/t5 only, `t` its order cutoff m; the
   block restates it), `submitted_scaled_catalytic_route` (absent = A),
   `submitted_full_run` (its `comparator` family included). Comparator member cutoffs (`SiteProvider.withCmp`) give
   `approx_qft(t)` rows at the members' sites (wide x4, carry x2, accum x4, low x2); the a = -M member stays `scaled_qft`,
   exact. The block's `families.cmp*` restate them. When the intake passes its own
   binding (`selection=`, `intake_v2.compiled_comparator`) it must equal the one re-derived here.
10. The hybrid's Step 3 (opt-in): `submitted_hybrid_step3` absent = the hybrid as built
   (`borrowed_helper`); `"flag_carry"` = the flag-carry Step 3 (`Hybrid.SiteProvider.coreForFlag`): Step 3 calls
   `cmpWide` twice (at `flagWordOf = dataCarry ++ [flag]`, d + 2) instead of four times, P3 once, `cmpCarry` twice;
   the skeleton has one phase gradient and no CNOT (`census_coreSkeletonFlag`); the rows are `Hybrid.hybridRowsFlag`.
   The block must restate it (`families.step3.form`), and a block without the key must not be flag-carry.

The timeline (14 `CoreTerms`) and the static layout are not in the emitted block (`not_emitted`); they are computed here
from the engine's own peak ports (`policy_peak`) and, when a block carries them, required equal.

Units and conventions: widths are the GROWN widths a ForShor template is called at; QFT rows have zw = 0. A census
row's `perRound` is per controlled modular multiplication (one round).
"""
from __future__ import annotations

import json
from collections import Counter
from dataclasses import dataclass, field, replace
from hashlib import sha256
from typing import Any, Dict, List, Optional, Sequence, Tuple

from . import engine, pp_provider
from .canon import sha256_hex

SCHEMA = "forshor.hybrid/v1"
COMPARATOR = "HRS-PP-hybrid"
COMPARATOR_KEY = "submitted_comparator"
APPROX_CT_KEY = "submitted_hybrid_approx_ct"
APPROX_CT_SCHEMA = "forshor.hybrid-approx-ct/v2"
SCALED_ROUTE_KEY = "submitted_scaled_catalytic_route"
STEP3_KEY = "submitted_hybrid_step3"
#: The hybrid's Step 3 forms: the default prints no key; ForShor prints `flag_carry` only.
STEP3_FORMS = ("borrowed_helper", "flag_carry")
DEFAULT_STEP3 = "borrowed_helper"
#: The a = -M routes under a catalytic comparator; A is the default and ForShor prints no key for it.
SCALED_ROUTES = ("A", "B-Y", "B-ext", "B-pp")
DEFAULT_SCALED_ROUTE = "A"
DESIGN_FAMILIES = ("data", "work", "comparator")
PRIMITIVE_KEY = "submitted_primitive"
FULL_RUN_KEY = "submitted_full_run"
COHERENT_SCHEMA = "forshor.policy-submission/v1"
MEASURED_SCHEMA = "forshor.policy-submission-semiclassical/v1"

#: The built hybrid templates: name -> (wParams, rParams).
HYBRID_TEMPLATES = {
    "scaled_qft": (("w", "xWorkW", "zWorkW", "M"), ("r", "xWork", "zWork")),
    "approx_qft": (("w", "t", "xWorkW", "zWorkW"), ("r", "xWork", "zWork")),
    "leading_qft": (("w", "t"), ("r",)),
    "phase_gradient": (("n", "N"), ("r",)),
    "hybrid_core": (("c", "N", "d", "w", "pX", "pZ"), ("ctrl", "data", "work", "flag")),
    "hybrid_round": (("a", "N", "rounds", "j", "yW", "workW", "pX", "pZ"), ("ctrl", "y", "work", "flag")),
    "shor_hybrid": (("a", "N", "xW", "yW", "workW", "pX", "pZ"), ("x", "y", "work", "flag")),
}
#: ApproxQFT's order-truncated plan (`classic_qft`, forshor_aqft's `classic m`), in a block only when a slot uses it.
CLASSIC_TEMPLATE = {"classic_qft": (("w", "t"), ("r",))}
#: Calls the walker records as sites (not descended into): the reference's and the hybrid's transforms and products.
REFERENCE_SITES = ("phase_product", "cphase_product", "qft")
BALANCED = ("balanced_phase_product", "balanced_cphase_product")
HYBRID_SITES = ("scaled_qft", "approx_qft", "leading_qft", "classic_qft", "phase_gradient")
QFT_TEMPLATES = ("qft", "scaled_qft", "approx_qft", "leading_qft", "classic_qft")
PP_TEMPLATES = ("phase_product", "cphase_product") + BALANCED
#: Retained reference templates that must equal the frozen reference document's (as `readout_overlay._reference_round`).
RETAINED = ("qft", "naive_leaf", "naive_cleaf") + BALANCED

#: The QFT families by slot (each transform slot's own family). `cmpScaled` is the a = -M member (emitted slot `cmpLowM`), its own family part.
QFT_FAMILY_SLOTS = {"work": ("qft1", "qft5"), "data": ("qft2",),
                    "comparator": ("cmpWide", "cmpCarry", "cmpAccum", "cmpLow"), "cmpScaled": ("cmpLowM",)}
SLOT_QFT_FAMILY = {s: f for f, slots in QFT_FAMILY_SLOTS.items() for s in slots}
#: The phase-product sites by slot, with their step tags (emission-design §3.1, §4.5).
PP_SLOT_TAG = {"load": "R1", "subtract": "R2", "site3": "P3", "site4Low": "P4ab", "site4High": "P4c", "unload": "R5"}
#: The 14 per-slot terms of the hybrid timeline (`CoreTerms`), in their Lean order.
TERM_ORDER = ("load", "qft1", "qft2", "subtract", "cmpWide", "cmpCarry", "site3", "cmpAccum", "site4Low", "cmpLowM",
              "cmpLow", "site4High", "unload", "qft5")
PROVIDERS = ("balanced", "stacked")
#: The emitted family labels of the census rows (the emitted block's `census.sites[].family`).
EMITTED_FAMILY = {"load": "root R1", "subtract": "root R2", "unload": "root R5", "site3": "direct P3",
                  "site4Low": "direct P4a/P4b", "site4High": "direct P4c"}


class HybridRefused(ValueError):
    """A hybrid block or request refused by name: `str(e)` starts with the class, e.g. 'R:hybrid-even-convention: ...'."""

    @property
    def cls(self) -> str:
        return str(self).split(": ", 1)[0]


def refuse(cls: str, why: str):
    raise HybridRefused(f"{cls}: {why}")


def need(condition, cls: str, why: str) -> None:
    if not condition:
        refuse(cls, why)


def valuation(N: int) -> int:
    """The 2-adic valuation of N > 0."""
    need(isinstance(N, int) and N > 0, "R:hybrid-convention", f"modulus {N!r} is not a positive integer")
    return (N & -N).bit_length() - 1


def check_valuation(v: int) -> None:
    """Hazard H1: the hybrid's census depends on the valuation v of N. The board's representative 2^2047 has v = 2047; the
    census there (P4c present, lowWork = w - v = 300) is not the circuit of any RSA modulus. Only v = 0 is priced."""
    need(v == 0, "R:hybrid-even-convention",
         f"a hybrid census at valuation v = {v} is the circuit of an even modulus, not of any odd (RSA) modulus; the "
         f"board's convention is v = 0 (every odd N in [2^2047, 2^2047.5)), never the representative 2^2047")


# ============================================================================ the closed form (port of Hybrid.hybridRows)
#: The compiled approximate-CT slots (`forshor.hybrid-approx-ct/v2`, field-draft §6) and the cuts each takes: the work/data
#: slots take the hybrid's truncated CT (`approx_qft`) or ApproxQFT's leading-bit plan (`leading_qft`); the comparator's
#: a = 1 members take the truncated CT only; the a = -M member has no slot (exact only).
CUT_SLOTS = {"t1": ("qft1", ("truncated", "leading_bit", "classic")), "t2": ("qft2", ("truncated", "leading_bit", "classic")),
             "t5": ("qft5", ("truncated", "leading_bit", "classic")), "wide": ("cmpWide", ("truncated",)),
             "carry": ("cmpCarry", ("truncated",)), "accum": ("cmpAccum", ("truncated",)), "low": ("cmpLow", ("truncated",))}
CUT_TEMPLATE = {"truncated": "approx_qft", "leading_bit": "leading_qft", "classic": "classic_qft"}


@dataclass(frozen=True)
class Cutoffs:
    """`HybridApproxCT` with per-slot optional cuts: a slot is None (exact), an int t (the truncated CT at t),
    or a pair (cut, t) with cut "truncated" | "leading_bit" | "classic" (work/data slots)."""
    t1: Any = None
    t2: Any = None
    t5: Any = None
    wide: Any = None
    carry: Any = None
    accum: Any = None
    low: Any = None

    def __post_init__(self):
        for k in CUT_SLOTS:                         # normal form: None or (cut, t); a bare t is the truncated CT
            v = getattr(self, k)
            if v is not None:
                v = ("truncated", int(v)) if isinstance(v, int) else (str(v[0]), int(v[1]))
                need(v[0] in CUT_SLOTS[k][1], "R:hybrid-approx-ct", f"slot {k} takes {list(CUT_SLOTS[k][1])}, not {v[0]!r}")
                object.__setattr__(self, k, v)

    def cut(self, name: str) -> Optional[Tuple[str, int]]:
        return getattr(self, name)

    @property
    def any(self) -> bool:
        return any(self.cut(k) is not None for k in CUT_SLOTS)

    @property
    def cuts_comparator(self) -> bool:
        return any(self.cut(k) is not None for k in ("wide", "carry", "accum", "low"))

    @property
    def cuts_work_or_data(self) -> bool:
        return any(self.cut(k) is not None for k in ("t1", "t2", "t5"))

    def of_slot(self, slot: str) -> Optional[Tuple[str, int]]:
        for k, (s, _cuts) in CUT_SLOTS.items():
            if s == slot:
                return self.cut(k)
        return None

    def to_json(self):
        """The compiled v2 object (only the cut slots), or None for exact CT."""
        if not self.any:
            return None
        out = {k: {"cut": c[0], "t": c[1]} for k in CUT_SLOTS if (c := self.cut(k)) is not None}
        return {"schema": APPROX_CT_SCHEMA, **out}

    def selection(self):
        """The slots as the intake's binding carries them: {slot: {"cut", "t"}}, or None."""
        j = self.to_json()
        return None if j is None else {k: v for k, v in j.items() if k != "schema"}

    @classmethod
    def from_json(cls, value) -> "Cutoffs":
        """Parse a compiled `forshor.hybrid-approx-ct/v2` object, refusing by name anything ForShor does not print."""
        need(isinstance(value, dict) and value.get("schema") == APPROX_CT_SCHEMA, "R:hybrid-approx-ct",
             f"the approximate CT is not a {APPROX_CT_SCHEMA} object: {value!r}")
        slots = {k: v for k, v in value.items() if k != "schema"}
        unknown = sorted(set(slots) - set(CUT_SLOTS))
        need(not unknown, "R:hybrid-approx-ct", f"unknown approximate-CT slots {unknown} (the a = -M member has no slot)")
        need(bool(slots), "R:hybrid-approx-ct", "an approximate CT that cuts nothing is printed as no key")
        kw = {}
        for k, c in slots.items():
            need(isinstance(c, dict) and set(c) == {"cut", "t"} and c["cut"] in CUT_SLOTS[k][1]
                 and type(c["t"]) is int and c["t"] >= 0, "R:hybrid-approx-ct",
                 f"approximate-CT slot {k} must be {{'cut': one of {list(CUT_SLOTS[k][1])}, 't': n}}; got {c!r}")
            kw[k] = (c["cut"], c["t"])
        return cls(**kw)


EXACT = Cutoffs()


@dataclass(frozen=True)
class Site:
    """One executed call of the core, in execution order. `caps` is a balanced call's (xCap, zCap); `t` an approx_qft's."""
    slot: str
    family: str
    step: int
    template: str
    xw: Any
    zw: Any
    adjoint: bool
    t: Optional[int] = None
    caps: Optional[Tuple[Any, Any]] = None

    @property
    def key(self) -> Tuple:
        return (self.template, self.xw, self.zw, self.t, self.caps)


def _fam(slot: str) -> str:
    """The emitted family label: roots and direct products by tag, every comparator member (a = -M included) as
    `comparator`, the retained transforms as `work` / `data`."""
    if slot in EMITTED_FAMILY:
        return EMITTED_FAMILY[slot]
    return "comparator" if slot.startswith("cmp") else SLOT_QFT_FAMILY[slot]


def expected_sites(d, w, v=0, *, balanced: bool = True, cutoffs: Cutoffs = EXACT, pools=None,
                   step3: str = DEFAULT_STEP3) -> Tuple[Site, ...]:
    """The core's site list per round, in execution order with directions (the emitted block's `census.sites` order).

    lowWork = w - v, accum = dataCarry = d + 1, wide = d + 2; products on grown widths. Balanced: roots R1/R2/R5
    and the Step 4 products P4 are `balanced_*` calls carrying the pool capacities (pools - 1); P3 and every transform
    stay unbalanced (hazard H2). A cut work/data slot replaces qft1/qft2/qft5 by `approx_qft(width, t)` (truncated) or
    `leading_qft(width, t)` (leading-bit) or `classic_qft(width, m)` (ApproxQFT's truncPlan); a cut comparator member (wide, carry, accum, low; truncated only) becomes
    `approx_qft(width, t)` at each of its sites; the a = -M member is never cut. Odd modulus only.
    `step3 = "flag_carry"` (`hybridRowsFlag`): Step 3 is `cmpWide, cmpWide†, cmpCarry, P3, cmpCarry†`."""
    need(step3 in STEP3_FORMS, "R:hybrid-step3", f"unknown Step 3 form {step3!r}")
    check_valuation(v)
    caps = None
    if balanced:
        need(pools is not None, "R:hybrid-census", "a balanced census needs the pools (its calls carry pools - 1)")
        caps = (pools[0] - 1, pools[1] - 1)
    lw = w - v

    def pp(slot, step, tmpl, xw, zw, adj, bal=True):
        if balanced and bal:
            return Site(slot, _fam(slot), step, "balanced_" + tmpl, xw, zw, adj, None, caps)
        return Site(slot, _fam(slot), step, tmpl, xw, zw, adj)

    def ct(slot, step, xw, adj, template="qft"):
        c = cutoffs.of_slot(slot)
        if c is not None:
            return Site(slot, _fam(slot), step, CUT_TEMPLATE[c[0]], xw, 0, adj, c[1])
        return Site(slot, _fam(slot), step, template, xw, 0, adj)

    F, T = False, True
    acc = [ct("cmpAccum", 4, d + 1, F), pp("site4Low", 4, "phase_product", lw + 1, d + 2, F),
           ct("cmpLowM", 4, lw, F, "scaled_qft"), ct("cmpLow", 4, lw, T), pp("site4Low", 4, "phase_product", lw + 1, d + 2, F),
           ct("cmpAccum", 4, d + 1, T)]
    acc_adj = [replace(s, adjoint=not s.adjoint) for s in reversed(acc)]
    return tuple([
        pp("load", 1, "cphase_product", d + 1, w + 1, F), ct("qft1", 1, w, T),
        ct("qft2", 2, d + 1, F), pp("subtract", 2, "phase_product", w + 1, d + 2, F), ct("qft2", 2, d + 1, T),
        *([ct("cmpWide", 3, d + 2, F), ct("cmpWide", 3, d + 2, T)] if step3 == "flag_carry" else
          [ct("cmpWide", 3, d + 2, F), ct("cmpWide", 3, d + 2, T), ct("cmpWide", 3, d + 2, F), ct("cmpWide", 3, d + 2, T)]),
        ct("cmpCarry", 3, d + 1, F), pp("site3", 3, "phase_product", 2, d + 2, F, bal=False), ct("cmpCarry", 3, d + 1, T),
        *acc, *acc_adj,
        ct("qft5", 5, w, F), pp("unload", 5, "cphase_product", d + 2, w + 1, T),
    ])


def core_ops(d, w, step3: str = DEFAULT_STEP3) -> Dict[str, Any]:
    """The primitive skeleton per round (`census_coreSkeleton`): 2w H (Steps 1/5), 5 X, 2 CNOT, 2 Toffoli, and two phase
    gradients on the d + 2 wires of `wide`. Flag-carry (`census_coreSkeletonFlag`): no CNOT, one gradient on the
    d + 2 wires of `flagWordOf`."""
    if step3 == "flag_carry":
        return {"H": 2 * w, "X": 5, "CNOT": 0, "Toffoli": 2, "phase_gradient": [{"n": d + 2, "calls": 1}]}
    return {"H": 2 * w, "X": 5, "CNOT": 2, "Toffoli": 2, "phase_gradient": [{"n": d + 2, "calls": 2}]}


def grouped(sites: Sequence[Site]) -> List[Dict[str, Any]]:
    """The grouped rows (the emitted block's `census.grouped` shape): one per (slot, template, widths, t, caps), in first-appearance order."""
    order, count = [], Counter()
    for s in sites:
        k = (s.slot, s.family, s.step, s.template, s.xw, s.zw, s.t, s.caps)
        if k not in count:
            order.append(k)
        count[k] += 1
    out = []
    for k in order:
        slot, fam, step, tmpl, xw, zw, t, caps = k
        row = {"slot": slot, "family": fam, "step": step, "template": tmpl, "xw": xw, "zw": zw, "perRound": count[k]}
        if t is not None:
            row["t"] = t
        if caps is not None:
            row["caps"] = list(caps)
        out.append(row)
    return out


def qft_rows(rows) -> List[Dict[str, Any]]:
    return [r for r in rows if r["template"] in QFT_TEMPLATES]


def pp_rows(rows) -> List[Dict[str, Any]]:
    return [r for r in rows if r["template"] in PP_TEMPLATES]


def family_rows(rows, family: str) -> List[Dict[str, Any]]:
    """A QFT family's rows, BY SLOT (hazard H4: the comparator shares widths d + 1 and w with data and work)."""
    slots = QFT_FAMILY_SLOTS[family]
    return [r for r in rows if r["slot"] in slots]


def census_sha256(rows) -> str:
    return sha256(json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


# ============================================================================ engine-backed ports (pools, timeline, static)
def _fa():
    return engine.load().fullalg


def site_need(lp, a: int, b: int) -> Tuple[int, int]:
    """One policy product at grown widths on the pools: 1 + `Policy.reserveNeed` (sign bits X[0], Z[0])."""
    x, z = pp_provider.of(lp).reserve_need(int(a), int(b))
    return (1 + x, 1 + z)


def _twiddles(n: int, t: Optional[int]) -> Counter:
    """The twiddle products of one (leading-bit truncated) CT on n qubits: pp(min(l,t)+1, min(r,t)+1) per split node."""
    out, todo = Counter(), Counter({int(n): 1})
    while todo:
        m = max(todo)
        k = todo.pop(m)
        if m < 2:
            continue
        l, r = m // 2, m - m // 2
        a, b = (l, r) if t is None else (min(l, t), min(r, t))
        out[(a + 1, b + 1)] += k
        todo[l] += k
        todo[r] += k
    return out


def twiddles(n: int, t: Optional[int] = None) -> Counter:
    return _twiddles(n, t)


def qft_need(lp, n: int, t: Optional[int] = None) -> Tuple[int, int]:
    """`Policy.qftWorkspaceNeed` of a (truncated) CT: max over its split nodes of 1 + reserveNeed of the twiddle."""
    if t is None:
        return tuple(pp_provider.of(lp).qft_workspace_need(int(n)))
    needs = [site_need(lp, a, b) for (a, b) in _twiddles(n, t)]
    return (max([x for x, _ in needs] or [0]), max([z for _, z in needs] or [0]))


def pool_need(lp, d: int, w: int) -> Tuple[int, int]:
    """The least pools (|X|, |Z|) with `CoreSitesFit`: every product and every transform of the EXACT core (the
    approximate core keeps the exact core's pools). `1 + max reserveNeed` over the core's PoolFit sites."""
    xs, zs = [], []
    for s in expected_sites(d, w, 0, balanced=False):
        x, z = qft_need(lp, s.xw) if s.template in QFT_TEMPLATES else site_need(lp, s.xw, s.zw)
        xs.append(x)
        zs.append(z)
    return (max(xs), max(zs))


#: The board scores `--balanced` at EXACT widths; every priced hybrid figure is at this rule.
BOARD_WIDTH_RULE = "exact"


def board_lp(policy):
    """The priced policy as an l2q `PhasePolicy` at the board's width rule (an l2q policy is taken as given)."""
    fa = _fa()
    if isinstance(policy, pp_provider.PhaseProduct):
        return policy
    return policy if isinstance(policy, fa.lpol.PhasePolicy) else fa.to_l2q_full(policy, BOARD_WIDTH_RULE)


def _impl() -> str:
    return _fa().HEADLINE.negate


def approx_qft_peak(lp, n: int, t: Optional[int]) -> int:
    """`approxQftPeak P t n` (ApproxPolicyPeak.lean:40): max over split nodes of 2 + peakReserve of the truncated twiddle.
    With t = None (or t >= ceil(n/2)) it is `qftPeak`."""
    pp = pp_provider.of(lp)
    if t is None:
        return int(pp.qft_peak(int(n), _impl()))
    return max([2 + pp.peak_reserve(a, b, _impl()) for (a, b) in _twiddles(n, t)] or [0])


def row_term(lp, row: Dict[str, Any]) -> int:
    """A row's peak term over the base: products 2 + peakReserve (balanced: 2 + `sitePeakU`); transforms `qftPeak` (the
    scaled a = -M member walks the same tree, lemma 11; approx_qft its truncated tree)."""
    pp = pp_provider.of(lp)
    tmpl, a, b = row["template"], int(row["xw"]), int(row["zw"])
    if tmpl in BALANCED:
        return 2 + int(pp.site_peak(a, b, _impl()))
    if tmpl in ("phase_product", "cphase_product"):
        return 2 + int(pp.peak_reserve(a, b, _impl()))
    if tmpl == "approx_qft":
        return approx_qft_peak(lp, a, row["t"])
    if tmpl == "leading_qft":
        # Direct CPhase gates (ApproxQFT's leadingPlan, no policy product): on the board a controlled phase is one And and
        # a phase on its target, so one temporary at a time (qft_overlay's max(native, 1) for a ladder).
        return 1 if a >= 2 else 0
    if tmpl == "classic_qft":
        # The same direct CPhase gates on the cross pairs of order <= t (truncPlan): none below t = 2.
        return 1 if a >= 2 and int(row["t"]) >= 2 else 0
    if tmpl in ("qft", "scaled_qft"):
        return int(pp.qft_peak(a, _impl()))
    refuse("R:hybrid-census", f"no timeline rule for template {tmpl!r}")


def timeline(lp, rows) -> Dict[str, int]:
    """`CoreTerms`: the 14 per-slot terms (the maximum over a slot's rows; `site4High` is 0 for an odd modulus)."""
    terms = {k: 0 for k in TERM_ORDER}
    for r in rows:
        need(r["slot"] in terms, "R:hybrid-census", f"census row slot {r['slot']!r} is not a timeline slot")
        terms[r["slot"]] = max(terms[r["slot"]], row_term(lp, r))
    return terms


def measured_base(d: int, w: int) -> int:
    """|hybridBase| = recycled control, flag, data, carry (dataTop), work, Step-4 helper = d + w + 4."""
    return 1 + (d + 1) + w + 2


def coherent_base(xW: int, d: int, w: int) -> int:
    """The exponent register replaces the recycled control: xW + (d + 1) + w + 2."""
    return xW + (d + 1) + w + 2


def static_layout(lp, d: int, w: int, X: int, Z: int, xW: Optional[int] = None) -> Dict[str, Any]:
    """The static allocation (`hybridStaticTotal`, `StaticLayout.lean`): data = d + max(3, X + 1), work = w + max(2, Z + 1)
    (the +1s are the carry bit dataTop and the Step-4 helper; the floors are `LeafCapacity`), flag 1, plus the
    recycled control (measured) or the exponent register with its own reserve for the reference IQFT (coherent)."""
    regs = {"data": d + max(3, X + 1), "work": w + max(2, Z + 1), "flag": 1}
    if xW is None:
        regs = {"control": 1, **regs}
    else:
        regs = {"x": xW + sum(pp_provider.of(lp).qft_workspace_need(int(xW))), **regs}
    return {"registers": regs, "total": sum(regs.values()),
            "rule": "data = d + max(3, X + 1), work = w + max(2, Z + 1), flag 1, plus the control (measured) or the "
                    "exponent register with its reference-IQFT reserve (coherent); hybridStatic / static_minimal"}


def balanced_split_record(lp, rows) -> List[Dict[str, Any]]:
    """Per distinct balanced call: whether its body takes the split at the call's capacities (the engine's own balanced
    template, instantiated under `lp`)."""
    out, seen = [], set()
    for r in rows:
        if r["template"] not in BALANCED:
            continue
        k = (r["template"], r["xw"], r["zw"], *r["caps"])
        if k in seen:
            continue
        seen.add(k)
        plain = expand_balanced(lp, k)
        out.append({"template": r["template"], "xw": r["xw"], "zw": r["zw"], "xCap": r["caps"][0], "zCap": r["caps"][1],
                    "split_taken": plain != (((r["template"][len("balanced_"):], r["xw"], r["zw"]), 1),)})
    return out


_DOC_ID = None


def reference_doc_id() -> int:
    """The frozen reference document whose balanced templates are the board's own split (registered for `_expand_balanced`)."""
    global _DOC_ID
    fa = _fa()
    if _DOC_ID is None:
        c = fa.core(fa.HERO_N)
        _DOC_ID = c.balanced_doc
    return _DOC_ID


def expand_balanced(lp, site: Tuple) -> Tuple:
    """The plain sites one balanced call (template, xw, zw, xCap, zCap) makes: the frozen reference's balanced body under lp."""
    fa = _fa()
    return tuple(pp_provider.of(lp).expand_balanced(tuple(int(x) if not isinstance(x, str) else x for x in site),
                                                    reference_doc_id()))


# ============================================================================ the walker
def _walker_class():
    sy = _fa().sy
    sp = __import__("sympy")

    class _HybridWalker(sy._Walker):
        """`policy_shor_sym._Walker` plus the hybrid: descends `hybrid_core`, records `scaled_qft`, `approx_qft`,
        `leading_qft` and `phase_gradient` calls as sites, and keeps each core's executed site list in order with its
        direction (inside `adj`, a sequence runs reversed and every call flips its direction)."""

        def __init__(self, doc, conv):
            super().__init__(doc, conv)
            self._adj = False
            self._frames: List[List[Site]] = []
            self.cores: List[List[Tuple]] = []
            self.extra = Counter()

        def _event(self, key):
            if self._frames:
                self._frames[-1].append((*key, self._adj))

        def node(self, env, nd):
            t = nd[0]
            if t == "seq":
                c = sy.Census()
                for b in (reversed(nd[1]) if self._adj else nd[1]):
                    c.add(self.node(env, b))
                return c
            if t == "adj":
                self._adj = not self._adj
                try:
                    return self.node(env, nd[1])
                finally:
                    self._adj = not self._adj
            if t == "call":
                name = nd[1]
                if name == "hybrid_core":
                    return self._core(env, nd)
                if name in HYBRID_SITES:
                    wv = [self.w(env, x) for x in nd[2]]
                    key = {"scaled_qft": lambda: ("scaled_qft", wv[0], sp.Integer(0), None, None),
                           "approx_qft": lambda: ("approx_qft", wv[0], sp.Integer(0), wv[1], None),
                           "leading_qft": lambda: ("leading_qft", wv[0], sp.Integer(0), wv[1], None),
                           "classic_qft": lambda: ("classic_qft", wv[0], sp.Integer(0), wv[1], None),
                           "phase_gradient": lambda: ("phase_gradient", wv[0], sp.Integer(0), None, None)}[name]()
                    c = sy.Census()
                    c.sites[key[:3] if key[3] is None else (key[0], key[1], key[3])] += 1
                    if name != "phase_gradient":          # a skeleton op (census.ops), not a census site
                        self._event(key)
                    return c
                if name in BALANCED:
                    wv = [self.w(env, x) for x in nd[2][:4]]
                    self._event((name, wv[0], wv[1], None, (wv[2], wv[3])))
                elif name in REFERENCE_SITES:
                    wv = [self.w(env, x) for x in nd[2]]
                    self._event((name, wv[0], sp.Integer(0) if name == "qft" else wv[1], None, None))
                return super().node(env, nd)
            if t == "op" and nd[1] == "Phase":
                [self.r(env, x) for x in nd[2]]
                self.extra["Phase"] += 1
                return sy.Census()
            return super().node(env, nd)

        def _core(self, env, nd):
            tmpl = self.doc.template("hybrid_core")
            wv = [self.w(env, x) for x in nd[2]]
            rv = [self.r(env, x) for x in nd[4]]
            need(len(wv) == len(tmpl.wParams) and len(rv) == len(tmpl.rParams), "R:hybrid-ir",
                 "a hybrid_core call does not match its signature")
            inner = {"w": dict(zip(tmpl.wParams, wv)), "r": dict(zip(tmpl.rParams, rv))}
            self._frames.append([])
            was, self._adj = self._adj, False
            try:
                c = self.node(inner, tmpl.body)
            finally:
                self._adj = was
                self.cores.append(self._frames.pop())
            return c

    return _HybridWalker


def walk(doc, entry: str, wvals: Dict[str, Any], regs: Dict[str, Tuple[Any, Any]]):
    """Walk `entry` of the hybrid IR document `doc` (an `ir_v1.Doc`) with width values `wvals` and abstract registers
    `regs` ({name: (active width, reserve)}). Returns (census simplified, [core site lists], extra op counts)."""
    fa = _fa()
    sy = fa.sy
    W = _walker_class()(doc, sy.Convention())
    t = doc.template(entry)
    env = {"w": dict(wvals), "r": {k: sy.SReg(*v) for k, v in regs.items()}}
    c = W.node(env, t.body).simplified()
    return c, W.cores, W.extra


def _int(x) -> int:
    import sympy as sp
    v = sp.sympify(x)
    need(not v.free_symbols, "R:hybrid-ir", f"a width {x} is not a number at the benchmark")
    return int(v)


def walked_sites(core_events) -> Tuple[Tuple, ...]:
    """A walked core as ((template, xw, zw, t, caps, adjoint), ...) with integer widths."""
    out = []
    for tmpl, xw, zw, t, caps, adj in core_events:
        out.append((tmpl, _int(xw), _int(zw), None if t is None else _int(t),
                    None if caps is None else (_int(caps[0]), _int(caps[1])), bool(adj)))
    return tuple(out)


# ============================================================================ the binding
@dataclass
class Bound:
    """A validated hybrid census: what the overlay prices. `rows` are grouped per round; `sites` the executed order."""
    readout: str                    # "measured" | "coherent"
    provider: str                   # "balanced" | "stacked" | "policy" (the last for the port only)
    d: int
    w: int
    xW: int
    rounds: int
    pools: Tuple[int, int]
    cutoffs: Cutoffs
    sites: Tuple[Site, ...]
    rows: List[Dict[str, Any]]
    ops: Dict[str, Any]
    terms: Dict[str, int]
    static: Dict[str, Any]
    exponent_qft_peak: Optional[int] = None
    balanced_sites: List[Dict[str, Any]] = field(default_factory=list)
    design: Optional[Dict[str, Any]] = None      # the compiled design (`submitted_full_run`), when bound from a document
    scaled_route: str = DEFAULT_SCALED_ROUTE     # `submitted_scaled_catalytic_route` (absent = A)
    selected: bool = False                       # True: design and route are the document's own; nothing may override them
    evidence: Dict[str, Any] = field(default_factory=dict)
    step3: str = DEFAULT_STEP3                   # `submitted_hybrid_step3` (absent = borrowed_helper)

    @property
    def peak_extra(self) -> int:
        e = max(self.terms.values())
        return max(e, self.exponent_qft_peak) if self.readout == "coherent" else e

    @property
    def base(self) -> int:
        return measured_base(self.d, self.w) if self.readout == "measured" else coherent_base(self.xW, self.d, self.w)

    @property
    def qubits(self) -> int:
        return self.base + self.peak_extra


def _benchmark_widths():
    fa = _fa()
    w = dict(fa.core(fa.HERO_N).widths)
    return int(w["yW"]), int(w["workW"]), int(w["xW"])


def port_binding(lp, *, readout: str, cutoffs: Cutoffs = EXACT, balanced: bool = True, pools=None,
                 d: Optional[int] = None, w: Optional[int] = None, xW: Optional[int] = None,
                 step3: str = DEFAULT_STEP3) -> Bound:
    """The census the closed form gives for policy `lp` (an l2q `PhasePolicy` at the board's width rule): the same object
    `bind_compiled_hybrid` returns for a compiled block, built without a document (predictions, magnitude checks)."""
    need(readout in ("measured", "coherent"), "R:hybrid-readout", f"unknown readout {readout!r}")
    bd, bw, bx = _benchmark_widths()
    d, w, xW = d or bd, w or bw, xW or bx
    pools = tuple(pools) if pools is not None else pool_need(lp, d, w)
    sites = expected_sites(d, w, 0, balanced=balanced, cutoffs=cutoffs, pools=pools, step3=step3)
    rows = grouped(sites)
    provider = ("stacked" if cutoffs.any else "balanced") if balanced else "policy"
    b = Bound(readout, provider, d, w, xW, xW, pools, cutoffs, sites, rows, core_ops(d, w, step3), timeline(lp, rows),
              static_layout(lp, d, w, *pools, xW=None if readout == "measured" else xW),
              int(pp_provider.of(lp).qft_peak(xW, _impl())) if readout == "coherent" else None,
              balanced_split_record(lp, rows) if balanced else [], step3=step3)
    b.evidence = {"source": "closed form (port of Hybrid.hybridRows)", "censusSha256": census_sha256(rows)}
    return b


def _check_templates(hdoc_json) -> None:
    names = [t.get("name") for t in hdoc_json.get("templates", [])]
    built = {**HYBRID_TEMPLATES, **CLASSIC_TEMPLATE}
    need(sorted(set(names) - set(CLASSIC_TEMPLATE)) == sorted(HYBRID_TEMPLATES) and len(names) == len(set(names)), "R:hybrid-ir",
         f"the hybrid block must hold exactly the templates {sorted(HYBRID_TEMPLATES)} (and classic_qft when a slot uses "
         f"it); got {names}")
    for t in hdoc_json["templates"]:
        wp, rp = built[t["name"]]
        need(tuple(t["wParams"]) == wp and tuple(t["rParams"]) == rp and not t["aParams"], "R:hybrid-ir",
             f"hybrid template {t['name']!r} has signature ({t['wParams']}, {t['aParams']}, {t['rParams']}), "
             f"expected ({list(wp)}, [], {list(rp)})")


def _check_retained(fa, document) -> None:
    """The reference templates the hybrid calls must equal the frozen reference document's (as `_reference_round`)."""
    native = fa.pr.ir_v1.parse_doc(document["ir"])
    ref = fa.pr._BALANCED_DOCS[reference_doc_id()]
    key = lambda t: (t.wParams, t.aParams, t.rParams, t.body)
    for name in RETAINED:
        need(key(native.template(name)) == key(ref.template(name)), "R:hybrid-retained",
             f"compiled {name} differs from the frozen reference")


def _cutoffs_of(block, document) -> Cutoffs:
    """The compiled approximate CT (`submitted_hybrid_approx_ct`, v2), which the block must restate exactly, and the block's
    `families` entries for every cut slot (the comparator members' `families.cmp*` are the comparator-member cuts's; a block without them, i.e.
    from an emitter without member cuts, is accepted only when it cuts no member)."""
    sub = document.get(APPROX_CT_KEY)
    a = block.get("approx_ct")
    if sub is None:
        need(a is None, "R:hybrid-approx-ct", "the block emits an approximate CT that the document does not select")
        need(block["provider"] == "balanced", "R:hybrid-provider", f"provider {block['provider']!r} with exact CT")
        _check_families(block, EXACT)
        return EXACT
    c = Cutoffs.from_json(sub)
    need(a == sub, "R:hybrid-approx-ct", f"the block's approx_ct {a!r} is not the compiled selection {sub!r}")
    want = "stacked" if c.cuts_work_or_data else "balanced"
    need(block["provider"] == want, "R:hybrid-provider", f"provider {block['provider']!r}, expected {want!r}")
    _check_families(block, c)
    return c


MEMBER_SLOTS = ("cmpWide", "cmpCarry", "cmpAccum", "cmpLow")


def _check_families(block, c: Cutoffs) -> None:
    fams = block["families"]
    need(not c.cuts_comparator or all(s in fams for s in MEMBER_SLOTS + ("cmpLowM",)), "R:hybrid-approx-ct",
         "a comparator member cut needs the block's families.cmp* entries")
    for slot in ("qft1", "qft2", "qft5") + MEMBER_SLOTS:
        if slot not in fams and slot in MEMBER_SLOTS:
            continue
        cut = c.of_slot(slot)
        fam = {"template": "qft"} if cut is None else {"template": CUT_TEMPLATE[cut[0]], "t": cut[1]}
        need(fams[slot] == fam, "R:hybrid-approx-ct", f"the block's family {slot} is {fams[slot]!r}, expected {fam!r}")
    if "cmpLowM" in fams:
        need(fams["cmpLowM"] == {"template": "scaled_qft"}, "R:hybrid-approx-ct",
             f"the a = -M member is exact only; families.cmpLowM is {fams['cmpLowM']!r}")


def route_of(document) -> str:
    """The a = -M route (`submitted_scaled_catalytic_route`): absent = A; ForShor prints B-Y, B-ext or B-pp only."""
    if SCALED_ROUTE_KEY not in document:
        return DEFAULT_SCALED_ROUTE
    route = document[SCALED_ROUTE_KEY]
    need(route in SCALED_ROUTES[1:], "R:cmp-scaled-route",
         f"{SCALED_ROUTE_KEY} is {route!r}; ForShor prints one of {list(SCALED_ROUTES[1:])} (route A prints no key)")
    return route


def step3_of(document) -> str:
    """The hybrid's Step 3 (`submitted_hybrid_step3`): absent = borrowed_helper; ForShor prints flag_carry only."""
    if STEP3_KEY not in document:
        return DEFAULT_STEP3
    form = document[STEP3_KEY]
    need(form == "flag_carry", "R:hybrid-step3",
         f"{STEP3_KEY} is {form!r}; ForShor prints 'flag_carry' only (the default prints no key)")
    return form


def _check_step3(block, step3: str) -> None:
    """The block restates the Step 3 form (`families.step3`) iff it is flag-carry."""
    fam = block["families"].get("step3")
    if step3 == DEFAULT_STEP3:
        need(fam is None, "R:hybrid-step3", "the block emits a Step 3 form that the document does not select")
    else:
        need(isinstance(fam, dict) and fam.get("form") == step3, "R:hybrid-step3",
             f"the block's families.step3 is {fam!r}, expected form {step3!r}")


def design_of(document) -> Optional[Dict[str, Any]]:
    """The design's QFT families `{family: choice}` from `submitted_full_run` (a design body on the reference topology), or
    None for the reference design. The values are checked by the overlay (`comparator_overlay.check_design`)."""
    if FULL_RUN_KEY not in document:
        return None
    sel = document[FULL_RUN_KEY]
    need(isinstance(sel, dict) and sel.get("schema") == "forshor.full-run-selection/v1", "R:qft-design",
         f"{FULL_RUN_KEY} is not a forshor.full-run-selection/v1 object: {sel!r}")
    need("profile" not in sel, "R:cmp-multiplier", f"the hybrid takes no qualified full-run profile ({sel.get('profile')!r})")
    body = sel.get("design")
    need(set(sel) == {"schema", "design"} and isinstance(body, dict) and body.get("schema") == "forshor.design-local/v1"
         and set(body) == {"schema", "qft"} and isinstance(body.get("qft"), dict) and bool(body["qft"]), "R:qft-design",
         f"{FULL_RUN_KEY} does not carry a forshor.design-local/v1 body with QFT families only: {sel!r}")
    return {f: dict(v) if isinstance(v, dict) else v for f, v in body["qft"].items()}


def selection_of(document, cutoffs: Cutoffs) -> Dict[str, Any]:
    """The comparator selection in the intake's shape (`intake_v2.compiled_comparator`), re-derived from the document."""
    out = {"comparator": COMPARATOR, "readout": document.get("submitted_readout"), "approx_ct": cutoffs.selection(),
           "scaled_route": route_of(document), "design": design_of(document), "hybrid": document.get("hybrid")}
    step3 = step3_of(document)
    if step3 != DEFAULT_STEP3:                   # absent: the selection is the one bound before the flag-carry option, key for key
        out["step3"] = step3
    return out


#: The `lowerer` record of a tree's hybrid block (ForShor `HRSHybrid.TreeProofs.record`): the lowerer instance the
#: hybrid's theorems are read at and the theorems the block's census, core and circuit rest on. Its fields are bound as
#: printed, never composed here, so a panel cites exactly what ForShor printed for that tree.
LOWERER_KEY = "lowerer"
LOWERER_FIELDS = ("kind", "reading", "instance", "facts", "obligations", "angle_free", "theorems", "premises")
LOWERER_THEOREMS = ("census", "core_error", "circuit", "driver")
AQFT_DRIVER_KEY = "submitted_aqft_driver"


def bind_lowerer(block: Dict[str, Any], document: Dict[str, Any], provider) -> Dict[str, Any]:
    """The `lowerer` record a provider's printed hybrid block carries, checked for shape and for what the document
    selects, and returned as printed (the panel's `evidence.lowerer`). A policy's block has none: its theorems are read
    at `ofPolicy P`, which is what a band policy is."""
    record = block.get(LOWERER_KEY)
    need(isinstance(record, dict) and set(record) == set(LOWERER_FIELDS), "R:hybrid-lowerer",
         f"the hybrid block's {LOWERER_KEY} record must have exactly the fields {list(LOWERER_FIELDS)}")
    need(record["kind"] == provider.route, "R:hybrid-lowerer",
         f"the record is for a {record['kind']!r} lowerer, the submission is a {provider.route!r}")
    for name in ("reading", "instance", "facts", "obligations", "angle_free", "premises"):
        need(isinstance(record[name], str) and record[name], "R:hybrid-lowerer", f"the record's {name} is not a name or text")
    theorems = record["theorems"]
    need(isinstance(theorems, dict) and set(theorems) <= set(LOWERER_THEOREMS) and {"census", "core_error"} <= set(theorems),
         "R:hybrid-lowerer", f"the record's theorems must name census and core_error and may name {LOWERER_THEOREMS}")
    for group, names in theorems.items():
        # the flag-carry Step 3 has the core-level theorems only: its `circuit` list is empty
        need(isinstance(names, list) and (names or group == "circuit") and all(isinstance(n, str) and n for n in names)
             and len(set(names)) == len(names), "R:hybrid-lowerer", f"the record's {group} is not a list of distinct theorem names")
    need(("driver" in theorems) == (AQFT_DRIVER_KEY in document), "R:hybrid-lowerer",
         "the record names the approximate-QFT driver's theorems exactly when the document declares a driver")
    return json.loads(json.dumps(record))


def bind_compiled_hybrid(policy, document, *, verifier_pin, lean_source, selection=None, provider=None) -> Bound:
    """Bind one compiled hybrid export (see the module docstring for the order of the checks). Returns the `Bound` census.

    `selection` is the intake's binding (`intake_v2.compiled_comparator`): when given it must equal the selection
    re-derived here from the same document (`R:hybrid-selection`); the bound census then carries its design and route.

    `provider` (a `pp_provider` PhaseProduct) is a submission whose document is not a policy export (a tree's,
    `tree_route.publish`): the block is checked exactly as a policy's, against the provider's reserves and peaks, and
    the checks that read a policy export's own fields (its retained reference templates, its bands as the priced policy)
    are the provider's to make, not this function's; a measured hybrid's readout evidence is the provider's
    (`PhaseProduct.readout_evidence`), bound on the document given here, as a policy's is."""
    from intake_v2 import policy_from_document
    from .canon import policy_digest
    from . import readout_overlay

    eng = engine.load()
    fa = eng.fullalg
    try:
        need(document.get(COMPARATOR_KEY) == COMPARATOR, "R:hybrid-comparator",
             f"submitted_comparator is {document.get(COMPARATOR_KEY)!r}, not {COMPARATOR!r}")
        need(PRIMITIVE_KEY not in document, "R:exclusive",
             "the full board takes no synthesis primitive; the hybrid comparator form keeps that rule")
        block = document["hybrid"]
        need(block.get("schema") == SCHEMA and block.get(COMPARATOR_KEY) == COMPARATOR, "R:hybrid-schema",
             f"the hybrid block must be {SCHEMA} for {COMPARATOR}")
        d, w, xW = _benchmark_widths()
        conv = block["convention"]
        need(conv.get("N") == "odd", "R:hybrid-even-convention", f"convention N = {conv.get('N')!r}; only odd moduli")
        check_valuation(conv.get("valuation"))
        need((conv["d"], conv["w"], conv["xW"], conv["rounds"]) == (d, w, xW, xW), "R:hybrid-convention",
             f"convention widths {(conv['d'], conv['w'], conv['xW'], conv['rounds'])} are not the benchmark's "
             f"{(d, w, xW, xW)}")
        readout = {"semiclassical": "measured", "coherent": "coherent"}.get(block.get("readout"))
        need(readout is not None and document.get("submitted_readout") == block["readout"], "R:hybrid-readout",
             f"block readout {block.get('readout')!r}, document {document.get('submitted_readout')!r}")
        need(block.get("provider") in PROVIDERS, "R:hybrid-provider",
             f"provider {block.get('provider')!r} is not one of {PROVIDERS} (the board prices the balanced route)")
        evidence = {}
        if provider is not None:
            if readout == "measured":
                evidence["readout"] = provider.readout_evidence(document, verifier_pin, lean_source)
        elif readout == "measured":
            evidence["readout"] = readout_overlay.bind_compiled_readout(policy, document, verifier_pin=verifier_pin,
                                                                         lean_source=lean_source)
        else:
            need(document["schema"] == COHERENT_SCHEMA, "R:hybrid-readout", "a coherent hybrid needs a coherent export")
            _check_retained(fa, document)
        if provider is not None:
            evidence["lowerer"] = bind_lowerer(block, document, provider)
        digest = policy_digest(policy.to_json())
        if provider is None:
            need(policy_digest(policy_from_document(eng, document).to_json()) == digest, "R:hybrid-policy",
                 "the export's policy is not the priced policy")
        lp = board_lp(policy) if provider is None else provider
        cutoffs = _cutoffs_of(block, document)
        route, design = route_of(document), design_of(document)
        step3 = step3_of(document)
        _check_step3(block, step3)
        cmp_choice = (design or {}).get("comparator")
        need(route == DEFAULT_SCALED_ROUTE or (isinstance(cmp_choice, dict) and cmp_choice.get("backend") == "catalytic"),
             "R:cmp-route-without-catalytic",
             f"route {route} builds the a = -M member under a catalytic comparator family, and the design has none")
        derived = selection_of(document, cutoffs)
        if selection is not None:
            need(selection == derived, "R:hybrid-selection",
                 "the intake's comparator selection is not the one this document prints: "
                 + ", ".join(k for k in derived if selection.get(k) != derived[k]))

        hir = block["ir"]
        _check_templates(hir)
        uses_classic = any((c := cutoffs.cut(k)) is not None and c[0] == "classic" for k in CUT_SLOTS)
        need(any(t.get("name") == "classic_qft" for t in hir["templates"]) == uses_classic, "R:hybrid-ir",
             "the hybrid block carries classic_qft exactly when a slot takes the classic cut")
        entry = {"measured": "hybrid_round", "coherent": "shor_hybrid"}[readout]
        need(hir.get("entry") == entry and block["entry"]["template"] == entry, "R:hybrid-ir",
             f"the {readout} entry must be {entry!r}")
        hdoc = fa.pr.ir_v1.parse_doc(hir)
        for name in REFERENCE_SITES + BALANCED + RETAINED:
            need(name not in hdoc.templates, "R:hybrid-ir", f"the hybrid block ships its own {name!r}")
        X, Z = int(block["pools"]["X"]), int(block["pools"]["Z"])
        need((X, Z) == pool_need(lp, d, w), "R:hybrid-pools",
             f"pools {(X, Z)} are not the policy's CoreSitesFit need {pool_need(lp, d, w)}")

        import sympy as sp
        S = lambda s: sp.Symbol(s)
        if readout == "measured":
            wv = {"a": S("a"), "N": S("N"), "rounds": sp.Integer(xW), "j": S("j"), "yW": sp.Integer(d),
                  "workW": sp.Integer(w), "pX": sp.Integer(X), "pZ": sp.Integer(Z)}
            regs = {"ctrl": (1, 0), "y": (d, S("cap_y")), "work": (w, S("cap_work")), "flag": (1, 0)}
        else:
            wv = {"a": S("a"), "N": S("N"), "xW": sp.Integer(xW), "yW": sp.Integer(d), "workW": sp.Integer(w),
                  "pX": sp.Integer(X), "pZ": sp.Integer(Z)}
            regs = {"x": (xW, S("cap_x")), "y": (d, S("cap_y")), "work": (w, S("cap_work")), "flag": (1, 0)}
        census, cores, extra = walk(hdoc, entry, wv, regs)
        need(len(cores) == 1, "R:hybrid-ir", f"the entry walks {len(cores)} cores, expected one per round")
        walked = walked_sites(cores[0])
        emitted = block["census"]["sites"]
        listed = tuple((s["template"], s["xw"], s["zw"], s.get("t"), None, bool(s["adjoint"])) for s in emitted)
        need(len(walked) == len(listed) and all(a[:4] == b[:4] and a[5] == b[5] for a, b in zip(walked, listed)),
             "R:hybrid-census", "the walked core is not the block's site list, position by position")
        sites = tuple(Site(s["slot"], s["family"], int(s["step"]), s["template"], int(s["xw"]), int(s["zw"]),
                           bool(s["adjoint"]), s.get("t"), wk[4]) for s, wk in zip(emitted, walked))
        expect = expected_sites(d, w, 0, balanced=True, cutoffs=cutoffs, pools=(X, Z), step3=step3)
        need(sites == expect, "R:hybrid-census",
             f"the block's site list is not the closed form {'hybridRowsFlag' if step3 != DEFAULT_STEP3 else 'hybridRows'}"
             "(d, w, 0) of its provider, slot by slot"
             + next((f" (first difference at {i}: {a} vs {b})" for i, (a, b) in enumerate(zip(sites, expect)) if a != b), ""))
        rows = grouped(sites)
        listed_rows = [{k: v for k, v in r.items() if k != "caps"} for r in rows]
        need(listed_rows == block["census"]["grouped"], "R:hybrid-census", "the grouped census is not the site list's")
        ops = core_ops(d, w, step3)
        need(block["census"]["ops"] == ops, "R:hybrid-census", f"the skeleton {block['census']['ops']} is not {ops}")
        rounds_mult = 1 if readout == "measured" else xW
        need(_int(census.h) == rounds_mult * ops["H"] + (0 if readout == "measured" else xW)
             and _int(census.x) == rounds_mult * ops["X"] + (0 if readout == "measured" else 1)
             and _int(census.cnot) == rounds_mult * ops["CNOT"] and _int(census.toffoli) == rounds_mult * ops["Toffoli"]
             and not census.add_scaled and not census.negate,
             "R:hybrid-census", "the walked leaf ops are not the skeleton")
        grad = Counter({(int(n), 0): k * rounds_mult for n, k in [(g["n"], g["calls"]) for g in ops["phase_gradient"]]})
        walked_grad = Counter({(_int(k[1]), 0): _int(v) for k, v in census.sites.items() if k[0] == "phase_gradient"})
        need(walked_grad == grad and not extra, "R:hybrid-census", "the walked phase gradients are not the skeleton's")
        if readout == "coherent":
            iq = Counter({k: v for k, v in census.sites.items() if k[0] == "qft" and _int(k[1]) == xW})
            need(sum(_int(v) for v in iq.values()) == 1 and block["entry"].get("outside_core", {}).get(
                "exponent_iqft", {}).get("xw") == xW, "R:hybrid-ir", "the coherent entry needs one exponent IQFT")
        recorded = block.get("balanced_sites_2048")
        split = balanced_split_record(lp, rows)
        if recorded is not None:
            need(sorted(map(json.dumps, recorded)) == sorted(json.dumps(s, sort_keys=True) for s in split),
                 "R:hybrid-balanced", f"the balanced-split record {recorded} is not the engine's {split}")
        terms = timeline(lp, rows)
        if "timeline" in block:
            need(block["timeline"].get("terms") == terms, "R:hybrid-timeline", "the block's timeline is not CoreTerms")
        static = static_layout(lp, d, w, X, Z, xW=None if readout == "measured" else xW)
        if "static" in block:
            need(block["static"].get("total", static["total"]) == static["total"], "R:hybrid-static",
                 "the block's static layout is not the port's")
    except (KeyError, TypeError, AttributeError, RecursionError, IndexError) as error:
        raise HybridRefused(f"R:hybrid-malformed: malformed hybrid export: {error!r}") from error
    except fa.pr.ir_v1.IRv1Error as error:
        raise HybridRefused(f"R:hybrid-ir: {error}") from error
    b = Bound(readout, block["provider"], d, w, xW, xW, (X, Z), cutoffs, sites, rows, ops, terms, static,
              int(pp_provider.of(lp).qft_peak(xW, _impl())) if readout == "coherent" else None, split,
              design=design, scaled_route=route, selected=True, step3=step3)
    b.evidence = {**evidence, "selection": {k: v for k, v in derived.items() if k != "hybrid"}, "irSha256": sha256_hex(block["ir"]), "censusSha256": census_sha256(rows),
                  "documentSha256": sha256_hex(document), "policyDigest": digest,
                  "sourceSha256": sha256(lean_source).hexdigest(), "verifierPin": verifier_pin}
    return b


# ============================================================================ selectiveKick hooks
SELECTIVE_KICK_STEPS = {"R2": "step2", "P4ab": "step4"}
SELECTIVE_KICK_REFUSED_TAGS = {"R1": "Step 1", "R5": "Step 5", "P3": "Step 3 has no PhaseBackend step"}


def selective_kick_inventory(lp, rows) -> Dict[str, Any]:
    """The rows a selectiveKick overlay would kick (Steps 2/4 only; on the hybrid root R2 and P4a/P4b), enumerated AFTER
    the balanced expansion, and the rows it must refuse by name. A hook only: nothing here prices a kick."""
    kick, refused = [], []
    for r in pp_rows(rows):
        tag = PP_SLOT_TAG[r["slot"]]
        if tag in SELECTIVE_KICK_STEPS:
            plain = expand_balanced(lp, (r["template"], r["xw"], r["zw"], *r["caps"])) if r["template"] in BALANCED \
                else (((r["template"], r["xw"], r["zw"]), 1),)
            kick.append({"slot": r["slot"], "tag": tag, "step": SELECTIVE_KICK_STEPS[tag], "perRound": r["perRound"],
                         "plainSites": [{"site": s[0], "xw": s[1], "zw": s[2], "count": m} for s, m in plain]})
        else:
            refused.append({"slot": r["slot"], "tag": tag, "reason": SELECTIVE_KICK_REFUSED_TAGS.get(tag, tag)})
    return {"kick": kick, "refused": refused}


def bind_tree_hybrid(pp, document, *, lean_source: bytes = b"") -> Bound:
    """`bind_compiled_hybrid` for a tree submission's printed document: its `hybrid` block (ForShor
    `HRSHybrid.lowererExtension` at `PhaseProductLowerer.ofTree`) checked against the tree's own provider, and its
    `lowerer` record (the hybrid's theorems, read at that lowerer) bound as printed (`bind_lowerer`)."""
    from .comparator_overlay import VERIFIER_PIN
    return bind_compiled_hybrid(pp.policy, document, verifier_pin=VERIFIER_PIN, lean_source=lean_source, provider=pp)
