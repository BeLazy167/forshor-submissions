"""forshor_aqft's approximate-QFT driver (`FourierChoice` per role) on the reference multiplication, priced on
the measured (semiclassical) run.

This module does not grant publication authority by itself and is NOT an epoch input (it lives in `export_v2` for the
reason `qft_overlay` does). It edits neither overlay it composes: `readout_overlay` (a cross-repository byte pin) and
`comparator_overlay` (whose `leading_cost`, `ct_bound` and `node_sizes` it reuses) are imported, never edited.

WHAT IS PRICED
-----------------------------------------------------------------------------------------------------
The compiled document's `submitted_aqft_driver` (`forshor.aqft-driver/v1`, printed by ForShor's
`Shor.AqftDriver.attest`) names one choice per Fourier ROLE of the reference multiplication:

  work       Step 1 inverse QFT and Step 5 QFT on the work register (2 calls per round, the `work` family's site)
  dataCarry  Step 2 QFT and inverse QFT on data + carry (2 calls per round, the `data` family's site)
  scratch    the four Step 4 transforms on the scratch register

with `exact` (absent), `classic m`, `directCT t` or `arithmeticCT t`. The Lean side (forshor-hrs-hybrid
`integration/AqftDriver.lean`, `integration/AqftReferencePeak.lean`) proves, for any `PhaseProductLowerer` (a band policy
`P` is `ofPolicy P`, a tree `t` of it `ofTree P t`), the core's error `aqftLowSpec`
(`2 eps_work + 2 eps_dataCarry + 4 eps_scratch + stepErr 1600 eta`), its peak `aqftCore_fact`
(`|L| + aqftModMulPeak`) and both seams into the measured loop (`aqftMeasured_dist`, `aqftMeasured_fact`).
Priced on the measured run and (`measured=False`, Lean `aqftCoherent_dist`/`aqftCoherent_fact`) on the coherent
chain. Priced here: every role with `classic m` or `directCT t` (`aqftCore_factS`: the scratch role's Step-4 product absorbs the
qubit Step 3 leaves live), and `arithmeticCT t` on every role (`aqftCore_factA`; on scratch `aqftCore_factAll`, the table
started on the pool qubit Step 3 leaves live: `tableCT_reserve_prelive`), its middles the policy's products on the
register's reserve, priced as the hybrid's `approx_qft(w, t)`. UNCHECKED PREMISE: the Lean judgments assume
forshor_aqft's `ReserveFits` for an `arithmeticCT` role (its table fits the register's reserve); nothing checks it. Beside a full-run QFT design on the other families (item 6): the design's census
patch is `qft_overlay.price_design`'s, started from the driver's census, and the pool is divided ONCE with both ledgers
carved (`joint_division`; a design family on a driver role is `R:aqft-stacked`, a catalytic phase-product step in the
design `R:aqft-catalytic-step`).

THE CENSUS PATCH
-----------------------------------------------------------------------------------------------------
Starting from `readout_overlay.project`'s measured census (the exponent IQFT removed, the feed-forward phases added),
each approximated role's native site `PolicyQFT(w)` (cross-checked against its frozen coherent part, as
`qft_overlay.price_design` does) is replaced, at every one of its `count = 2 * rounds` calls, by:

  directCT t   ApproxQFT's `leadingPlan`: `comparator_overlay.leading_cost(w, t)` (the hybrid's `leading_qft`)
  classic m    ApproxQFT's `truncPlan`: at each split node of size s = l + r the cross pairs (i, j), i < l, j < r of
               order s - i - j <= m (`truncPairs`), each a direct controlled phase of reduced denominator
               2^(s - 1 - i - j); priced as the board prices one (`leading_cost`'s rule): one And (4 T), plus 1 T at
               denominator 4, plus one rotation from denominator 8 on. The kept-pair total equals Lean's
               `truncCPCount w m` (checked).

THE ERROR LEDGER (sigma operator norm, carved from the pool)
-----------------------------------------------------------------------------------------------------
  allowance = sum over approximated roles of count * bound(w),  bound = ctBound (directCT) or truncBound (classic),
              the exact rationals of `FourierChoice.bound` (`min 2 (44/7 tail)`)
  pool      = ROTATION_FRACTION * delta;  rest = pool - allowance (refused when <= 0)
  eps       = rest / R',  T = TBase' + R' * ts_per_rotation_eps(eps)
at every delta the boards publish (as the hybrid's cuts are); a delta whose pool the allowance does not fit
is refused by name (`R:aqft-budget`), never priced at the default.

THE QUBITS
-----------------------------------------------------------------------------------------------------
The Lean peak (`aqftModMulPeak`) is ForShor's eight-phase timeline with the work/data QFT entries replaced by 0 (the
direct-phase circuits act on the active register only). The T convention above realises each controlled phase with one
And temporary, so the priced site is charged 1 qubit (`qft_overlay.site_excess`): the qubit count is
`readout_overlay`'s measured count plus whatever that adds over its peak extra (nothing where a phase product sets the
peak). `leanPeakExtra` reports the proved term beside it.

ON THE HYBRID
-----------------------------------------------------------------------------------------------------
With `submitted_comparator = "HRS-PP-hybrid"` the driver's roles are realised in the hybrid's slots (ForShor's
`AqftDriver.mergeInto`; Lean `aqftHybridLowCore`, `aqftHybridMeasured_dist`/`_fact`): `work` in t1 and t5, `dataCarry`
in t2, `directCT t` as the `leading_bit` cut, `arithmeticCT t` as the `truncated` cut (the leading-bit CT with the
policy's products), `classic m` as the `classic` cut (template `classic_qft`, ApproxQFT's truncPlan; census label
`Hybrid.Template.classicQft`, `classicCensus_2347`). ForShor emits the hybrid block with those cuts. `fold_into_hybrid` returns the document with
`submitted_hybrid_approx_ct` restated as that union, so the hybrid route (`hybrid_census`, `comparator_overlay`) binds
and prices it exactly as it prices the same cuts declared directly (both learned the `classic` cut for the driver: the
`classic_qft` template, priced by `classic_cost` and bounded by `trunc_bound` below). `scratch` is refused there by
ForShor's name (`R:aqft-hybrid-scratch`), and a driver role on a slot the submission already cuts by `R:aqft-stacked`.

The default (no driver) never reaches this module: `pricing.price_views` calls it only when a driver is bound.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from typing import Any, Dict, Optional, Tuple

from . import comparator_overlay, engine, epoch, pp_provider, qft_overlay, readout_overlay
from .canon import epoch_of
from .mapping import DELTA_VALUES

EPOCH = "ab1f8887b1b50e56"
RULE = "aqft-driver-v1"
MODE = "semiclassical-readout-with-aqft-driver"
#: The coherent run's mode (`project(..., measured=False)`): the driver on ForShor's coherent chain of multiplications.
COHERENT_MODE = "coherent-with-aqft-driver"
SCHEMA = "forshor.aqft-driver/v1"
KEY = "submitted_aqft_driver"
ROLES = ("work", "dataCarry", "scratch")
#: The `qft_overlay` family whose site each role's transforms occupy.
ROLE_FAMILY = {"work": "work", "dataCarry": "data", "scratch": "scratch"}
CALLS_PER_ROUND = {"work": 2, "dataCarry": 2, "scratch": 4}
CHOICES = {"classic": "m", "directCT": "t", "arithmeticCT": "t"}
#: The choices priced on the reference core (the Lean peak's cells): every choice on every role (`aqftCore_factAll`).
#: UNCHECKED PREMISE: for `arithmeticCT t` the Lean judgments assume forshor_aqft's `ReserveFits` (the
#: table fits the register's reserve); neither ForShor nor this rule checks it.
REFERENCE_CHOICES = ("classic", "directCT", "arithmeticCT")
COEFF = Fraction(44, 7)


class AqftOverlayRefused(ValueError):
    """A driver this rule will not price. It is never priced at the default."""


def _refuse(cls, message):
    raise AqftOverlayRefused(f"{cls}: {message}")


def _require(condition, cls, message):
    if not condition:
        _refuse(cls, message)


#: What the theorems in a result's `lean` are proved over: the submission's phase-product lowerer, whichever it is.
LEAN_OVER = "the submission's phase-product lowerer (ofPolicy P for a band policy, ofTree P t for a tree)"


def rule_fingerprint():
    return sha256(Path(__file__).read_bytes()).hexdigest()


def component_rules():
    return {"readout": readout_overlay.rule_fingerprint(), "comparator": comparator_overlay.rule_fingerprint(),
            "qft": qft_overlay.rule_fingerprint()}


# ----------------------------------------------------------------------------- the declaration
def parse_driver(body: Any) -> Dict[str, Tuple[str, int]]:
    """`{role: (choice, parameter)}` for the approximated roles of a printed `forshor.aqft-driver/v1` object. ForShor
    prints only non-exact roles, so an empty driver is malformed (it would have printed nothing)."""
    _require(isinstance(body, dict) and body.get("schema") == SCHEMA, "R:aqft-format",
             f"{KEY} is not a {SCHEMA} object: {body!r}")
    extra = sorted(set(body) - {"schema", *ROLES})
    _require(not extra, "R:aqft-format", f"{KEY} names unknown keys {extra}")
    out = {}
    for role in ROLES:
        if role not in body:
            continue
        v = body[role]
        _require(isinstance(v, dict) and v.get("choice") in CHOICES, "R:aqft-format",
                 f"{KEY}.{role} is not a choice object: {v!r}")
        p = CHOICES[v["choice"]]
        _require(set(v) == {"choice", p}, "R:aqft-format", f"{KEY}.{role} must carry exactly 'choice' and {p!r}")
        _require(type(v[p]) is int and v[p] >= 1, "R:aqft-parameter",
                 f"{KEY}.{role}: {p} = {v[p]!r} is not a positive integer (forshor_aqft's ParameterOK)")
        out[role] = (v["choice"], v[p])
    _require(out, "R:aqft-format", f"{KEY} approximates no role; ForShor prints no key for the all-exact driver")
    return out


def check_reference(driver: Dict[str, Tuple[str, int]]) -> None:
    """The cells the Lean peak covers on the reference core, the rest refused by ForShor's names."""
    for role, (choice, _p) in driver.items():
        _require(choice in REFERENCE_CHOICES, "R:aqft-format", f"{role}: unknown choice {choice!r}")


# ----------------------------------------------------------------------------- per-call cost and bound
def classic_pairs(n: int, m: int) -> Dict[int, int]:
    """`{reduced exponent d: kept pairs}` of `truncPlan(n, m)`: per split node of size s = l + r (l = s // 2), the cross
    pairs (i, j), i < l, j < r, of order s - i - j <= m; pair (i, j) has reduced denominator 2^(s - 1 - i - j)."""
    out: Dict[int, int] = {}
    for s, k in comparator_overlay.node_sizes(n).items():
        l, r = s // 2, s - s // 2
        for q in range(max(0, s - m), l + r - 1):
            c = comparator_overlay._pairs_at(l, r, q)
            if c:
                out[s - 1 - q] = out.get(s - 1 - q, 0) + k * c
    return out


def trunc_cp_count(n: int, m: int) -> int:
    """Lean's `truncCPCount n m = orderSum n (k <= m)`: sum over d < n - 1 of (n - 1 - d) [d + 2 <= m]."""
    return sum(n - 1 - d for d in range(n - 1) if d + 2 <= m)


def classic_cost(n: int, m: int) -> Tuple[int, int]:
    """(T_base, rotations) of `classic(n, m)`, priced per controlled phase as `comparator_overlay.leading_cost`."""
    pairs = classic_pairs(n, m)
    _require(sum(pairs.values()) == trunc_cp_count(n, m), "R:aqft-census",
             f"classic({n}, {m}): {sum(pairs.values())} kept pairs, Lean's truncCPCount is {trunc_cp_count(n, m)}")
    base = sum(4 * c for c in pairs.values()) + pairs.get(2, 0)
    rot = sum(c for d, c in pairs.items() if d >= 3)
    return base, rot


def trunc_bound(n: int, m: int) -> Fraction:
    """`truncBound n m = min 2 (44/7 truncTail n m)`, `truncTail = sum_{d < n-1} (n-1-d) [m < d+2] / 2^(d+2)`."""
    tail = sum((Fraction(n - 1 - d, 2 ** (d + 2)) for d in range(n - 1) if m < d + 2), Fraction(0))
    return min(Fraction(2), COEFF * tail)


def role_cost(choice: str, n: int, p: int, lp=None, negate: Optional[str] = None) -> Tuple[int, int]:
    """(T_base, rotations) of one call. `arithmeticCT t` is forshor_aqft's `tableCT`: the leading-bit plan whose split
    middles are the policy's phase products of the high-bit views (Lean `tableMiddle_eq`: the hybrid's `policyProduct`),
    priced as the hybrid prices its `approx_qft(n, t)` (`comparator_overlay._approx_split`, the engine's own products)."""
    if choice == "classic":
        return classic_cost(n, p)
    if choice == "directCT":
        return comparator_overlay.leading_cost(n, p)
    _require(lp is not None and negate is not None, "R:aqft-census", "an arithmeticCT price needs the policy")
    return comparator_overlay._approx_split(lp, n, p, negate)


def role_bound(choice: str, n: int, p: int) -> Fraction:
    return trunc_bound(n, p) if choice == "classic" else comparator_overlay.ct_bound(n, p)


# ----------------------------------------------------------------------------- the price
def project(policy, coherent, driver_body, design=None, measured=True) -> Dict[str, Any]:
    """Price `policy`'s run (a band policy or a PhaseProduct provider, `pp_provider`) with the driver, from the frozen detailed coherent result: the MEASURED run (from
    `readout_overlay.project`'s census) by default, the COHERENT run (from the coherent census itself, the exponent IQFT
    kept; Lean `aqftCoherent_dist`, `aqftCoherent_fact`) with `measured=False`."""
    eng = engine.load()
    fa = eng.fullalg
    _require(epoch_of(epoch.model_of()) == EPOCH, "R:aqft-epoch",
             f"the aqft driver rule is qualified against engine model {EPOCH} only")
    _require(coherent["n"] == fa.HERO_N and coherent["width_rule"] == "exact"
             and coherent["negate"] == fa.HEADLINE.negate and coherent["delta"] in DELTA_VALUES.values(),
             "R:aqft-reference", "the aqft driver rule requires the current exact reference price")
    _require("parts" in coherent and coherent["parts"], "R:aqft-reference", "needs the per-part census (detail=True)")
    driver = parse_driver(driver_body)
    check_reference(driver)
    plan = design_plan(driver, design, measured)
    # Priced at every delta (as the hybrid's cuts are): the driver is a construction of the run's transforms,
    # not a QFT design; a delta whose pool its allowance does not fit is refused below (`R:aqft-budget`).
    delta_key = next(k for k, v in DELTA_VALUES.items() if v == coherent["delta"])
    delta_exact = Fraction(delta_key)

    if measured:
        start = readout_overlay.project(policy, coherent)
        base, rotations, rounds = int(start["TBase"]), int(start["rotations"]), int(start["rounds"])
        start_qubits, start_peak = int(start["qubits"]), start["peakExtra"]
    else:
        # The coherent chain: one controlled multiplication per exponent bit (xW of them), the coherent census as is.
        start = None
        base, rotations, rounds = int(coherent["T_base"]), int(coherent["rotations"]), int(coherent["widths"]["xW"])
        start_qubits, start_peak = int(coherent["qubits_peak"]), coherent["peak_extra"]
    # The run's PhaseProduct (`pp_provider`): a band policy's L2Q policy, or a tree's own recursion.
    lp = pp_provider.of(policy)
    spec = fa.HEADLINE.with_(negate=coherent["negate"])
    families = [ROLE_FAMILY[r] for r in driver]
    sites = qft_overlay._family_sites(fa, coherent, families)
    roles, allowance = {}, Fraction(0)
    for role, (choice, p) in driver.items():
        w, count, row = sites[ROLE_FAMILY[role]]
        _require(count == CALLS_PER_ROUND[role] * rounds, "R:aqft-census",
                 f"{role}: {count} QFT calls at width {w}, expected {CALLS_PER_ROUND[role]} per round x {rounds} rounds")
        exact = lp.qft_cost(w, spec)
        scaled = exact.scale(count)
        _require(int(row["rotations"]) == scaled.rot and row["T"] == scaled.base + scaled.rot * coherent["T_per_rotation"],
                 "R:aqft-census", f"{role}: the coherent part at width {w} disagrees with PolicyQFT({w})")
        b1, r1 = role_cost(choice, w, p, lp, coherent["negate"])
        bound = role_bound(choice, w, p)
        base += (b1 - int(exact.base)) * count
        rotations += (r1 - int(exact.rot)) * count
        allowance += bound * count
        roles[role] = {"choice": choice, ("m" if choice == "classic" else "t"): p, "family": ROLE_FAMILY[role],
                       "width": w, "calls": count, "exactTBase": int(exact.base), "exactRotations": int(exact.rot),
                       "TBase": b1, "rotations": r1, "boundPerCall": str(bound),
                       "boundRule": "truncBound" if choice == "classic" else "ctBound"}
    _require(base >= 0 and rotations >= 1, "R:aqft-census", f"invalid census (T_base={base}, rotations={rotations})")
    pool = Fraction(fa.sc.ROTATION_FRACTION) * delta_exact
    # A direct-phase site holds one And temporary at a time; a table site its products' peak (`approxQftPeak P t`, the
    # Lean term `roleTerm` of `arithmeticCT t`; `hybrid_census.approx_qft_peak`).
    site_term = {r: (comparator_overlay.hc.approx_qft_peak(lp, sites[ROLE_FAMILY[r]][0], p) if c == "arithmeticCT" else 1)
                 for r, (c, p) in driver.items()}
    workspace = {ROLE_FAMILY[r]: site_term[r] for r in driver}
    joint = None
    if plan:
        # Item 6: the design's census patch and per-family entries from `qft_overlay.price_design` itself, started from
        # the driver's census; then ONE division of the pool with both ledgers carved (`joint_division`).
        joint = qft_overlay.price_design(policy, coherent, plan, base=base, rotations=rotations, peak_extra=start_peak,
                                         refuse=lambda m: _refuse("R:aqft-design", m),
                                         skip_width=rounds if measured else None)
        if joint["identity"]:
            joint = None                       # every family native: nothing substituted, the driver's own price
        else:
            base, rotations = int(joint["TBase"]), int(joint["rotations"])
            workspace.update(design_workspace(joint))
    div = joint_division(pool, delta_exact, rotations, allowance, joint)
    eps, rate, rest, prep_t = div["eps"], div["rate"], div["rest"], div["prepT"]

    timeline = qft_overlay._site_extras(fa, policy, coherent, measured)
    lean = dict(timeline)
    for role, (c, _p) in driver.items():
        lean[ROLE_FAMILY[role]] = site_term[role] if c == "arithmeticCT" else 0
    extra = qft_overlay.site_excess(timeline, start_peak, workspace, lambda c, msg: _require(c, "R:aqft-qubits", msg))
    catalyst_qubits = joint["catalystQubits"] if joint else 0
    run = "measured" if measured else "coherent"
    out = {
        "mode": MODE if measured else COHERENT_MODE, "pricingRule": RULE, "ruleSha256": rule_fingerprint(),
        "componentRules": component_rules(),
        "epoch": EPOCH, "T": base + rotations * rate + prep_t, "TBase": int(base), "rotations": int(rotations),
        "tPerRotation": rate, "eps": eps, "rounds": rounds, "roles": roles,
        # The census the driver starts from: the measured readout's (`readout_overlay.project`) or the coherent run's own.
        "readoutTBase": int(start["TBase"]) if start else int(coherent["T_base"]),
        "readoutRotations": int(start["rotations"]) if start else int(coherent["rotations"]),
        "budget": {"delta": delta_key, "pool": str(pool), "allowance": str(allowance), "synthesisBudget": str(rest),
                   "ledger": {"qftApproximation": qft_overlay._upper_float(allowance), "synthesis": float(rest)}},
        "peakExtra": start_peak, "leanPeakExtra": max(lean.values()), "readoutQubits": start_qubits,
        "workspaceQubits": extra, "qubits": start_qubits + catalyst_qubits + extra,
        "lean": ({"error": "Hybrid.aqftLowSpec / aqftMeasured_dist",
                  "peak": "Hybrid.AqftPeak.aqftCore_factAll / aqftMeasured_factAll"}
                 if measured else
                 {"error": "Hybrid.aqftLowSpec / aqftCoherent_dist",
                  "peak": "Hybrid.AqftPeak.aqftCore_factAll / aqftCoherent_factAll"}) | {"over": LEAN_OVER},
        "tNote": f"T = TBase + rotations * tPerRotation, TBase/rotations the {run} census with each approximated role's "
                 "PolicyQFT(w) replaced at all its calls; tPerRotation divides (pool - allowance) over rotations",
        "qubitsNote": f"the {run} circuit's qubits plus whatever one And temporary at an approximated QFT site adds over "
                      "its peak extra (leanPeakExtra is the timeline with those sites at 0)",
    }
    if joint is not None:
        out["design"] = design_block(joint, div, allowance, delta_key, pool)
        out["tNote"] = (f"T = TBase + rotations * tPerRotation + design.catalyst.T: the {run} census with each approximated "
                        "role's PolicyQFT(w) replaced (the driver) and each designed family substituted (qft_overlay."
                        "price_design); tPerRotation divides the pool less BOTH ledgers (the driver's allowance, the "
                        "families' allowances) and the gradient's preparation once over that joint total")
        out["qubitsNote"] += "; plus the design's catalyst register and its sites' workspace (qft_overlay.site_excess)"
        out["budget"]["synthesisBudget"] = str(rest)
        out["budget"]["ledger"]["synthesis"] = float(rest)
    return out


# ----------------------------------------------------------------------------- beside a full-run QFT design (item 6)
def design_plan(driver: Dict[str, Tuple[str, int]], design, measured: bool):
    """`qft_overlay`'s plan of a full-run QFT design priced beside the driver, `{}` for none. The value rules are
    `qft_overlay.parse_design`'s (on the measured run `readout_qft_overlay.check_design_under_readout`'s, which also
    refuses `exponent`); a designed (non-native) family on a role the driver approximates is refused by name
    (`R:aqft-stacked`, ForShor's `aqftNotStacked`): the same transforms built twice. Across families they combine.
    A catalytic phase-product step is refused by name (`R:aqft-catalytic-step`, ForShor's `aqftCatalyticStep`): the
    plan holds families only, so a step left in the design would otherwise be dropped from the price unseen."""
    if design is None:
        return {}
    from . import phase_overlay, readout_qft_overlay
    steps = [s for s in phase_overlay.STEPS if hasattr(design, "get") and phase_overlay.is_catalytic_step(design.get(s))]
    _require(not steps, "R:aqft-catalytic-step",
             f"an approximate-QFT driver beside the catalytic phase-product step(s) {steps}: the steps and the driver "
             "each divide the run's synthesis pool by their own rule, and the two are not priced together")
    try:
        plan = readout_qft_overlay.check_design_under_readout(design) if measured else qft_overlay.parse_design(design)
    except qft_overlay.QftOverlayRefused as error:
        _refuse("R:aqft-design", str(error))
    for role in driver:
        f = ROLE_FAMILY[role]
        _require(f not in plan or plan[f][:2] == ("ross_selinger", "exact"), "R:aqft-stacked",
                 f"the driver's {role} role and the design's {f!r} family ({plan.get(f)!r}) build the same transforms")
    return plan


def design_workspace(joint: Dict[str, Any]) -> Dict[str, Optional[int]]:
    """The designed families' site workspace as `qft_overlay.site_excess` takes it (`price_design`'s own rule): a catalytic
    family its merged additions' temporaries, a Ross-Selinger band None (max(native, 1))."""
    return {f: (e["workspaceQubits"] if e["construction"] == "bandedMerged" else None)
            for f, e in joint["families"].items() if e["construction"] != "native"}


def joint_division(pool: Fraction, delta_exact: Fraction, rotations: int, allowance: Fraction,
                   joint: Optional[Dict[str, Any]]) -> Dict[str, Any]:
    """THE one division of the pool. Carved first: the driver's allowance and, beside a design, the families' allowances
    (`price_design`'s entries) and the gradient's preparation by `qft_overlay.PREP_RULE`
    (min(pool / 10, (pool - allowances) / 2) when a catalyst exists); the rest is divided once over the joint rotation
    total. `price_design`'s own division (which cannot see the driver's allowance) is not used. The ledger -- the driver's
    Lean bounds, the families' exact band bounds (`qft_overlay.band_error`), the preparation and the synthesis spent --
    must fit the pool."""
    fa = engine.load().fullalg
    designed = {} if joint is None else {f: e for f, e in joint["families"].items() if e["construction"] != "native"}
    claimed = sum((Fraction(e["allowance"]) for e in designed.values()), Fraction(0))
    bounds = sum((qft_overlay.band_error(e["width"], e["count"], e["kMax"] + 1) for e in designed.values()), Fraction(0))
    catalysed = bool(joint and joint["catalysed"])
    prep = min(pool / 10, (pool - allowance - claimed) / 2) if catalysed else Fraction(0)
    rest = pool - allowance - claimed - prep
    _require(rest > 0, "R:aqft-budget", f"the driver's allowance {float(allowance)!r} and the design's {float(claimed)!r} "
                                        f"leave no synthesis budget out of the pool {float(pool)!r}")
    eps = qft_overlay._lower_float(rest / rotations)
    rate = fa.sc.ts_per_rotation_eps(eps)
    ledger = allowance + bounds + prep + rotations * Fraction(eps)
    _require(ledger <= pool <= delta_exact, "R:aqft-budget", f"ledger {float(ledger)!r} exceeds the pool")
    prep_t, catalyst = 0.0, None
    if catalysed:
        cs, _cat = qft_overlay._catalysis()
        b = joint["catalyst"]["b"]
        _require(b >= qft_overlay.B_MIN and 0 < prep / (b - 3) < 1, "R:aqft-design",
                 f"a catalyst of {b} qubits against a preparation budget of {float(prep)!r}")
        prep_t = float(cs.catalyst_prep_T(b, float(prep)))
        _require(prep_t > 0.0, "R:aqft-design", f"catalyst_prep_T({b}) is {prep_t!r}")
        catalyst = {**joint["catalyst"], "prepBudget": str(prep), "prepT": prep_t, "T": prep_t}
    return {"eps": eps, "rate": rate, "rest": rest, "prep": prep, "prepT": prep_t, "claimed": claimed, "bounds": bounds,
            "catalyst": catalyst}


def design_block(joint: Dict[str, Any], div: Dict[str, Any], allowance: Fraction, delta_key: str,
                 pool: Fraction) -> Dict[str, Any]:
    """The design half of a joint price, in `qft_overlay.project`'s per-family shape, with the joint division's numbers
    (one T, one rate) and its budget naming both ledgers."""
    budget = {"delta": delta_key, "pool": str(pool), "allowances": str(div["claimed"]), "driverAllowance": str(allowance),
              "prepBudget": str(div["prep"]), "synthesisBudget": str(div["rest"]), "prepRule": qft_overlay.PREP_RULE,
              "bandRule": qft_overlay.BAND_RULE,
              "ledger": {"qftApproximation": qft_overlay._upper_float(div["bounds"]),
                         "driverApproximation": qft_overlay._upper_float(allowance),
                         "gradientPrepare": float(div["prep"]), "synthesis": float(div["rest"])}}
    return {"pricingRule": qft_overlay.RULE, "ruleSha256": qft_overlay.rule_fingerprint(),
            "T": joint["TBase"] + joint["rotations"] * div["rate"] + div["prepT"], "TBase": joint["TBase"],
            "rotations": joint["rotations"], "tPerRotation": div["rate"], "eps": div["eps"],
            "families": joint["families"], "substituted": joint["substituted"], "catalysed": joint["catalysed"],
            "catalyst": div["catalyst"], "identity": joint["identity"], "budget": budget,
            "catalystQubits": joint["catalystQubits"], "workspaceQubits": joint["workspaceQubits"]}


# ----------------------------------------------------------------------------- the hybrid
APPROX_CT_KEY = "submitted_hybrid_approx_ct"
APPROX_CT_SCHEMA = "forshor.hybrid-approx-ct/v2"
HYBRID_SLOTS = {"work": ("t1", "t5"), "dataCarry": ("t2",)}
HYBRID_CUT = {"directCT": "leading_bit", "arithmeticCT": "truncated", "classic": "classic"}


def hybrid_cuts(driver: Dict[str, Tuple[str, int]]) -> Dict[str, Dict[str, Any]]:
    """`{slot: {"cut", "t"}}` of the driver on the hybrid (ForShor's `AqftDriver.hybridCuts`)."""
    _require("scratch" not in driver, "R:aqft-hybrid-scratch",
             "the hybrid has no scratch register, so the scratch role names no transform")
    out = {}
    for role, (choice, p) in driver.items():
        for slot in HYBRID_SLOTS[role]:
            out[slot] = {"cut": HYBRID_CUT[choice], "t": p}
    return out


def fold_into_hybrid(document: Dict[str, Any]) -> Dict[str, Any]:
    """The hybrid document with the driver's cuts restated in `submitted_hybrid_approx_ct` (a disjoint union with the
    submission's own cutoffs), so the hybrid route binds the cuts ForShor emitted. A document without the driver is
    returned unchanged (the same object)."""
    if KEY not in document:
        return document
    _require(document.get("submitted_comparator") == "HRS-PP-hybrid", "R:aqft-format",
             "fold_into_hybrid is the hybrid's; the reference multiplication is priced by `project`")
    cuts = hybrid_cuts(parse_driver(document[KEY]))
    own = document.get(APPROX_CT_KEY)
    merged = dict(own) if own is not None else {"schema": APPROX_CT_SCHEMA}
    _require(merged.get("schema") == APPROX_CT_SCHEMA, "R:aqft-format", f"{APPROX_CT_KEY} is not {APPROX_CT_SCHEMA}")
    for slot, cut in cuts.items():
        _require(slot not in merged, "R:aqft-stacked",
                 f"the driver and {APPROX_CT_KEY} both build slot {slot}: two constructions of the same transform")
        merged[slot] = cut
    return {**document, APPROX_CT_KEY: merged}


# ----------------------------------------------------------------------------- the panel
#: The keys of a role in the panel block (`panel_block`), in order. The per-call bound is not carried: the site re-derives
#: it from the choice, the width and the parameter (`ctBound`, `truncBound`), as it does the hybrid's cuts.
ROLE_KEYS = ("role", "choice", "parameter", "family", "width", "calls", "exactTBase", "exactRotations", "TBase", "rotations")


def panel_block(result: Dict[str, Any]) -> Dict[str, Any]:
    """`fullRun.aqft`: the driver's price as a panel carries it (the site's `aqftSchema`), every number re-derivable from
    the block, the `readout` block beside it and the panel's coherent `parts`."""
    roles = []
    for role in ROLES:
        if role not in result["roles"]:
            continue
        r = result["roles"][role]
        roles.append({"role": role, "choice": r["choice"], "parameter": r["m" if r["choice"] == "classic" else "t"],
                      "family": r["family"], "width": r["width"], "calls": r["calls"], "exactTBase": r["exactTBase"],
                      "exactRotations": r["exactRotations"], "TBase": r["TBase"], "rotations": r["rotations"]})
    b = result["budget"]
    return {"mode": result["mode"], "pricingRule": result["pricingRule"], "ruleSha256": result["ruleSha256"],
            "epoch": result["epoch"], "T": result["T"], "TBase": result["TBase"], "rotations": result["rotations"],
            "tPerRotation": result["tPerRotation"], "eps": result["eps"], "rounds": result["rounds"], "roles": roles,
            "budget": {"delta": b["delta"], "pool": b["pool"], "allowance": b["allowance"],
                       "synthesisBudget": b["synthesisBudget"]},
            "peakExtra": result["peakExtra"], "leanPeakExtra": result["leanPeakExtra"],
            "readoutQubits": result["readoutQubits"], "workspaceQubits": result["workspaceQubits"],
            "qubits": result["qubits"],
            # item 6: present only beside a full-run QFT design (DESIGN_DELTA), so a driver-only panel is unchanged
            **({"design": result["design"]} if "design" in result else {})}


def driver_of_block(block: Dict[str, Any]) -> Dict[str, Any]:
    """The compiled `forshor.aqft-driver/v1` object a panel block was priced from (the archive index key)."""
    return {"schema": SCHEMA, **{r["role"]: {"choice": r["choice"], ("m" if r["choice"] == "classic" else "t"): r["parameter"]}
                                 for r in block["roles"]}}
