"""`submittedPrimitive := .catalyticB2` on the full order-finding board, on the frozen coherent engine.

This module does not grant publication authority by itself, and it is NOT an epoch input (it lives in `export_v2` for
the reason `qft_overlay` does). It edits no other module: `primitive_overlay` (the standalone boards),
`qft_overlay`, `readout_overlay`, `readout_qft_overlay` and `comparator_overlay` are imported and reused, never edited,
so every price without a primitive keeps its bytes and its rule fingerprint.

THE MODULE AND THE SEAM
-----------------------------------------------------------------------------------------------------
The module is `primitive_overlay`'s catalyticB2 (judgment discharged by `pytests/test_primitive_overlay.py`, cited,
not re-run): one phase-site rotation `Phase(t)` on a product bit is realised as a b-bit kick into a phase-gradient
catalyst, rounded to b bits (operator norm <= pi / 2^b per site), at a DETERMINISTIC worst-case T of
`AND_T (b - 3) + 1` (the full-width carry path; the three coarsest bits are Clifford + T), with b - 3 carry
temporaries while it runs. Its T is not an expectation, so it ranks. adaptiveB3 (a repeat-until-success probe atlas)
is not built on full runs: it is refused here by name (`R:exclusive`), as Lean's
`Shor.OptIn.exclusive` / `comparatorExclusive` refuse it.

The seam is where the module plugs into a full run:

  SITES        every rotation of a PhaseProduct leaf. On the reference run these are the Step 1/2/4/5 product parts and
               every NATIVE QFT part (`PolicyQFT` is recursive with policy phase-product twiddles and Hadamard leaves,
               so all its rotations are twiddle-product leaves). On the hybrid they are the census rows `qft`,
               `scaled_qft`, `approx_qft` (truncated CT, policy twiddles), `(c)phase_product` and the balanced
               products. NOT sites: a designed QFT family (its construction replaced the native template: a banded
               ladder's rotations are Draper CPhase rotations, a catalytic family has none), `leading_qft` (direct
               CPhase gates, no product), the hybrid's `phase_gradient` phases, and the measured readout's feed-forward
               phases. Those stay Ross-Selinger at the run's rate.
  GRADIENT     ONE phase-gradient register for the run, sized once: resolutions 1..b_f for the catalytic QFT families
               and routes (b_f = their `b`, as `qft_overlay` / `comparator_overlay` size it) and resolutions 4..b2 for
               B2, so G = max(b_f, b2) qubits when a catalytic family or route exists and b2 - 3 otherwise. B2 adds
               into the top b2 bits (exact on a wider register, as a merged addition uses the top m + 1 bits). It is
               prepared once: one PhaseGradientState(max(b_f, b2)) at `catalyst_prep_T`, from one prep budget.
  FRAME        the register and B2's b2 - 3 carries are fresh qubits, disjoint from the run's registers; the carries
               are live only at a phase site, so they are added to the term of every timeline site that holds a B2 site
               (an upper bound: the native term is that site's own peak), never per call and never twice.

THE POOL, DIVIDED ONCE (the `qft_overlay` / `comparator_overlay` rule, with B2's rounding as one more claim)
-----------------------------------------------------------------------------------------------------
  pool     = ROTATION_FRACTION delta
  claimed  = the QFT families' allowances (family totals) + the hybrid's b_CT + b_cmp
  prep     = min(pool / 10, (pool - claimed) / 2)                    (a catalyst always exists under B2)
  avail    = pool - claimed - prep > 0
  b2 share = avail / 2 when Ross-Selinger rotations remain (R_rs > 0), else avail; the rest is the synthesis budget
  b2       = the smallest b >= 4 with PI_UP S / 2^b <= b2 share     (S = the run's B2 sites; `primitive_overlay.uniform_b`'s
                                                                      rule on the run's own share)
  eps      = (avail - b2 share) / R_rs, rounded down
  T        = TBase' + S (AND_T (b2 - 3) + 1) + R_rs ts_per_rotation_eps(eps) + catalyst_prep_T(max(b_f, b2), prep)
  ledger   = sum allowances + b_CT + b_cmp + PI_UP S / 2^b2 + prep + R_rs eps <= pool

`TBase'` and the census are the existing overlays' own patched census (the design, the readout, the hybrid), taken
from them, never restated; only the pool division and the qubit total are re-done here.

SCOPE. The selector is the compiled `submitted_primitive` object (`forshor.primitive-selection/v1`, scope `pp`: the
PhaseProduct document is priced on the PhaseProduct board and on the full board). The reference run (coherent or
measured, with or without a QFT design) and the HRS-PP-hybrid (measured or coherent, every offered design, cut and
route). Designs stay at `mapping.DESIGN_DELTA` only; B2 alone is priced at every delta.

FAIL CLOSED. Every refusal is a `PrimitiveRefused` (a `ValueError`) whose message starts with its class.
"""
from __future__ import annotations

from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from typing import Any, Dict, Optional, Tuple

from . import engine, epoch, qft_overlay
from .canon import epoch_of
from .mapping import DELTA_VALUES, DESIGN_DELTA

EPOCH = "ab1f8887b1b50e56"
RULE = "full-board-primitive-b2-v1"
SELECTION_SCHEMA = "forshor.primitive-selection/v1"
PRIMITIVE_KEY = "submitted_primitive"
PI_UP = Fraction("3.14159265358979323846264338328")
B_MIN, B_MAX = 4, 64
#: The reference run's phase-product parts (the engine's own `site` names); native `qft` parts are sites too.
REFERENCE_PP_SITES = ("phase_product", "cphase_product", "balanced_phase_product", "balanced_cphase_product")
#: The hybrid census templates whose rotations are phase-product leaves.
HYBRID_B2_TEMPLATES = ("qft", "scaled_qft", "approx_qft", "phase_product", "cphase_product",
                       "balanced_phase_product", "balanced_cphase_product")
#: `policy_peak.modmul_phase_peaks`' eight phases: which hold a phase-product leaf (the Step 3 constant comparison, 4,
#: does not). The QFT phases are keyed by family name (`qft_overlay._site_extras`).
REFERENCE_PP_PHASES = (0, 3, 6, 7)
SITE_RULE = ("every PhaseProduct-leaf rotation: Step 1/2/4/5 products and every native QFT (twiddle products); a designed "
             "family, leading-bit CT, phase gradients and the feed-forward phases stay Ross-Selinger")
GRADIENT_RULE = ("one register: G = max(b_f, b2) with a catalytic family or route (resolutions 1..b_f and 4..b2), else "
                 "b2 - 3; prepared once as PhaseGradientState(max(b_f, b2))")
POOL_RULE = ("prep = min(pool/10, (pool - claimed)/2); avail = pool - claimed - prep; B2 takes avail/2 (all of it when no "
             "Ross-Selinger rotation remains); b2 = smallest b >= 4 with PI_UP S / 2^b <= its share")
QUBIT_RULE = ("base + max(native peak + design excess, every B2-bearing timeline term + (b2 - 3)) + G")


class PrimitiveRefused(ValueError):
    """A full-board primitive request this overlay will not price; never priced at the default."""

    @property
    def cls(self) -> str:
        return str(self).split(": ", 1)[0]


def refuse(cls: str, why: str):
    raise PrimitiveRefused(f"{cls}: {why}")


def need(condition, cls: str, why: str) -> None:
    if not condition:
        refuse(cls, why)


def rule_fingerprint():
    return sha256(Path(__file__).read_bytes()).hexdigest()


def component_rules():
    from . import comparator_overlay, primitive_overlay, readout_overlay, readout_qft_overlay
    return {"primitive": primitive_overlay.rule_fingerprint(), "qft": qft_overlay.rule_fingerprint(),
            "readout": readout_overlay.rule_fingerprint(), "readoutQft": readout_qft_overlay.rule_fingerprint(),
            "comparator": comparator_overlay.rule_fingerprint()}


def _fa():
    return engine.load().fullalg


def _spec():
    engine.load()
    from l2q_full.catalysis import spec
    return spec


# ============================================================================ the selector
def primitive_of(selection) -> str:
    """The primitive a compiled selector names; refuses anything but catalyticB2 on the full board."""
    need(isinstance(selection, dict) and set(selection) == {"schema", "scope", "backend"}
         and selection.get("schema") == SELECTION_SCHEMA and selection.get("scope") == "pp", "R:primitive-selector",
         f"expected exactly the attested PhaseProduct selector {{'schema': {SELECTION_SCHEMA!r}, 'scope': 'pp', "
         f"'backend': ...}}; got {selection!r}")
    backend = selection["backend"]
    if backend == "adaptive-b3":
        refuse("R:exclusive", "adaptiveB3 on the full order-finding board: its T is an expected count "
                              "(tExpectedAdaptive), and it is not built on full runs (Lean's "
                              "Shor.OptIn.exclusive / comparatorExclusive). It stays a standalone-board primitive")
    need(backend == "catalytic-b2", "R:primitive-selector",
         f"unknown primitive backend {backend!r}; only 'catalytic-b2' is priced on the full board")
    return "catalyticB2"


# ============================================================================ the shared pool and gradient
def b2_width(sites: int, share: Fraction) -> int:
    """The smallest b in [4, 64] whose rounding over every site fits B2's share of the pool."""
    need(sites >= 1, "R:primitive-sites", "catalyticB2 on a run with no phase-product site")
    for b in range(B_MIN, B_MAX + 1):
        if PI_UP * sites / (1 << b) <= share:
            return b
    refuse("R:budget", f"no catalyst width within {B_MAX} bits rounds {sites} sites inside {float(share)!r}")


def divide(delta: float, *, sites: int, rs_rotations: int, claimed: Fraction, b_f: int) -> Dict[str, Any]:
    """The ONE division of the pool, with B2's rounding as a claim and the gradient sized once."""
    fa = _fa()
    keys = [k for k, v in DELTA_VALUES.items() if v == delta]
    need(len(keys) == 1, "R:delta", f"delta {delta!r} is not one of the boards' deltas")
    exact = Fraction(keys[0])
    pool = Fraction(fa.sc.ROTATION_FRACTION) * exact
    need(claimed < pool, "R:budget", f"the claims {float(claimed)!r} leave no budget in the pool {float(pool)!r}")
    prep = min(pool / 10, (pool - claimed) / 2)
    avail = pool - claimed - prep
    need(avail > 0 and rs_rotations >= 0, "R:budget", "no budget left after the claims and the gradient's preparation")
    share = avail / 2 if rs_rotations else avail
    b2 = b2_width(sites, share)
    rounding = PI_UP * sites / (1 << b2)
    rest = avail - share
    if rs_rotations:
        eps = qft_overlay._lower_float(rest / rs_rotations)
        rate = fa.sc.ts_per_rotation_eps(eps)
    else:
        eps, rate = None, 0.0
    synthesis = rs_rotations * Fraction(eps) if rs_rotations else Fraction(0)
    total = claimed + rounding + prep + synthesis
    need(total <= pool, "R:ledger", f"the error ledger {float(total)!r} exceeds the pool {float(pool)!r}")
    b_res = max(b_f, b2)
    register = b_res if b_f else b2 - 3
    spec = _spec()
    need(0 < prep / (b_res - 3) < 1, "R:catalyst", f"a gradient of resolution {b_res} against a budget {float(prep)!r}")
    prep_t = float(spec.catalyst_prep_T(b_res, float(prep)))
    per_site = spec.AND_T * (b2 - 3) + 1
    return {"delta": keys[0], "pool": pool, "claimed": claimed, "prep": prep, "avail": avail, "b2Share": share,
            "b2": b2, "rounding": rounding, "rest": rest, "eps": eps, "rate": rate, "synthesis": synthesis,
            "total": total, "bResolution": b_res, "registerQubits": register, "prepT": prep_t, "perSiteT": per_site,
            "carries": b2 - 3}


def _budget_json(d: Dict[str, Any], extra: Dict[str, Any]) -> Dict[str, Any]:
    return {"delta": d["delta"], "pool": str(d["pool"]), "claimed": str(d["claimed"]), "prepBudget": str(d["prep"]),
            "b2Share": str(d["b2Share"]), "synthesisBudget": str(d["rest"]), "poolRule": POOL_RULE,
            "ledger": {**extra, "b2Rounding": str(d["rounding"]), "gradientPrepare": str(d["prep"]),
                       "synthesis": str(d["synthesis"]), "total": str(d["total"])}}


def _catalyst_json(d: Dict[str, Any], b_f: int, users) -> Dict[str, Any]:
    return {"backend": "catalytic", "users": list(users), "b2": d["b2"], "bFamilies": b_f or None,
            "bResolution": d["bResolution"], "registerQubits": d["registerQubits"], "gradientRule": GRADIENT_RULE,
            "prepBudget": str(d["prep"]), "prepRotations": d["bResolution"] - 3, "prepT": d["prepT"],
            "spec": "primitive_overlay catalyticB2 (standalone-angle-uniform-b2/v1) per site; l2q_full/catalysis/spec.py "
                    "AND_T, catalyst_prep_T"}


def _check(fa, coherent) -> None:
    need(epoch_of(epoch.model_of()) == EPOCH, "R:epoch",
         f"the full-board primitive rule is qualified against engine model {EPOCH} only")
    need(coherent.get("n") == fa.HERO_N and coherent.get("width_rule") == "exact"
         and coherent.get("negate") == fa.HEADLINE.negate and coherent.get("delta") in DELTA_VALUES.values(),
         "R:reference", "the full-board primitive rule needs the current exact reference price")
    need(coherent.get("parts"), "R:reference", "the full-board primitive rule needs the per-part census (detail=True)")


# ============================================================================ the reference run
#: The scopes a primitive projection keeps as rotations (`keep_rs`): the QFT families a synthesis method takes, and the
#: phase-product steps (`stepN`: the reference multiplier's step parts, `fallback_overlay.reference_step_of`; on the
#: hybrid its own Steps 1, 2 and 5, `fallback_overlay.HYBRID_STEP_SLOTS`).
REFERENCE_STEPS = ("step1", "step2", "step4", "step5")
HYBRID_STEPS = ("step1", "step2", "step5")


def project_reference(policy, coherent, selection, *, design=None, measured: bool = False,
                      keep_rs=()) -> Dict[str, Any]:
    """The primitive on the reference run; `keep_rs` names the scopes an expected-T method takes: QFT families and steps
    `stepN` (`REFERENCE_STEPS`)."""
    return {**_project_reference(policy, coherent, selection, design=design, measured=measured, keep_rs=keep_rs),
            "keptScopes": sorted(keep_rs)}


def project_hybrid(policy, coherent, bound, selection, *, design=None, scaled_route=None, keep_rs=()) -> Dict[str, Any]:
    """The primitive on the HRS-PP-hybrid run; `keep_rs` names the hybrid QFT families and the steps (`HYBRID_STEPS`) an
    expected-T method takes."""
    return {**_project_hybrid(policy, coherent, bound, selection, design=design, scaled_route=scaled_route,
                              keep_rs=keep_rs), "keptScopes": sorted(keep_rs)}


def _project_reference(policy, coherent, selection, *, design=None, measured: bool = False,
                       keep_rs=()) -> Dict[str, Any]:
    """catalyticB2 on the reference run (coherent, or measured with `measured=True`), with or without a QFT design.
    The design's census patch is `qft_overlay.price_design`'s (from the readout's patched census when measured); its own
    division of the pool is discarded and the pool is divided once here."""
    fa = _fa()
    _check(fa, coherent)
    primitive = primitive_of(selection)
    from . import readout_overlay, readout_qft_overlay
    from .phase_overlay import STEPS as PHASE_STEPS, is_catalytic_step
    steps = sorted(k for k, v in (design or {}).items() if k in PHASE_STEPS and is_catalytic_step(v))
    need(not steps, "R:catalytic-step-primitive",
         f"catalyticB2 with the catalytic phase-product step(s) {steps}: the primitive re-synthesises the leaf rotations "
         "the step replaces, and the two are not priced together (Lean's `Shor.OptIn.catalyticStepPrimitive`)")
    plan = readout_qft_overlay.check_design_under_readout(design) if measured else qft_overlay.parse_design(design)
    delta_key = [k for k, v in DELTA_VALUES.items() if v == coherent["delta"]][0]
    designed = sorted(f for f, v in plan.items() if v[:2] != ("ross_selinger", "exact"))
    if designed:
        need(delta_key == DESIGN_DELTA, "R:design-delta",
             f"a full-run design is qualified at delta {DESIGN_DELTA} only, not {delta_key}")
    rm = None
    if measured:
        rm = readout_overlay.project(policy, coherent)
        base0, rot0, peak_extra, q0 = int(rm["TBase"]), int(rm["rotations"]), int(rm["peakExtra"]), int(rm["qubits"])
        skip = int(rm["rounds"])
    else:
        base0, rot0 = int(coherent["T_base"]), int(coherent["rotations"])
        peak_extra, q0, skip = int(coherent["peak_extra"]), int(coherent["qubits_peak"]), None
    try:
        j = qft_overlay.price_design(policy, coherent, plan, base=base0, rotations=rot0, peak_extra=peak_extra,
                                     skip_width=skip)
    except qft_overlay.QftOverlayRefused as error:
        refuse("R:qft-design", str(error))
    base, rotations = int(j["TBase"]), int(j["rotations"])

    widths = coherent["widths"]
    designed_widths = {int(qft_overlay.FAMILY_WIDTH[f](widths)): f for f in designed}
    # Scopes an expected-T method re-synthesises (`keep_rs`: QFT families, steps `stepN`): their rotations stay rotations
    # at the run's tolerance, so they are not primitive sites (one method per site); the method's own term prices them on
    # top of this projection from its law at this projection's eps (`expected_with`). A designed (banded) family's
    # rotations are not B2 sites in the first place (the design replaced its native template), so nothing moves for it.
    from . import fallback_overlay as fo
    kept = set(keep_rs)
    need(kept <= set(qft_overlay.FAMILY_WIDTH) | set(REFERENCE_STEPS), "R:primitive-expected",
         f"the expected-T scopes {sorted(kept)} must be QFT families or the steps {list(REFERENCE_STEPS)}")
    kept_widths = {int(qft_overlay.FAMILY_WIDTH[f](widths)) for f in kept if f in qft_overlay.FAMILY_WIDTH and f not in designed}
    kept_steps = {f for f in kept if f in REFERENCE_STEPS}
    kept_rotations = 0
    sites, rows = 0, []
    for p in coherent["parts"]:
        if (p["site"] == "qft" and int(p["xw"]) in kept_widths) or fo.reference_step_of(coherent, p) in kept_steps:
            kept_rotations += int(p["rotations"])
            continue
        if p["site"] in REFERENCE_PP_SITES or (p["site"] == "qft" and int(p["xw"]) not in designed_widths
                                               and int(p["xw"]) != skip):
            sites += int(p["rotations"])
            rows.append({"part": p["part"], "site": p["site"], "xw": p["xw"], "count": p["count"],
                         "b2Sites": int(p["rotations"])})
    rs = rotations - sites
    expected_rs = (skip - 1 if measured else 0) + kept_rotations + sum(
        int(e.get("bandedRotations", 0)) * int(e["count"]) for e in j["families"].values() if e.get("construction") == "banded")
    need(rs == expected_rs, "R:primitive-sites",
         f"the census's Ross-Selinger remainder {rs} is not the feed-forward and banded rotations {expected_rs}")

    claimed = sum((Fraction(e["allowance"]) for f, e in j["families"].items() if f in designed), Fraction(0))
    b_f = int(j["catalyst"]["b"]) if j["catalyst"] else 0
    d = divide(coherent["delta"], sites=sites, rs_rotations=rs, claimed=claimed, b_f=b_f)
    T = base + sites * d["perSiteT"] + rs * d["rate"] + d["prepT"]

    native = qft_overlay._site_extras(fa, policy, coherent, measured)
    need(max(native.values()) == peak_extra, "R:qubits", "the live-qubit timeline does not reproduce the run's peak extra")
    terms = dict(native)
    for f, e in j["families"].items():
        if f in designed:
            terms[f] = max(terms[f], 1) if e.get("construction") == "banded" else int(e["workspaceQubits"])
    bearing = [k for k in terms if k in REFERENCE_PP_PHASES or (isinstance(k, str) and k not in designed)]
    with_carries = {k: terms[k] + (d["carries"] if k in bearing else 0) for k in terms}
    new_peak = max(with_carries.values())
    extra = max(0, new_peak - peak_extra)
    qubits = q0 + d["registerQubits"] + extra
    return {
        "mode": "full-board-primitive-reference-" + ("measured" if measured else "coherent"), "pricingRule": RULE,
        "ruleSha256": rule_fingerprint(), "componentRules": component_rules(), "epoch": EPOCH,
        "primitive": primitive, "backend": selection["backend"], "board": "full", "tKind": "deterministic",
        "rankedTKind": "deterministic", "T": T, "rankedT": T, "tDeterministic": T,
        "TBase": base, "rotations": rotations, "b2Sites": sites, "b2SiteT": d["perSiteT"], "b2T": sites * d["perSiteT"],
        "rsRotations": rs, "tPerRotation": d["rate"], "eps": d["eps"], "siteRule": SITE_RULE, "sites": rows,
        "families": j["families"], "substituted": designed, "catalyst": _catalyst_json(d, b_f, (["b2"] + j["catalysed"])),
        "budget": _budget_json(d, {"qftFamilies": {f: j["families"][f]["allowance"] for f in designed}}),
        "timeline": {"native": {str(k): v for k, v in native.items()},
                     "withB2": {str(k): v for k, v in with_carries.items()},
                     "b2Bearing": [str(k) for k in bearing], "peakExtra": peak_extra, "newPeakExtra": new_peak},
        "workspaceQubits": extra, "catalystQubits": d["registerQubits"], "qubits": qubits, "qubitRule": QUBIT_RULE,
        "tNote": "T = TBase + b2Sites * b2SiteT + rsRotations * tPerRotation + catalyst.prepT",
    }


# ============================================================================ the hybrid
def _project_hybrid(policy, coherent, bound, selection, *, design=None, scaled_route=None, keep_rs=()) -> Dict[str, Any]:
    """catalyticB2 on the HRS-PP-hybrid run. The census (with its design, cuts and route) is `comparator_overlay`'s own
    projection; its pool division is discarded and the pool is divided once here, b_CT and b_cmp kept as claims."""
    from . import comparator_overlay as co
    fa = _fa()
    _check(fa, coherent)
    primitive = primitive_of(selection)
    try:
        h = co.project(policy, coherent, bound, design=design, scaled_route=scaled_route)
    except co.ComparatorRefused as error:
        refuse(error.cls, str(error).split(": ", 1)[1])
    R = bound.rounds
    from . import hybrid_census as hc
    from . import fallback_overlay as fo
    kept = set(keep_rs)
    need("step4" not in kept, "R:cmp-step4-method",
         "a Step 4 synthesis method names the scratch comparator's work x scratch product, which the hybrid removes")
    need(kept <= {"data", "work", "comparator"} | set(HYBRID_STEPS), "R:primitive-expected",
         f"the expected-T scopes {sorted(kept)} must be hybrid QFT families or the steps {list(HYBRID_STEPS)}")
    # A family's every slot (a designed family's banded members are not sites already; its other slots are), and a step's
    # census slots (`fallback_overlay.HYBRID_STEP_SLOTS`).
    kept_slots = {s for f in kept if not f.startswith("step")
                  for s in hc.QFT_FAMILY_SLOTS[f] + (hc.QFT_FAMILY_SLOTS["cmpScaled"] if f == "comparator" else ())}
    kept_slots |= {s for f in kept if f in HYBRID_STEPS for s in fo.HYBRID_STEP_SLOTS[f]}
    designed_slots = {m["slot"] for e in h["families"].values() for m in e["members"]} | kept_slots
    sites_core, rows = 0, []
    for r in h["census"]:
        if r["template"] in HYBRID_B2_TEMPLATES and r["slot"] not in designed_slots:
            sites_core += r["perRound"] * int(r["rotations"])
            rows.append({"slot": r["slot"], "template": r["template"], "xw": r["xw"], "zw": r["zw"],
                         "perRound": r["perRound"], "b2SitesPerCall": int(r["rotations"])})
    sites = R * sites_core + (int(h["iqftRotations"]) if bound.readout == "coherent" else 0)
    rotations = int(h["rotations"])
    rs = rotations - sites
    need(rs >= (R - 1 if bound.readout == "measured" else 0), "R:primitive-sites",
         f"the census's Ross-Selinger remainder {rs} does not hold the feed-forward phases")
    led = h["budget"]["ledger"]
    claimed = Fraction(h["budget"]["allowances"]) + Fraction(led["hybridCT"]) + Fraction(led["comparator"])
    b_f = int(h["catalyst"]["b"]) if h["catalyst"] else 0
    d = divide(coherent["delta"], sites=sites, rs_rotations=rs, claimed=claimed, b_f=b_f)
    T = int(h["TBase"]) + sites * d["perSiteT"] + rs * d["rate"] + d["prepT"]

    terms = dict(h["timeline"]["designedTerms"])
    bearing = sorted({r["slot"] for r in rows})
    with_carries = {k: v + (d["carries"] if k in bearing else 0) for k, v in terms.items()}
    candidates = [bound.peak_extra + int(h["workspaceQubits"]), *with_carries.values()]
    if bound.readout == "coherent":
        candidates.append(int(bound.exponent_qft_peak) + d["carries"])
    new_peak = max(candidates)
    qubits = bound.base + new_peak + d["registerQubits"]
    layout = dict(h["layout"])
    layout["registers"] = {k: v for k, v in layout["registers"].items() if k != "catalyst"}
    layout["registers"]["catalyst"] = d["registerQubits"]
    layout["total"] = layout["staticTotal"] + d["registerQubits"] + int(h["workspaceQubits"])
    return {
        "mode": "full-board-primitive-hybrid-" + bound.readout, "pricingRule": RULE, "ruleSha256": rule_fingerprint(),
        "componentRules": component_rules(), "epoch": EPOCH, "primitive": primitive, "backend": selection["backend"],
        "board": "full", "tKind": "deterministic", "rankedTKind": "deterministic", "T": T, "rankedT": T,
        "tDeterministic": T, "TBase": int(h["TBase"]), "rotations": rotations, "b2Sites": sites,
        "b2SiteT": d["perSiteT"], "b2T": sites * d["perSiteT"], "rsRotations": rs, "tPerRotation": d["rate"],
        "eps": d["eps"], "siteRule": SITE_RULE, "sites": rows, "families": h["families"], "scaledRoute": h["scaledRoute"],
        "approxCT": h["approxCT"], "verdict": h["verdict"],
        "catalyst": _catalyst_json(d, b_f, ["b2"] + (h["catalyst"]["families"] if h["catalyst"] else [])),
        "budget": _budget_json(d, {"hybridCT": led["hybridCT"], "comparator": led["comparator"],
                                   "qftFamilies": led["qftFamilies"]}),
        "timeline": {"base": bound.base, "designedTerms": terms, "withB2": with_carries, "b2Bearing": bearing,
                     "peakExtra": bound.peak_extra, "newPeakExtra": new_peak},
        "workspaceQubits": new_peak - bound.peak_extra, "catalystQubits": d["registerQubits"], "qubits": qubits,
        "layout": layout, "qubitRule": QUBIT_RULE, "hybridWithoutPrimitive": {"T": h["T"], "qubits": h["qubits"],
                                                                             "ruleSha256": h["ruleSha256"]},
        "tNote": "T = TBase + b2Sites * b2SiteT + rsRotations * tPerRotation + catalyst.prepT",
    }


# ============================================================================ the route
def price_run(policy, coherent, document, *, verifier_pin=None, lean_source=None, selection=None):
    """The full-board price of a compiled PhaseProduct export. Without `submitted_primitive` this module is not
    entered (`comparator_overlay.price_run` exactly). With catalyticB2: the hybrid when the export selects it, else the
    reference run (measured when the export is the measured document), with the export's own full-run design."""
    from . import comparator_overlay as co, full_run_design, hybrid_census as hc
    if PRIMITIVE_KEY not in document:
        return co.price_run(policy, coherent, document, verifier_pin=verifier_pin, lean_source=lean_source,
                            selection=selection)
    sel = document[PRIMITIVE_KEY]
    primitive_of(sel)
    if co.applies(document):
        # The hybrid binder keeps refusing a primitive (`R:exclusive`) for every caller that is not this route; here the
        # selector has been bound above, and the census is bound from the document without it.
        bare = {k: v for k, v in document.items() if k != PRIMITIVE_KEY}
        bound = co.bind_compiled_hybrid(policy, bare, verifier_pin=verifier_pin, lean_source=lean_source,
                                        selection=selection)
        return project_hybrid(policy, coherent, bound, sel)
    measured = document.get("schema") == hc.MEASURED_SCHEMA
    design = None
    if "submitted_full_run" in document:
        from . import readout_qft_overlay
        design = (readout_qft_overlay.design_of_measured if measured else full_run_design.design_of)(
            document["submitted_full_run"])
    return project_reference(policy, coherent, sel, design=design, measured=measured)


# ============================================================================ the published shape
#: The keys of `panel_block`: the scalars a reader needs to re-derive the price (the site contract's `fullRun.primitive`).
PANEL_KEYS = ("mode", "pricingRule", "ruleSha256", "primitive", "backend", "tKind", "rankedTKind", "T", "rankedT",
              "tDeterministic", "TBase", "rotations", "b2Sites", "b2SiteT", "b2T", "rsRotations", "tPerRotation", "eps",
              "workspaceQubits", "catalystQubits", "qubits")


def panel_block(result: Dict[str, Any]) -> Dict[str, Any]:
    """The re-derivable summary of a projection (`project_reference` / `project_hybrid`), for a panel's
    `fullRun.primitive`: every number the price is made of, and the exact ledger. The full projection stays the
    receipt's evidence."""
    c, b = result["catalyst"], result["budget"]
    out = {k: result[k] for k in PANEL_KEYS}
    out["catalyst"] = {"b2": c["b2"], "bFamilies": c["bFamilies"], "bResolution": c["bResolution"],
                       "registerQubits": c["registerQubits"], "prepBudget": c["prepBudget"], "prepT": c["prepT"]}
    out["budget"] = {"delta": b["delta"], "pool": b["pool"], "claimed": b["claimed"], "prepBudget": b["prepBudget"],
                     "b2Share": b["b2Share"], "synthesisBudget": b["synthesisBudget"],
                     "ledger": {k: b["ledger"][k] for k in ("b2Rounding", "gradientPrepare", "synthesis", "total")}}
    out["timeline"] = {"peakExtra": result["timeline"]["peakExtra"], "newPeakExtra": result["timeline"]["newPeakExtra"]}
    return out


# ============================================================================ composition with synthesis methods
def kept_scopes(rotations) -> list:
    """The scopes a primitive projection keeps as rotations for the synthesis methods `rotations`
    (`fallback_overlay.split_rotations`' map): every family and step that names a method other than Ross-Selinger."""
    from . import fallback_overlay as fo
    return sorted(k for k, v in (rotations or {}).items() if k != fo.GLOBAL and v != fo.DEFAULT)


def expected_with(policy, coherent, view_full, rotations) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    """(`fullRun.expected`, `fullRun.synthesis`) for a full run whose primitive projection is `view_full["primitive"]`,
    with synthesis methods on QFT families and steps (`rotations`, `fallback_overlay.split_rotations`' map).

    THE COMPOSITION (one census, one pool division, one gradient):
    * the B2 projection was priced with every scope a method names KEPT as rotations (`keep_rs`): one method per site,
      the pool divided ONCE over B2's rounding, the kept and the other Ross-Selinger rotations, at one per-site eps;
    * catalyticB2 is a fixed-T change, so B2's projection is the deterministic base;
    * every term is priced by `fallback_overlay.project` on that base: the methods' laws (or the pinned table, for
      direct) at the B2 projection's own eps, less its Ross-Selinger rate, over the scope's rotations read off the run's
      census. The error ledger is B2's, unchanged (each kept rotation keeps eps_B2); one measured ancilla while a channel
      method is in flight.
    The global method is refused: B2 re-synthesises every phase-product leaf rotation, and a method on every other
    rotation of the run is not composed with it."""
    from . import expected_t, fallback_overlay as fo
    prim = view_full["primitive"]
    rotations = dict(rotations or {})
    need(prim["primitive"] == "catalyticB2", "R:primitive-expected", "only catalyticB2 is a full-board primitive")
    need(rotations.get(fo.GLOBAL, fo.DEFAULT) == fo.DEFAULT, "R:primitive-global-synthesis",
         "the global synthesis method beside catalyticB2: the primitive re-synthesises every phase-product leaf rotation, "
         "so a method on every other rotation of the run is not priced with it; name the families and steps instead")
    need(kept_scopes(rotations) == list(prim.get("keptScopes", [])), "R:primitive-expected",
         f"the synthesis scopes {kept_scopes(rotations)} are not the ones the primitive projection kept as rotations "
         f"({prim.get('keptScopes')})")
    hybrid = "hybrid" in view_full
    route = "hybrid-measured" if hybrid else "reference-measured"
    census = view_full["hybrid"] if hybrid else (view_full.get("readoutQft") or view_full.get("readout"))
    need(census is not None, "R:fallback-route", "a full-run design is offered beside the semiclassical readout only")
    named = {k: v for k, v in rotations.items() if k != fo.GLOBAL}
    counts = fo.sites_of(coherent, census, named, route=route)
    base = {"T": prim["T"], "qubits": prim["qubits"], "rotations": prim["rsRotations"],
            "tPerRotation": prim["tPerRotation"], "eps": prim["eps"], "budget": prim["budget"], "mode": prim["mode"]}
    kept = sum(int(c["rotations"]) for c in counts.values() if c["method"] != fo.DEFAULT)
    need(kept <= int(prim["rsRotations"]), "R:primitive-expected",
         f"the synthesis scopes' {kept} rotations are not among the primitive projection's {prim['rsRotations']} "
         "Ross-Selinger rotations")
    detail = fo.project(base, counts, route=route)
    block = expected_t.compose({"T": base["T"], "qubits": base["qubits"]}, fo.terms(detail))
    need(abs(block["T"] - detail["tExpected"]) <= 1e-9 * detail["tExpected"] and block["qubits"] == detail["qubits"],
         "R:fallback-census", "the published terms do not reproduce the priced expected T")
    return block, fo.synthesis_of(detail, rotations)
