"""The rotation-fallback backend on a QFT family, priced on top of a frozen full-run projection.

This module does not grant publication authority, and it is NOT an epoch input (it lives in `export_v2` for the reason
`qft_overlay` does). It edits no other overlay: `qft_overlay`, `readout_overlay`, `readout_qft_overlay` and
`comparator_overlay` are imported, never edited, so their published `ruleSha256` pins do not move.

WHAT "FALLBACK" IS
-----------------------------------------------------------------------------------------------------
The KLMPP 2023 fallback synthesis (Kliuchnikov et al., arXiv:2203.10064 §3.3; B3 in the synthesis-backends project): a
projective-rotation word plus one measured ancilla, and on failure a classically controlled fallback word. Its T is an
EXPECTATION. It is a channel, so it applies only where a rotation is uncontrolled after its And, which is how every board
rotation is built. The circuit is unchanged: the selector re-synthesises the family's rotations and nothing else.

The frozen engine names this synthesiser (`l2q_full/cost_conventions.py` `SYNTHESISERS`) and prices it with
`Clifford_plus_T_scaling/tcount/fair.py` `fb_site_t(eps_tv) = 1.03 log2(1 / (2 eps_tv)) + 5.75`, KLMPP Table 1's MEAN T at
diamond distance 2 eps_tv. That in-epoch rate is the one used here: reading an engine module does not move the epoch.

THE PRICE
-----------------------------------------------------------------------------------------------------
The base projection (the measured readout, the measured readout with a QFT design, or the measured HRS-PP-hybrid) has
already divided the synthesis pool once over the run's rotation total R' and fixed one tolerance eps per rotation. A
fallback family keeps that tolerance (a half-diamond bound for the channel; the operator-norm bound eps of a unitary
rotation bounds the same TV contribution), so the error ledger is unchanged and nothing is re-divided (the double-spend
`pytests/test_full_run_chain.py::test_a_qft_design_and_a_step_2_fallback_cannot_be_asked_for_together` guards against).
Only the per-rotation T of the fallback families' R_f rotations changes:

  tExpected = T + R_f (fb_site_t(eps) - tPerRotation)

R_f is read off the base projection's own census: a banded family's `bandedRotations * count`, an untouched family's site
rotations (the coherent part at its width, or the hybrid's census rows of its slots). A catalytic family has no
synthesised rotation and is refused (`R:fallback-catalytic`). Qubits: the one measured ancilla a fallback rotation holds
while in flight, charged in full (`+1`, an upper bound on the peak).

THE KIND OF NUMBER
-----------------------------------------------------------------------------------------------------
tExpected is an expectation, like `primitive_overlay`'s adaptiveB3 price, so this result carries `rankedTKind: "expected"`,
`tExpected` and `rankedT`, and never a bare `T`. It is PUBLISHED as an expected T: `terms` turns it into the shared
expected-T terms (`expected_t`), `expected_of` composes the panel's `fullRun.expected` block on top of the deterministic
price the panel would otherwise rank, and `mapping` ranks that block and marks the row `tKind: "expected"`. Like every
full-run design it is priced at `mapping.DESIGN_DELTA` only.

FAIL CLOSED. Every refusal is a `FallbackRefused` (a `qft_overlay.QftOverlayRefused`, so a `ValueError`) whose message starts
with its class.
"""
from __future__ import annotations

import copy
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from typing import Any, Dict, Optional, Tuple

from . import engine, epoch, qft_overlay
from .canon import epoch_of

EPOCH = "ab1f8887b1b50e56"
RULE = "rotation-fallback-v1"
#: The families whose rotations may take `fallback`, by route. The reference has `data`, `work`, `scratch`; the hybrid
#: has no scratch register and adds its `comparator` family.
REFERENCE_FAMILIES = ("data", "work", "scratch")
HYBRID_FAMILIES = ("data", "work", "comparator")
ROTATION_FIELD = "rotation_backend"
FALLBACK = "fallback"
#: The rate, by name, for the receipt.
RATE_RULE = ("fb_site_t(eps) = 1.03 log2(1 / (2 eps)) + 5.75 (KLMPP 2023 Table 1 mean T at diamond 2 eps; in-epoch "
             "Clifford_plus_T_scaling/tcount/fair.py), at the run's own per-rotation tolerance eps")
QUBIT_RULE = "one measured ancilla while a fallback rotation is in flight, charged in full (+1)"
#: The one-sentence basis every published term carries.
BASIS = ("KLMPP 2023 fallback synthesis: a projective-rotation word, one measured ancilla and a classically controlled "
         "fallback word; mean T per rotation at the run's tolerance (in-epoch fair.fb_site_t)")
REFUSAL_CLASSES = ("R:fallback-value", "R:fallback-family", "R:fallback-exponent", "R:fallback-catalytic",
                   "R:fallback-step", "R:fallback-route", "R:fallback-census", "R:cmp-scratch-family")


class FallbackRefused(qft_overlay.QftOverlayRefused):
    """A rotation-fallback request this overlay will not price; `cls` is its refusal class."""

    @property
    def cls(self) -> str:
        return str(self).split(": ", 1)[0]


def refuse(cls: str, why: str):
    raise FallbackRefused(f"{cls}: {why}")


def need(condition, cls: str, why: str) -> None:
    if not condition:
        refuse(cls, why)


def rule_fingerprint() -> str:
    return sha256(Path(__file__).read_bytes()).hexdigest()


def _mapping(value) -> bool:
    return hasattr(value, "keys") and hasattr(value, "__getitem__")


# ============================================================================ the selection
def split_rotations(selection, *, hybrid: bool = False) -> Tuple[Any, Dict[str, str]]:
    """`(selection without rotation backends, {family: "fallback"})` for a compiled `submitted_full_run` selection.

    With no `rotation_backend` anywhere this returns the selection itself and `{}`: nothing here touches a design that
    does not ask for fallback. A family object that held only its rotation backend is dropped (absent = unchanged).
    Refuses, by name: a value other than "fallback" (`R:fallback-value`), the exponent family (`R:fallback-exponent`), a
    family the route has no rotation of (`R:fallback-family`; `scratch` beside the hybrid is `R:cmp-scratch-family`), and
    a `fallback` phase-product step (`R:fallback-step`)."""
    if not _mapping(selection) or "design" not in selection or not _mapping(selection["design"]):
        return selection, {}
    body = selection["design"]
    qft = body.get("qft")
    steps = body.get("phase_product") or {}
    if _mapping(steps):
        fallback_steps = sorted(s for s, v in steps.items() if _mapping(v) and v.get("backend") == FALLBACK)
        need(not fallback_steps, "R:fallback-step",
             f"phase-product step(s) {fallback_steps} := fallback: the Step 2 sampled fallback costing module prices the "
             f"signed product-bit Step 2 construction with certified fallback words, which is not the board's Step 2; "
             f"Steps 1, 4, 5 have no costing contract")
    if not _mapping(qft) or not any(_mapping(v) and ROTATION_FIELD in v for v in qft.values()):
        return selection, {}
    families = HYBRID_FAMILIES if hybrid else REFERENCE_FAMILIES
    rotations: Dict[str, str] = {}
    stripped = copy.deepcopy(dict(selection))
    sq = stripped["design"]["qft"]
    for family in list(sq):
        value = sq[family]
        if not (_mapping(value) and ROTATION_FIELD in value):
            continue
        backend = value[ROTATION_FIELD]
        need(backend == FALLBACK, "R:fallback-value",
             f"QFT family {family!r}: rotation_backend {backend!r} is not offered (the default Ross-Selinger backend is "
             f"the absent key; only 'fallback' is a selection)")
        need(family != "exponent", "R:fallback-exponent",
             "QFT family 'exponent': a full run is priced on the semiclassical readout, which has no exponent QFT")
        if hybrid and family == "scratch":
            refuse("R:cmp-scratch-family", "QFT family 'scratch' rotation_backend 'fallback': the hybrid has no scratch "
                                           "register, so no scratch rotation exists")
        need(family in families, "R:fallback-family",
             f"QFT family {family!r} has no rotation on this route (families: {list(families)})")
        rest = {k: v for k, v in value.items() if k != ROTATION_FIELD}
        need(rest.get("backend") != "catalytic", "R:fallback-catalytic",
             f"QFT family {family!r} is catalytic: its kept phases are exact additions into the shared gradient, so it has "
             f"no synthesised rotation for the fallback backend")
        rotations[family] = FALLBACK
        if rest:
            sq[family] = rest
        else:
            del sq[family]
    return stripped, rotations


# ============================================================================ the rotation counts
def _fa():
    return engine.load().fullalg


def reference_rotations(coherent, base, families) -> Dict[str, Dict[str, Any]]:
    """`{family: {rotations, construction, width}}` for the reference route: a family the base projection banded counts its
    band (`bandedRotations * count`); an untouched family counts its native QFT part (the frozen coherent census)."""
    fa = _fa()
    designed = base.get("families") or {}
    untouched = [f for f in families if f not in designed or designed[f].get("construction") == "native"]
    sites = qft_overlay._family_sites(fa, coherent, untouched) if untouched else {}
    out = {}
    for f in families:
        entry = designed.get(f)
        if entry is not None and entry.get("construction") != "native":
            need(entry["construction"] == "banded", "R:fallback-catalytic",
                 f"QFT family {f!r} is built as {entry['construction']!r}: no synthesised rotation")
            out[f] = {"rotations": int(entry["bandedRotations"]) * int(entry["count"]), "construction": "banded",
                      "width": int(entry["width"]), "count": int(entry["count"])}
        else:
            w, count, row = sites[f]
            out[f] = {"rotations": int(row["rotations"]), "construction": "native", "width": int(w), "count": count}
        need(out[f]["rotations"] >= 1, "R:fallback-census", f"QFT family {f!r} has no synthesised rotation")
    return out


def hybrid_rotations(projection, families) -> Dict[str, Dict[str, Any]]:
    """`{family: {rotations, ...}}` for the hybrid route, from the projection's own census rows and designed families.
    The `comparator` family includes its a = -M member (`cmpLowM`), which a `comparator` QftChoice also covers."""
    from . import hybrid_census as hc

    R = int(projection["rounds"])
    designed = projection.get("families") or {}
    out = {}
    for f in families:
        slots = hc.QFT_FAMILY_SLOTS[f] + (hc.QFT_FAMILY_SLOTS["cmpScaled"] if f == "comparator" else ())
        rows = [r for r in projection["census"] if r["slot"] in slots]
        need(rows, "R:fallback-census", f"QFT family {f!r} has no census row")
        if f in designed:
            members = designed[f]["members"]
            need(all(m.get("construction") == "banded" for m in members if "construction" in m)
                 and not any(m.get("a") == "-M" for m in members), "R:fallback-catalytic",
                 f"QFT family {f!r} is catalytic: no synthesised rotation")
            rot = sum(int(m["bandedRotations"]) * int(m["count"]) for m in members)
            rot += sum(R * int(r["perRound"]) * int(r["rotations"]) for r in rows
                       if r["slot"] not in {m["slot"] for m in members})
            construction = "banded"
        else:
            rot = sum(R * int(r["perRound"]) * int(r["rotations"]) for r in rows)
            construction = "native"
        need(rot >= 1, "R:fallback-census", f"QFT family {f!r} has no synthesised rotation")
        out[f] = {"rotations": rot, "construction": construction, "slots": sorted({r["slot"] for r in rows})}
    return out


# ============================================================================ the price
def fallback_rate(eps: float) -> float:
    """The in-epoch fallback mean T per rotation at tolerance eps (`fair.fb_site_t`)."""
    engine.load()
    from l2q_full import paths
    return float(paths.tcount_module("fair").fb_site_t(eps))


def project(base, counts: Dict[str, Dict[str, Any]], *, route: str) -> Dict[str, Any]:
    """The fallback price on top of the base projection `base` (a dict with `T`, `rotations`, `tPerRotation`, `eps` and
    `qubits`), for the families and rotation counts `counts`."""
    need(epoch_of(epoch.model_of()) == EPOCH, "R:fallback-route",
         f"the fallback rule is qualified against engine model {EPOCH} only")
    need(counts, "R:fallback-family", "no family selects fallback")
    rf = sum(c["rotations"] for c in counts.values())
    need(0 < rf <= int(base["rotations"]), "R:fallback-census",
         f"the fallback families' {rf} rotations are not part of the run's {base['rotations']}")
    rs, eps = float(base["tPerRotation"]), float(base["eps"])
    fb = fallback_rate(eps)
    t_expected = float(base["T"]) + rf * (fb - rs)
    qubits = int(base["qubits"]) + 1
    return {
        "mode": "rotation-fallback", "route": route, "pricingRule": RULE, "ruleSha256": rule_fingerprint(),
        "epoch": EPOCH, "families": {f: dict(c) for f, c in sorted(counts.items())}, "fallbackRotations": rf,
        "rotations": int(base["rotations"]), "eps": eps, "tPerRotationRossSelinger": rs, "tPerRotationFallback": fb,
        "rateRule": RATE_RULE, "baseT": float(base["T"]), "baseMode": base.get("mode"),
        "tKind": "expected", "rankedTKind": "expected", "tExpected": t_expected, "rankedT": t_expected,
        "qubits": qubits, "measuredAncillaQubits": 1, "qubitRule": QUBIT_RULE,
        "ledger": "unchanged: every rotation keeps the base projection's tolerance eps; nothing is re-divided",
        "tNote": "tExpected = baseT + fallbackRotations * (tPerRotationFallback - tPerRotationRossSelinger); an expected "
                 "T count, never a worst case, published and ranked as an expected T",
        "publishable": True,
    }


def price_reference(policy, coherent, selection) -> Dict[str, Any]:
    """The reference route: the measured readout, with the selection's QFT design if it has one, then fallback."""
    from . import readout_overlay, readout_qft_overlay

    stripped, rotations = split_rotations(selection)
    need(rotations, "R:fallback-family", "the selection names no rotation fallback")
    design = readout_qft_overlay.design_of_measured(stripped)
    from .phase_overlay import STEPS as PHASE_STEPS, is_catalytic_step
    steps = sorted(k for k, v in (design or {}).items() if k in PHASE_STEPS and is_catalytic_step(v))
    need(not steps, "R:fallback-catalytic-step",
         f"a rotation fallback with the catalytic phase-product step(s) {steps}: the two are not priced together (Lean's "
         "`FullRunDesign.body?` has no body for them)")
    if design is not None:
        base = readout_qft_overlay.project(policy, coherent, design)
    else:
        base = dict(readout_overlay.project(policy, coherent), mode="semiclassical")
    counts = reference_rotations(coherent, base, sorted(rotations))
    return project(base, counts, route="reference-measured")


def strip_document(document, *, hybrid: bool) -> Tuple[Dict[str, Any], Dict[str, str]]:
    """`(document without rotation backends, rotations)`. A selection left with no QFT family is removed outright: with
    nothing but its rotations, the design is the reference design (the key's absence), which every binder reads as such."""
    selection = document.get("submitted_full_run")
    stripped, rotations = split_rotations(selection, hybrid=hybrid)
    if not rotations:
        return document, {}
    out = dict(document)
    if stripped["design"].get("qft"):
        out["submitted_full_run"] = stripped
    else:
        del out["submitted_full_run"]
    return out, rotations


def price_hybrid(policy, coherent, document, *, verifier_pin, lean_source) -> Dict[str, Any]:
    """The hybrid route (measured): the document's rotations split off, the rest bound and priced by
    `comparator_overlay` exactly as without them, then fallback."""
    from . import comparator_overlay

    doc, rotations = strip_document(document, hybrid=True)
    need(rotations, "R:fallback-family", "the selection names no rotation fallback")
    bound = comparator_overlay.bind_compiled_hybrid(policy, doc, verifier_pin=verifier_pin, lean_source=lean_source)
    need(bound.readout == "measured", "R:fallback-route",
         "a full-run design is offered beside the semiclassical readout only")
    base = comparator_overlay.project(policy, coherent, bound)
    counts = hybrid_rotations(base, sorted(rotations))
    return project(base, counts, route="hybrid-measured")


# ============================================================================ publication
def terms(detail) -> list:
    """The shared expected-T terms of one priced result: one per family; the one measured ancilla is charged on the
    first (fallback rotations run one at a time, so the families share it)."""
    from . import expected_t

    rs, fb = detail["tPerRotationRossSelinger"], detail["tPerRotationFallback"]
    out = []
    for i, (family, c) in enumerate(sorted(detail["families"].items())):
        out.append(expected_t.term(method="rotation-fallback", scope=f"qft:{family}", sites=int(c["rotations"]),
                                   T=c["rotations"] * (fb - rs), qubits=1 if i == 0 else 0, rule=RULE,
                                   ruleSha256=detail["ruleSha256"], basis=BASIS))
    return out


def expected_of(policy, coherent, view_full, rotations) -> Dict[str, Any]:
    """`fullRun.expected` for a full-run view already holding its deterministic blocks (`pricing.price_views`): the base
    is the block the panel would rank (`hybrid` ?? `readoutQft` ?? `readout`; a fallback design is measured-only)."""
    from . import expected_t

    base = view_full.get("hybrid") or view_full.get("readoutQft") or view_full.get("readout")
    need(base is not None, "R:fallback-route", "a full-run design is offered beside the semiclassical readout only")
    if "hybrid" in view_full:
        need(view_full["hybrid"].get("mode") == "hrs-pp-hybrid-measured", "R:fallback-route",
             "a full-run design is offered beside the semiclassical readout only")
        counts = hybrid_rotations(base, sorted(rotations))
        route = "hybrid-measured"
    else:
        counts = reference_rotations(coherent, base, sorted(rotations))
        route = "reference-measured"
    detail = project(base, counts, route=route)
    block = expected_t.compose({"T": base["T"], "qubits": base["qubits"]}, terms(detail))
    need(abs(block["T"] - detail["tExpected"]) <= 1e-9 * detail["tExpected"] and block["qubits"] == detail["qubits"],
         "R:fallback-census", "the published terms do not reproduce the priced expected T")
    return block
