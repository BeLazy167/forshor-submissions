"""Suggest `max_error` declarations for catalytic phase-product steps and approximate QFT families, jointly: the T-minimal
ones on a fixed grid.

    python suggest_phase_allowance.py POLICY.json [--steps step1 step2 step4 step5] [--keep-qft] [--json OUT.json]

POLICY.json is the measured document your Policy.lean builds (`lake exe forshor_policy_submission --balanced --readout
submitted`). Each named step, and each QFT family the document declares `.approximate` (its backend kept), is tried at
every allowance on the grid below, one at a time, until no single change lowers T; `--keep-qft` keeps the families'
allowances as declared. All of them share one synthesis budget, which is why they are searched together. Every candidate is priced by the boards' own rule
(`export_v2/qft_overlay.price_design` with the steps planned by `export_v2/phase_overlay`), so nothing here is a price
of its own: put the suggested lines in your file, build it, and run `starter.py forshor-doc` on the document for the
numbers the published row will carry. Steps 1 and 5 are enumerated once, every round, which takes a few minutes.

The grid: m x 10^-e for m in 1, 1.2, 1.5, 2, 2.5, 3, 3.5, 4, 4.5, 5, 6, 7.5, 8 and e = 3 .. 6, written in lowest terms as the verifier
writes them (`25e-5`, `1e-3`). An allowance with no admissible gradient width, or whose cheapest one is on the edge of
the pricing grid, is skipped (it would be refused).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
if (HERE / "export_v2").is_dir():                       # the built pack: its engine and its copy of the rules
    sys.path.insert(0, str(Path(os.environ.get("FORSHOR_STARTER_ENGINE", HERE / "engine")).resolve()))
    sys.path.insert(0, str(HERE / "harness"))
    sys.path.append(str(HERE))
else:                                                    # a forshor-submissions checkout: evaluation/
    sys.path.insert(0, str(HERE.parents[1]))

STEPS = ("step1", "step2", "step4", "step5")
MANTISSAS = (10, 12, 15, 20, 25, 30, 35, 40, 45, 50, 60, 75, 80)


def declared(allowance: Fraction) -> str:
    """`<units>e-<scale>` in lowest terms."""
    scale = 0
    while (allowance * 10 ** scale).denominator != 1:
        scale += 1
    units = allowance * 10 ** scale
    while scale > 0 and units.numerator % 10 == 0:
        units, scale = units / 10, scale - 1
    return f"{units.numerator}e-{scale}"


def grid() -> list:
    return sorted({Fraction(m, 10) * Fraction(1, 10 ** e) for e in range(3, 7) for m in MANTISSAS})


def lean_line(step: str, max_error: str) -> str:
    units, scale = max_error.split("e-")
    return f"{step} := some (.catalytic ⟨{units}, {scale}, by decide, by decide, by decide⟩)"


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("document", type=Path)
    ap.add_argument("--steps", nargs="+", choices=STEPS, default=list(STEPS))
    ap.add_argument("--keep-qft", action="store_true", help="keep the declared QFT allowances; search the steps only")
    ap.add_argument("--json", type=Path)
    a = ap.parse_args(argv)

    from export_v2 import engine, full_run_design, phase_overlay, qft_overlay, readout_overlay, readout_qft_overlay
    from intake_v2 import policy_from_document

    doc = json.loads(a.document.read_text())
    eng = engine.load()
    policy = policy_from_document(eng, doc).with_widths("exact")
    coherent = eng.fullalg.price_full(policy, 2048, 1e-2, detail=True)
    design = readout_qft_overlay.design_of_measured(full_run_design.selection_of(doc)) or {}
    families = {k: v for k, v in design.items() if k not in STEPS}
    tuned = [] if a.keep_qft else sorted(f for f, v in families.items() if v.get("target") == "approximate")
    measured = readout_overlay.project(policy, coherent)

    def price(choice):
        qft = {f: ({**v, "max_error": choice[f]} if f in choice else v) for f, v in families.items()}
        try:
            plan = readout_qft_overlay.check_design_under_readout(qft)
            phase = {s: phase_overlay.plan_of(census[s], me, phase_overlay.allowance_of(s, me))
                     for s, me in choice.items() if s in census}
            j = qft_overlay.price_design(policy, coherent, plan, base=int(measured["TBase"]),
                                         rotations=int(measured["rotations"]), peak_extra=measured["peakExtra"],
                                         skip_width=measured["rounds"], phase_plan=phase)
        except (qft_overlay.QftOverlayRefused, ValueError):
            return None
        return {"T": j["T"], "qubits": int(measured["qubits"]) + j["catalystQubits"] + j["workspaceQubits"],
                "W": {s: phase[s]["W"] for s in phase}}

    print(f"enumerating {', '.join(a.steps)} ...", file=sys.stderr, flush=True)
    census = {s: phase_overlay.step_census(policy, coherent, s) for s in a.steps}
    candidates = [declared(x) for x in grid()]
    pool = Fraction(1, 200)
    taken = sum((qft_overlay.allowance_of(f, v["max_error"]) for f, v in families.items()
                 if v.get("target") == "approximate" and f not in tuned), Fraction(0))
    knobs = [*tuned, *a.steps]
    start = declared(min((x for x in grid() if x * len(knobs) < (pool - taken) / 2), key=lambda x: abs(x - Fraction(1, 2000)),
                         default=grid()[0]))
    choice = {**{f: families[f]["max_error"] for f in tuned}, **{s: start for s in a.steps}}
    best = price(choice)
    for _round in range(6):
        moved = False
        for s in knobs:
            for me in candidates:
                if me == choice[s]:
                    continue
                trial = {**choice, s: me}
                got = price(trial)
                if got is not None and (best is None or got["T"] < best["T"]):
                    choice, best, moved = trial, got, True
            print(f"  {s}: {choice[s]}" + (f"  T {best['T']:,.2f}" if best else ""), file=sys.stderr, flush=True)
        if not moved:
            break
    if best is None:
        print("no admissible allowances on the grid for these steps", file=sys.stderr)
        return 1
    print(f"T-minimal on the grid: T {best['T']:,.2f}, Q {best['qubits']:,}, score Q x T {best['T'] * best['qubits']:.6e}")
    print("in `submittedFullRunDesign`:")
    for f in tuned:
        units, scale = choice[f].split("e-")
        backend = ".catalytic" if families[f]["backend"] == "catalytic" else ".rossSelinger"
        print(f"    {f} := some ⟨{backend}, .approximate ⟨{units}, {scale}, by decide, by decide, by decide⟩⟩")
    for s in a.steps:
        print(f"    {lean_line(s, choice[s])}    -- W = {best['W'][s]}")
    print("then build the file and price the document with `starter.py forshor-doc` for the row's numbers.")
    if a.json:
        a.json.write_text(json.dumps({"steps": {s: choice[s] for s in a.steps}, "qft": {f: choice[f] for f in tuned},
                                      "T": best["T"], "qubits": best["qubits"], "W": best["W"]}, indent=1) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
