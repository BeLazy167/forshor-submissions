"""Pin a built synthesis table for the `direct` method (or a base build merged with its extension), and re-run the checks.

    python scripts/synthesis_table_swap.py --base <table-v1.json> [--ext <table-v1-ext.json>] [--provisional] \
        [--python <engine python>]

What it does, in order, and it stops at the first failure:

1. checks every builder file: the table schema, its own digest (`sha256` over the sorted, indent-1 body), zero
   monotonicity breaches (re-checked), a clean synthback checkout, and the builder sha256 the current pin names;
2. merges a base and an extension build (same schema, salt, modulus, builder, confidence and stopping rule; disjoint grid
   points; the seam re-checked for monotonicity), as the table builder's own merge;
3. keeps the `direct` columns only (fallback and mixed fallback are priced by the engine's KLMPP laws, not by the
   table), replaces each workstation path in the provenance by a placeholder, and writes
   `evaluation/export_v2/data/synthesis/table-v1.json` and its `pin.json` (`provisional` false unless asked);
4. runs the synthesis-method tests and the error-budget check (`--runslow`) from the repository root.

The vendored copy in the starter pack follows the same file names, so the pack picks the new table up when it is rebuilt.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "evaluation" / "export_v2" / "data" / "synthesis"
TABLE_NAME = "table-v1.json"
SCHEMA = "forshor.f5-synthesis-table/v1"
MERGE_KEYS = ("schema", "salt", "modulus", "builder_sha256", "conf", "target_halfwidth", "round", "cap")
PLACEHOLDER = "$SYNTHBACK"


def body_sha256(table: dict) -> str:
    return hashlib.sha256(json.dumps({k: v for k, v in table.items() if k != "sha256"}, sort_keys=True, indent=1)
                          .encode()).hexdigest()


def breaches(table: dict) -> list:
    pts = sorted(table["points"], key=lambda p: Fraction(p["eps"]), reverse=True)
    out = []
    for a, b in zip(pts, pts[1:]):
        for m, ra in a["methods"].items():
            rb = b["methods"].get(m)
            if rb is not None and rb["upper"] < ra["mean"] - max(ra.get("clt", 0.0), ra.get("eb", 0.0)):
                out.append((m, a["eps"], b["eps"]))
    return out


def check_built(path: Path, builder: str) -> dict:
    raw = path.read_bytes()
    table = json.loads(raw)
    problems = []
    if table.get("schema") != SCHEMA:
        problems.append(f"schema {table.get('schema')!r}")
    if table.get("provisional"):
        problems.append("a provisional snapshot, not a build")
    if body_sha256(table) != table.get("sha256"):
        problems.append("its own digest does not hold")
    if table.get("monotonicity_breaches") or breaches(table):
        problems.append("monotonicity breaches")
    prov = table.get("provenance") or {}
    if prov.get("builder_sha256") != builder or table.get("builder_sha256") != builder:
        problems.append(f"builder {prov.get('builder_sha256')} is not the pinned {builder}")
    if prov.get("synthback_dirty") is not False:
        problems.append("built from a dirty synthback checkout")
    if problems:
        raise SystemExit(f"{path}: refused: {'; '.join(problems)}")
    return table


def merge(tables: list) -> dict:
    first = tables[0]
    for t in tables[1:]:
        diff = [k for k in MERGE_KEYS if t.get(k) != first.get(k)]
        if diff:
            raise SystemExit(f"tables differ in {diff}")
    eps = [p["eps"] for t in tables for p in t["points"]]
    if len(set(eps)) != len(eps):
        raise SystemExit("tables share grid points")
    merged = {k: first.get(k) for k in MERGE_KEYS}
    merged.update(population=first.get("population"), value=first.get("value"), eps_metric=first.get("eps_metric"),
                  parts=[{"sha256": t["sha256"], "points": len(t["points"]),
                          "bits": [min(p["bits"] for p in t["points"]), max(p["bits"] for p in t["points"])],
                          "provenance": t.get("provenance"), "wall_s": t.get("wall_s")} for t in tables],
                  points=sorted((p for t in tables for p in t["points"]), key=lambda p: p["bits"]))
    merged["monotonicity_breaches"] = [{"method": m, "coarse_eps": a, "fine_eps": b} for m, a, b in breaches(merged)]
    if merged["monotonicity_breaches"]:
        raise SystemExit(f"the merged table breaks monotonicity at the seam: {merged['monotonicity_breaches']}")
    merged["sha256"] = body_sha256(merged)
    return merged


KEEP = "direct"


def trim(table: dict) -> dict:
    """The table with the `direct` columns only; refused when a point lacks them."""
    out = json.loads(json.dumps(table))
    for p in out["points"]:
        if KEEP not in p["methods"]:
            raise SystemExit(f"grid point {p['eps']} has no {KEEP!r} column")
        p["methods"] = {KEEP: p["methods"][KEEP]}
    out["monotonicity_breaches"] = [b for b in out.get("monotonicity_breaches", []) if b.get("method") == KEEP]
    return out


def redact(table: dict) -> tuple:
    out = json.loads(json.dumps(table))
    fields = {}
    if isinstance(out.get("provenance"), dict) and out["provenance"].get("synthback_root"):
        out["provenance"]["synthback_root"] = PLACEHOLDER
        fields["provenance.synthback_root"] = PLACEHOLDER
    for i, part in enumerate(out.get("parts") or []):
        if isinstance(part.get("provenance"), dict) and part["provenance"].get("synthback_root"):
            part["provenance"]["synthback_root"] = PLACEHOLDER
            fields[f"parts.{i}.provenance.synthback_root"] = PLACEHOLDER
    return out, fields


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(prog="synthesis_table_swap")
    ap.add_argument("--base", type=Path, required=True, help="the builder's table-v1.json")
    ap.add_argument("--ext", type=Path, help="the builder's table-v1-ext.json, merged with the base")
    ap.add_argument("--provisional", action="store_true", help="keep the provisional marker")
    ap.add_argument("--python", default=sys.executable, help="the engine environment's python, for the checks")
    ap.add_argument("--no-check", action="store_true", help="write the pin without running the checks")
    a = ap.parse_args(argv)
    old = json.loads((DATA / "pin.json").read_text())
    builder = old["builderSha256"]
    built = [check_built(a.base, builder)] + ([check_built(a.ext, builder)] if a.ext else [])
    table = merge(built) if a.ext else built[0]
    built_bytes = (json.dumps(table, sort_keys=True, indent=1) + "\n").encode()
    if not a.ext and built_bytes != a.base.read_bytes():
        raise SystemExit(f"{a.base}: not in the builder's serialization (sorted keys, indent 1)")
    stored, fields = redact(trim(table))
    stored_bytes = (json.dumps(stored, sort_keys=True, indent=1) + "\n").encode()
    bits = sorted(p["bits"] for p in table["points"])
    first_prov = table.get("provenance") or table["parts"][0]["provenance"]
    pin = {"schema": "forshor.synthesis-table-pin/v1", "table": TABLE_NAME,
           "fileSha256": hashlib.sha256(stored_bytes).hexdigest(), "tableSha256": table["sha256"],
           "storedSha256": body_sha256(stored), "builtFileSha256": hashlib.sha256(built_bytes).hexdigest(),
           "transforms": {"methods": [KEEP], "redactions": fields},
           "transformRule": old.get("transformRule"),
           "provisional": bool(a.provisional),
           **({"provisionalReason": "kept provisional by the operator at pin time"} if a.provisional else {}),
           "grid": {"bitsMin": bits[0], "bitsMax": bits[-1], "step": 0.25, "points": len(bits)},
           "population": old.get("population"), "builderSha256": builder,
           "synthback": first_prov.get("synthback_commit"), "pygridsynth": first_prov.get("pygridsynth"),
           "stopping": old.get("stopping"),
           "checks": {"monotonicityBreaches": 0, "uncertified": 0, "synthesisErrors": 0},
           **({"parts": [{"tableSha256": p["sha256"], "bits": p["bits"], "points": p["points"]} for p in table["parts"]]}
              if a.ext else {})}
    (DATA / TABLE_NAME).write_bytes(stored_bytes)
    (DATA / "pin.json").write_text(json.dumps(pin, indent=1) + "\n")
    print(f"pinned {TABLE_NAME}: {len(bits)} points, {bits[0]}-{bits[-1]} bits, table {table['sha256'][:16]}, "
          f"file {pin['fileSha256'][:16]}, provisional {pin['provisional']}")
    if a.no_check:
        return 0
    tests = ["evaluation/export_v2/pytests/test_synthesis_methods.py",
             "evaluation/export_v2/pytests/test_synthesis_error_budget.py"]
    if a.provisional is False:
        print("note: test_the_pinned_table_is_the_file_its_pin_names_and_is_marked_provisional expects the provisional "
              "marker; update it together with this pin")
    return subprocess.run([a.python, "-B", "-m", "pytest", "-q", "-p", "no:cacheprovider", "--runslow", *tests],
                          cwd=ROOT).returncode


if __name__ == "__main__":
    raise SystemExit(main())
