"""Write a tree submission file from plain data.

The input is the same shape ForShor prints (`raw` of `forshor_tree_policy_submission`): bands with their tables,
the two policy options, and the tree in preorder (0 leaf, 1 bands, 2 band arity children...). So a printed document
can be turned back into a submission file, and a program can emit candidates without writing Lean.

    python -m tree_route.starter raw.json > TableGeneration/Submission/Policy.lean      (from evaluation/)
    python -m tree_route.starter --example mixed
"""
from __future__ import annotations

from . import NAMESPACE
from .mirror import OPS, parse_tree, validate_raw

HEADER = ("import ForShor.ShorVerification.Framework.ToomCookTable\n"
          "import ForShor.ShorVerification.Framework.Policy\n"
          "import ForShor.ShorVerification.Submission.Decide\n\n"
          f"namespace {NAMESPACE}\n\n"
          "open Shor Operations")

#: Two tables that upstream's own templates ship and kernel-check.
TOOM3 = {"k": 3,
         "points": [[False, 0], [False, -1], [False, 1], [False, -2], [False, 2]],
         "ops": [[4, 0], [3, 0, 1, 1, 0], [3, 0, 2, 0, 0], [4, 0], [3, 0, 2, 1, 0], [3, 0, 1, 0, 0],
                 [3, 0, 1, 0, 0], [3, 0, 2, 0, 0], [4, 0], [3, 0, 2, 1, 0], [3, 0, 1, 1, 0], [3, 0, 1, 1, 1],
                 [3, 0, 2, 0, 2], [4, 0], [3, 0, 2, 1, 2], [3, 0, 1, 0, 1], [3, 0, 1, 0, 1], [3, 0, 2, 0, 2],
                 [4, 0], [3, 0, 2, 1, 2], [3, 0, 1, 1, 1]]}
KARATSUBA = {"k": 2,
             "points": [[False, 0], [False, -1], [False, 1]],
             "ops": [[4, 0], [2, 1], [3, 0, 1, 0, 0], [4, 0], [2, 1], [3, 0, 1, 0, 0], [3, 0, 1, 0, 0], [4, 0],
                     [3, 0, 1, 1, 0]]}


def flatten(node) -> list[int]:
    """Preorder encoding of a nested tree: 'leaf', 'bands' or ('node', band, [children])."""
    if node == "leaf":
        return [0]
    if node == "bands":
        return [1]
    _, band, children = node
    out = [2, band, len(children)]
    for child in children:
        out.extend(flatten(child))
    return out


def submission(bands: list[tuple[int, dict]], tree, *, exact_widths=True, scratch_negation=False) -> dict:
    return {"bands": [{"threshold": threshold, **table} for threshold, table in bands],
            "exact_widths": exact_widths, "scratch_negation": scratch_negation, "tree": flatten(tree)}


def _int(value: int) -> str:
    return str(value) if value >= 0 else f"({value})"


def _op(op: list[int]) -> str:
    name = OPS[op[0]][0]
    if name == "addScaled":
        return f"valid_ops.addScaled {op[1]} {op[2]} {'true' if op[3] else 'false'} {op[4]}"
    return f"valid_ops.{name} " + " ".join(map(str, op[1:]))


def _tree(node) -> str:
    if node in ("leaf", "bands"):
        return "." + node
    _, band, children = node
    return f".node {band} {len(children)} ![" + ", ".join(_tree(child) for child in children) + "]"


def template(raw: dict) -> str:
    """Lean source of the submission described by `raw`."""
    validate_raw(raw)
    out = [HEADER]
    for index, band in enumerate(raw["bands"]):
        name = f"band{index}"
        points = ", ".join(f"Point.{'frac' if reciprocal else 'int'} {_int(value)}"
                           for reciprocal, value in band["points"])
        ops = "\n  , ".join(_op(op) for op in band["ops"])
        out += [f"abbrev {name}K : ℕ := {band['k']}",
                f"def {name}Pts : List Point :=\n  [{points}]",
                f"def {name}Ops : Prog {name}K :=\n  [ {ops}\n  ]" if band["ops"]
                else f"def {name}Ops : Prog {name}K := []",
                f"theorem {name}Hpts : {name}Pts.length = q {name}K := rfl",
                f"def {name} : ShorLoweringSetup where\n"
                f"  k := {name}K\n"
                f"  hk := by decide\n"
                f"  pts := {name}Pts\n"
                f"  hpts := {name}Hpts\n"
                f"  good := goodToomCookPoints_of_distinct {name}Hpts (by decide +kernel)\n"
                f"  ops := {name}Ops\n"
                f"  consumes := by decide +kernel\n"
                f"  returns := by decide +kernel"]
    pairs = ", ".join(f"({band['threshold']}, band{index})" for index, band in enumerate(raw["bands"]))
    options = ("\n  widthRule := .exact" if raw["exact_widths"] else "") + \
              ("\n  negation := .scratch" if raw["scratch_negation"] else "")
    out += [f"def bands : ShorPolicySubmission where\n  bands := [{pairs}]\n  sorted := by decide{options}",
            f"def tree : ShorLoweringTree :=\n  {_tree(parse_tree(raw['tree']))}",
            "def policy : ShorTreeSubmission where\n"
            "  bands := bands\n"
            "  tree := tree\n"
            "  wellFormed := by decide +kernel",
            f"end {NAMESPACE}"]
    return "\n\n".join(out) + "\n"


REFERENCE_BANDS = [(40, TOOM3), (14, KARATSUBA)]

EXAMPLES = {
    # The width-keyed reference policy, as a tree: upstream's shipped two-band policy.
    "bands": lambda: submission(REFERENCE_BANDS, "bands"),
    # No recursion at all: the schoolbook grid.
    "leaf": lambda: submission(REFERENCE_BANDS, "leaf"),
    # One Toom-3 level at the root whatever the width (five checkpoints), then the thresholds.
    "toom3-root": lambda: submission(REFERENCE_BANDS, ("node", 0, ["bands"] * 5)),
    # Karatsuba at the root (three checkpoints), then the thresholds.
    "karatsuba-root": lambda: submission(REFERENCE_BANDS, ("node", 1, ["bands"] * 3)),
    # The five checkpoints of one Toom-3 step continuing four different ways, two of them as siblings of different
    # arity (a Karatsuba node with three children, a Toom-3 node with five): no width-keyed policy expresses it.
    # This is ForShor's shipped `TreePolicyTemplate.lean`.
    "mixed": lambda: submission(REFERENCE_BANDS, ("node", 0, [
        "bands", ("node", 1, ["bands", "leaf", "bands"]), "bands", "leaf", ("node", 0, ["bands"] * 5)])),
}


def main(argv=None) -> int:
    import argparse
    import json
    import sys
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("raw", nargs="?", help="a JSON file with the `raw` shape (or a printed document carrying `raw`)")
    group.add_argument("--example", choices=sorted(EXAMPLES))
    args = parser.parse_args(argv)
    if args.example:
        raw = EXAMPLES[args.example]()
    else:
        with open(args.raw, encoding="utf-8") as handle:
            data = json.load(handle)
        raw = data["raw"] if isinstance(data, dict) and "raw" in data and "schema" in data else data
    sys.stdout.write(template(raw))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
