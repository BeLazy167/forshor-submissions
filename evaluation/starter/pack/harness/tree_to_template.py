#!/usr/bin/env python3
"""Write a tree submission file (`Policy.lean` declaring `TreePolicySubmission.policy : ShorTreeSubmission`) from plain data.

    python harness/tree_to_template.py raw.json > Policy.lean
    python harness/tree_to_template.py --example mixed > Policy.lean

The input is the shape ForShor prints for a tree submission (`raw` of `lake exe forshor_tree_policy_submission`): the
bands with their tables (`threshold`, `k`, `points` as [is_reciprocal, integer], `ops` as [code, args...] with codes
0 shiftL, 1 shiftR, 2 negate, 3 addScaled, 4 phaseProduct), the two options, and the tree in preorder
(0 leaf, 1 bands, 2 band arity children...). A node's children are independent trees: siblings may name bands of
different arity. The same writer as the boards' (`evaluation/tree_route/starter.py`), standalone.
"""
from __future__ import annotations

OPS = {0: ("shiftL", 3), 1: ("shiftR", 3), 2: ("negate", 2), 3: ("addScaled", 5), 4: ("phaseProduct", 2)}

class BadDocument(ValueError):
    """The data is not in the expected shape."""

def _nat(value, where):
    if type(value) is not int or value < 0:
        raise BadDocument(f"{where}: expected a natural number")
    return value

def validate_raw(raw) -> dict:
    """Shape check of the `raw` field. Returns it."""
    if not isinstance(raw, dict) or set(raw) != {"bands", "exact_widths", "scratch_negation", "tree"}:
        raise BadDocument("raw: unexpected fields")
    if type(raw["exact_widths"]) is not bool or type(raw["scratch_negation"]) is not bool:
        raise BadDocument("raw: options must be booleans")
    if not isinstance(raw["bands"], list) or not isinstance(raw["tree"], list):
        raise BadDocument("raw: bands and tree must be lists")
    for index, band in enumerate(raw["bands"]):
        where = f"bands[{index}]"
        if not isinstance(band, dict) or set(band) != {"threshold", "k", "points", "ops"}:
            raise BadDocument(f"{where}: unexpected fields")
        _nat(band["threshold"], where), _nat(band["k"], where)
        if not isinstance(band["points"], list) or not isinstance(band["ops"], list):
            raise BadDocument(f"{where}: points and ops must be lists")
        for point in band["points"]:
            if (not isinstance(point, list) or len(point) != 2 or type(point[0]) is not bool
                    or type(point[1]) is not int):
                raise BadDocument(f"{where}: a point is [is_reciprocal, integer]")
        for op in band["ops"]:
            if not isinstance(op, list) or not op or op[0] not in OPS or len(op) != OPS[op[0]][1]:
                raise BadDocument(f"{where}: malformed operation {op!r}")
            for number in op:
                _nat(number, where)
    for number in raw["tree"]:
        _nat(number, "tree")
    return raw

def parse_tree(tree: list[int]):
    """Nested form of the preorder encoding: 'leaf', 'bands' or ('node', band, [children])."""
    def parse(position):
        if position >= len(tree):
            raise BadDocument("tree: truncated")
        tag = tree[position]
        if tag == 0:
            return "leaf", position + 1
        if tag == 1:
            return "bands", position + 1
        if tag != 2 or position + 2 >= len(tree):
            raise BadDocument("tree: malformed node")
        band, arity, position = tree[position + 1], tree[position + 2], position + 3
        children = []
        for _ in range(arity):
            child, position = parse(position)
            children.append(child)
        return ("node", band, children), position

    node, end = parse(0)
    if end != len(tree):
        raise BadDocument("tree: trailing data")
    return node


HEADER = ("import ForShor.ShorVerification.Framework.ToomCookTable\n"
          "import ForShor.ShorVerification.Framework.Policy\n"
          "import ForShor.ShorVerification.Submission.Decide\n\n"
          "namespace TreePolicySubmission\n\n"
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
            "end TreePolicySubmission"]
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
