"""The board rules a tree submission must meet beyond validity.

Validity is Lean's (C1-C4 per band, sorted thresholds, `wellFormed`). These are the rules of the boards a result is
ranked on, the same ones the policy route applies:

  * the exact width rule and the one-qubit negation (`widthRule := .exact`, `negation := .oneQubit`), the options the
    boards price;
  * at most `MAX_POLICY_BANDS` bands, the publisher's limit;
  * every point is one the boards admit: 0, infinity, or a signed power of two or its reciprocal
    (`TableGeneration/Spec.lean`, `validPoint?`). ForShor's own `Point` admits more (3, 1/3, ...), so a tree with such a
    point can be kernel-checked and priced, but it is REFUSED here, with the point named. This route does not widen the
    boards' point set.

Nothing here constrains the tree's shape: siblings may name bands of any arity.
"""
from __future__ import annotations

from typing import List

from .mirror import dyadic

MAX_POLICY_BANDS = 256          # evaluation/intake_v2.py: shared with the publisher's validators
#: The boards a tree is ranked on, and the width it is priced at.
BOARDS = {"pp": {"kind": "pp", "n": 2048}, "full": {"kind": "full", "n": 2048}}
POINT_RULE = ("the boards admit only the points 0, infinity and signed powers of two or their reciprocals "
              "(TableGeneration/Spec.lean, validPoint?)")


class BoardRefused(ValueError):
    def __init__(self, rule: str, detail: str):
        super().__init__(f"{rule}: {detail}")
        self.rule, self.detail = rule, detail


def _point_text(point) -> str:
    reciprocal, value = point
    if not reciprocal:
        return str(value)
    return "infinity" if value == 0 else f"{'-' if value < 0 else ''}1/{abs(value)}"


def non_dyadic_points(raw: dict) -> List[str]:
    """Every point of every band that the boards do not admit, as `band i, point j = p` (both counted from 0)."""
    return [f"band {i}, point {j} = {_point_text(p)}"
            for i, band in enumerate(raw["bands"]) for j, p in enumerate(band["points"]) if not dyadic(p)]


def check(raw: dict, board: str) -> None:
    """Raise `BoardRefused` naming the first rule the printed submission breaks on `board`."""
    if board not in BOARDS:
        raise BoardRefused("board", f"unknown board {board!r}; the tree route ranks on {sorted(BOARDS)}")
    if not raw["exact_widths"]:
        raise BoardRefused("options", "the boards require the exact width rule (`widthRule := .exact` on the bands)")
    if raw["scratch_negation"]:
        raise BoardRefused("options", "the boards require the one-qubit negation (omit `negation`, or `negation := .oneQubit`)")
    if len(raw["bands"]) > MAX_POLICY_BANDS:
        raise BoardRefused("format", f"a policy may contain at most {MAX_POLICY_BANDS} bands; found {len(raw['bands'])}")
    if not raw["bands"]:
        raise BoardRefused("format", "a tree needs at least one band")
    bad = non_dyadic_points(raw)
    if bad:
        raise BoardRefused("points", f"{'; '.join(bad[:6])}{' (and more)' if len(bad) > 6 else ''}: {POINT_RULE}. "
                                     "The tree is otherwise admissible; replace these points to be ranked")
