"""Per-checkpoint child widths: the Python mirror of ForShor's `Tree.checkpointWidth` (`PhaseProduct/TreeWidths.lean`).

A step still allocates every slot to the common working width W and runs the table at W. At the
l-th `phaseProduct i` the child is called on the low `c_l` bits of slot i, where `c_l` is the
exact signed width of the row held there:

    Wl      = min(wx // k, wz // k)
    chunks  : lower chunks have Wl bits and lie in [0, 2^Wl - 1]; the top chunk has
              t = w - (k-1)*Wl bits and is signed, in [-2^(t-1), 2^(t-1) - 1]  (t = 0: [0, 0])
    row r_l : the register row at the checkpoint, from replaying the ops on the identity state
    D(w, r) = max(max(0, -lo), max(0, hi + 1))   with lo, hi the interval bounds of r over the box
    rw(w,r) = 1 + (least e >= 0 with D <= 2^e)
    c_l     = min(W, max(rw(wx, r_l), rw(wz, r_l)))

One common width per checkpoint serves both operands. Only explicit tree nodes narrow; a `bands`
continuation is upstream's own recursion at the common width.
"""
from __future__ import annotations

from functools import lru_cache


def checkpoint_rows(k: int, ops) -> list[tuple[int, ...]]:
    """Rows held at each phaseProduct, in program order. `ops` are the engine's parsed ops."""
    state = [[int(i == j) for j in range(k)] for i in range(k)]
    rows = []
    for op in ops:
        if isinstance(op, dict):                       # the full-board engine spells ops as records
            name = op["op"]
            op = ((name, op["dst"], op["src"], op["negSrc"], op["shift"]) if name == "addScaled"
                  else (name, op["i"], op.get("n", 0)))
        kind = op[0]
        if kind == "shiftL":
            state[op[1]] = [v << op[2] for v in state[op[1]]]
        elif kind == "shiftR":
            state[op[1]] = [v >> op[2] for v in state[op[1]]]
        elif kind == "negate":
            state[op[1]] = [-v for v in state[op[1]]]
        elif kind == "addScaled":
            _, d, s, neg, sh = op
            sign = -1 if neg else 1
            state[d] = [a + sign * b * (1 << sh) for a, b in zip(state[d], state[s])]
        elif kind == "phaseProduct":
            rows.append(tuple(state[op[1]]))
    return rows


def row_signed_width(w: int, limb: int, k: int, row) -> int:
    lo = hi = 0
    for j, c in enumerate(row):
        if j < k - 1:
            box_lo, box_hi = 0, (1 << limb) - 1
        else:
            t = w - (k - 1) * limb
            box_lo, box_hi = (0, 0) if t == 0 else (-(1 << (t - 1)), (1 << (t - 1)) - 1)
        a, b = c * box_lo, c * box_hi
        lo, hi = lo + min(a, b), hi + max(a, b)
    demand = max(max(0, -lo), max(0, hi + 1))
    e = 0
    while (1 << e) < demand:
        e += 1
    return 1 + e


@lru_cache(maxsize=None)
def _rows(table) -> tuple:
    return tuple(checkpoint_rows(table.k, table.ops))


def checkpoint_widths(table, wx: int, wz: int, common: int) -> list[int]:
    """`c_l` for l = 0 .. 2k-2, given the common working width of the step."""
    limb = min(wx // table.k, wz // table.k)
    return [min(common, max(row_signed_width(wx, limb, table.k, row), row_signed_width(wz, limb, table.k, row)))
            for row in _rows(table)]
