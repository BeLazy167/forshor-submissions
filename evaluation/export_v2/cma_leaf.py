"""The constant-multiply-accumulate (CMA) phase leaf as a Qualtran circuit.

A product leaf owes exp(2 pi i tau p) on the n-bit two's-complement product p = s(x) s(z), n = lx + lz. Instead of n
rotations, the CMA leaf adds multiples of p into the shared W-qubit phase-gradient register

    |Phi_W> = 2^(-W/2) sum_k exp(-2 pi i k / 2^W) |k>        (the engine's `CatalystPrep`),

and adding V into it applies the phase exp(+2 pi i V / 2^W) and returns it unchanged. Its most-significant qubit is the
X eigenstate |->.

Rows (spec section 3): K = round_half_up(frac(tau) 2^(W+G)) mod 2^(W+G), NAF(K) = sum_j d_j 2^j. Row (j, d), s = j - G,
adds d floor(p 2^s) (an arithmetic shift, sign-extended) into the slice cat[max(s, 0) .. W) with Gidney's ripple
adder (arXiv:1709.06648); the slice's top wire is the gradient's |-> qubit, so its flip is a phase and the last carry
needs no AND: max(L - 2, 0) ANDs, L = W - max(s, 0). Subtraction is complement, add, complement on the slice below
that wire (X|-> = -|->, applied twice). Rows with s >= W vanish mod 2^W and are dropped.

The leaf: `SignedProduct(lx, lz)` into p, [q = ctrl AND p, n ANDs], the rows on q (or p), [uncompute q], uncompute p.
Every cost is Qualtran's `QECGatesCost` of these bloqs through `cost_conventions.split`; an AND is 4 T and its
uncompute is a measurement (0 T).
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from functools import cached_property, lru_cache
import math

from . import engine

engine.load()

import attrs  # noqa: E402
import numpy as np  # noqa: E402
from qualtran import Bloq, BloqBuilder, QBit, QInt, QUInt, Register, Signature  # noqa: E402
from qualtran.bloqs.basic_gates import CNOT, CZ, XGate, ZGate  # noqa: E402
from qualtran.bloqs.mcmt import And  # noqa: E402
from qualtran.resource_counting import QECGatesCost, get_cost_value  # noqa: E402

from l2q_full import cost_conventions as cc  # noqa: E402
from l2q_full.catalysis.leaf import SignedProduct  # noqa: E402

__all__ = ["CmaRow", "CmaRows", "CmaProductLeaf", "leaf_cost", "naf", "plan_rows"]


def naf(k: int) -> list:
    """Non-adjacent form of k >= 0 as [(j, d)], d in {-1, +1}, j ascending."""
    out, j = [], 0
    while k:
        if k & 1:
            d = 2 - (k & 3)
            out.append((j, d))
            k -= d
        k >>= 1
        j += 1
    return out


def plan_rows(tau: Fraction, n: int, W: int, G: int) -> tuple:
    """The rows (j, d) of a leaf with turn tau: the NAF digits of K with j - G < W."""
    F = W + G
    K = math.floor((Fraction(tau) % 1) * (1 << F) + Fraction(1, 2)) % (1 << F)
    return tuple((j, d) for j, d in naf(K) if j - G < W)


def _row_ops(n: int, L: int, t: int) -> list:
    """Gidney's ripple adder into an L-wire slice whose top wire is |->; addend bit i is p[min(i + t, n - 1)].

    Wires: ("p", k), ("x", i) (slice, LSB first), ("c", i) (carry c_i, an AND target). The top slice wire is never
    touched: its flip a_top ^ c_top is emitted as Z(a_top) and, at position L - 2, CZ(a ^ c, x ^ c) Z(c)."""
    a = [("p", min(i + t, n - 1)) for i in range(L)]
    x = [("x", i) for i in range(L)]

    def c(i):
        return ("c", i)

    if L == 1:
        return [("Z", a[0])]
    m = L - 2
    fwd, bwd = [], []
    if m >= 1:
        fwd.append(("AND", a[0], x[0], c(1)))
        bwd.append([("ANDdg", a[0], x[0], c(1)), ("CNOT", a[0], x[0])])
    for i in range(1, m):
        fwd += [("CNOT", c(i), a[i]), ("CNOT", c(i), x[i]), ("AND", a[i], x[i], c(i + 1)),
                ("CNOT", c(i), c(i + 1)), ("CNOT", c(i), a[i])]
        bwd.append([("CNOT", c(i), a[i]), ("CNOT", c(i), c(i + 1)), ("ANDdg", a[i], x[i], c(i + 1)),
                    ("CNOT", c(i), a[i]), ("CNOT", a[i], x[i])])
    q = L - 2
    if q == 0:
        mid = [("CZ", a[0], x[0]), ("CNOT", a[0], x[0])]
    else:
        mid = [("CNOT", c(q), a[q]), ("CNOT", c(q), x[q]), ("CZ", a[q], x[q]), ("Z", c(q)),
               ("CNOT", c(q), a[q]), ("CNOT", a[q], x[q])]
    mid.append(("Z", a[L - 1]))
    return fwd + mid + [op for blk in reversed(bwd) for op in blk]


_GATE = {"CNOT": CNOT(), "CZ": CZ(), "Z": ZGate(), "X": XGate(), "AND": And(), "ANDdg": And().adjoint()}


def _split_le(bb, reg):
    return list(bb.split(reg))[::-1]


def _join_le(bb, bits, dtype):
    return bb.join(np.array(bits[::-1]), dtype=dtype)


@attrs.frozen
class CmaRow(Bloq):
    """One row: slice x += d * floor(p / 2^t) (mod 2^L), p a signed n-bit register, x's top wire the gradient's |->.

    Registers: p: QInt(n), x: QUInt(L) (both pass through)."""

    n: int
    L: int
    t: int
    d: int

    def __attrs_post_init__(self):
        if self.n < 1 or self.L < 1 or self.t < 0 or self.d not in (-1, 1):
            raise ValueError(f"CmaRow needs n, L >= 1, t >= 0, d = +-1; got {self}")

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("p", QInt(self.n)), Register("x", QUInt(self.L))])

    @cached_property
    def ops(self) -> list:
        flip = [("X", ("x", i)) for i in range(self.L - 1)] if self.d < 0 else []
        return flip + _row_ops(self.n, self.L, self.t) + flip

    def build_composite_bloq(self, bb: BloqBuilder, p, x):
        w = {("p", k): s for k, s in enumerate(_split_le(bb, p))}
        w.update({("x", i): s for i, s in enumerate(_split_le(bb, x))})
        for op in self.ops:
            g = op[0]
            if g in ("Z", "X"):
                w[op[1]] = bb.add(_GATE[g], q=w[op[1]])
            elif g == "CNOT":
                w[op[1]], w[op[2]] = bb.add(_GATE[g], ctrl=w[op[1]], target=w[op[2]])
            elif g == "CZ":
                w[op[1]], w[op[2]] = bb.add(_GATE[g], q1=w[op[1]], q2=w[op[2]])
            elif g == "AND":
                (w[op[1]], w[op[2]]), w[op[3]] = bb.add(_GATE[g], ctrl=np.array([w[op[1]], w[op[2]]]))
            else:
                w[op[1]], w[op[2]] = bb.add(_GATE[g], ctrl=np.array([w[op[1]], w[op[2]]]), target=w.pop(op[3]))
        return {"p": _join_le(bb, [w[("p", k)] for k in range(self.n)], QInt(self.n)),
                "x": _join_le(bb, [w[("x", i)] for i in range(self.L)], QUInt(self.L))}

    def build_call_graph(self, ssa):
        return dict(Counter(_GATE[op[0]] for op in self.ops))

    def __str__(self):
        return f"CmaRow(n={self.n},L={self.L},t={self.t},{'+' if self.d > 0 else '-'})"


def _as_rows(rows) -> tuple:
    return tuple((int(j), int(d)) for j, d in rows)


@attrs.frozen
class CmaRows(Bloq):
    """The rows of a leaf: for each (j, d), s = j - G, cat[max(s, 0) .. W) += d floor(p 2^s); rows with s >= W dropped.

    Registers: p: QInt(n), cat: QUInt(W) (both pass through; cat's most-significant qubit is the |-> wire)."""

    n: int
    W: int
    G: int
    rows: tuple = attrs.field(converter=_as_rows)

    @cached_property
    def signature(self) -> Signature:
        return Signature([Register("p", QInt(self.n)), Register("cat", QUInt(self.W))])

    @cached_property
    def live_rows(self) -> tuple:
        return tuple((j, d) for j, d in self.rows if j - self.G < self.W)

    def _row(self, j, d):
        s = j - self.G
        return max(s, 0), CmaRow(self.n, self.W - max(s, 0), max(-s, 0), d)

    def build_composite_bloq(self, bb: BloqBuilder, p, cat):
        cb = _split_le(bb, cat)
        for j, d in self.live_rows:
            lo, row = self._row(j, d)
            sl = _join_le(bb, cb[lo:], QUInt(row.L))
            p, sl = bb.add(row, p=p, x=sl)
            cb[lo:] = _split_le(bb, sl)
        return {"p": p, "cat": _join_le(bb, cb, QUInt(self.W))}

    def build_call_graph(self, ssa):
        return dict(Counter(self._row(j, d)[1] for j, d in self.live_rows))


@attrs.frozen
class CmaProductLeaf(Bloq):
    """exp(2 pi i V(s(x) s(z)) / 2^W) through the gradient, V the rows' value; with `controlled`, only when ctrl = 1.

    Registers: [ctrl: QBit], x: QInt(lx), z: QInt(lz), cat: QUInt(W) (all pass through)."""

    lx: int
    lz: int
    W: int
    G: int
    rows: tuple = attrs.field(converter=_as_rows)
    controlled: bool = False

    @property
    def n(self) -> int:
        return self.lx + self.lz

    @cached_property
    def signature(self) -> Signature:
        regs = [Register("ctrl", QBit())] if self.controlled else []
        return Signature(regs + [Register("x", QInt(self.lx)), Register("z", QInt(self.lz)),
                                 Register("cat", QUInt(self.W))])

    def build_composite_bloq(self, bb: BloqBuilder, x, z, cat, ctrl=None):
        n = self.n
        rows = CmaRows(n, self.W, self.G, self.rows)
        p = bb.allocate(dtype=QUInt(n))
        x, z, p = bb.add(SignedProduct(self.lx, self.lz), x=x, z=z, p=p)
        pb = _split_le(bb, p)
        if self.controlled:
            qb = []
            for i in range(n):
                (ctrl, pb[i]), qi = bb.add(And(), ctrl=np.array([ctrl, pb[i]]))
                qb.append(qi)
            q, cat = bb.add(rows, p=_join_le(bb, qb, QInt(n)), cat=cat)
            qb = _split_le(bb, q)
            for i in reversed(range(n)):
                ctrl, pb[i] = bb.add(And().adjoint(), ctrl=np.array([ctrl, pb[i]]), target=qb[i])
        else:
            ps, cat = bb.add(rows, p=_join_le(bb, pb, QInt(n)), cat=cat)
            pb = _split_le(bb, ps)
        x, z, p = bb.add(SignedProduct(self.lx, self.lz, uncompute=True), x=x, z=z, p=_join_le(bb, pb, QUInt(n)))
        bb.free(p)
        out = {"x": x, "z": z, "cat": cat}
        if self.controlled:
            out["ctrl"] = ctrl
        return out

    def build_call_graph(self, ssa):
        cg = Counter({SignedProduct(self.lx, self.lz): 1, SignedProduct(self.lx, self.lz, uncompute=True): 1,
                      CmaRows(self.n, self.W, self.G, self.rows): 1})
        if self.controlled:
            cg[And()] += self.n
            cg[And().adjoint()] += self.n
        return dict(cg)


@lru_cache(maxsize=None)
def _leaf_cost(lx, lz, W, G, rows, controlled):
    leaf = CmaProductLeaf(lx, lz, W, G, rows, controlled)
    c = cc.split(leaf)
    return int(c.base), int(c.rot), int(get_cost_value(leaf, QECGatesCost()).and_bloq)


def leaf_cost(lx: int, lz: int, W: int, G: int, rows, controlled: bool) -> tuple:
    """(T without rotations, rotations, ANDs) of the whole leaf, from Qualtran's cost of `CmaProductLeaf`."""
    return _leaf_cost(int(lx), int(lz), int(W), int(G), _as_rows(rows), bool(controlled))
