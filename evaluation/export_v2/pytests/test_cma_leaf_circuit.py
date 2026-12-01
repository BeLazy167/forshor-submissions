"""The constant-multiply-accumulate phase leaf as a circuit (`export_v2.cma_leaf`).

* cost: Qualtran's cost split of the rows is 4 sum max(L - 2, 0) T and no rotation; the leaf adds exactly the engine's
  `SignedProduct` and its uncompute, plus n logical-ANDs (4 T each, uncomputed by measurement) when controlled;
* action: the tensor contraction of the rows, and of the whole leaf, on |p> |Phi_W> (the engine's prepared gradient)
  is exp(+2 pi i V / 2^W) |p> |Phi_W>, V the rows' realised value, for every p; the gradient is returned and every
  temporary is back in |0> (the contraction projects them on |0>, so a leak would lose norm);
* control: with ctrl = 0 the controlled leaf is the identity on every basis state.
"""
import math
import random
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from export_v2 import engine  # noqa: E402


def _naf(k):
    out, j = [], 0
    while k:
        if k & 1:
            d = 2 - (k & 3)
            out.append((j, d))
            k -= d
        k >>= 1
        j += 1
    return out


def _plan(tau, n, W, G):
    """(ands, rows) of spec section 3: K = round_half_up(frac(tau) 2^(W+G)), its NAF digits with j - G < W."""
    F = W + G
    K = math.floor((Fraction(tau) % 1) * (1 << F) + Fraction(1, 2)) % (1 << F)
    rows = tuple((j, d) for j, d in _naf(K) if j - G < W)
    return sum(max(W - max(j - G, 0) - 2, 0) for j, _ in rows), rows


def _realised(rows, sp, W, G):
    v = 0
    for j, d in rows:
        s = j - G
        v += d * ((sp << s) if s >= 0 else (sp >> -s))
    return v % (1 << W)


def _tau(rng):
    return Fraction(rng.randrange(1, 10**9), rng.choice([10**9 + 7, 3**17, 1 << rng.randint(1, 40)]))


def _leaves(count, seed):
    rng = random.Random(seed)
    out = []
    for i in range(count):
        n = 22 if i % 2 == 0 else rng.randint(2, 24)
        W = rng.randint(32, 56)
        G = rng.randint(max(n - 12, 0), n)
        out.append((_tau(rng), n, W, G))
    return out


def _gradient(W):
    """The engine's catalyst |Phi_W> = 2^(-W/2) sum_k exp(-2 pi i k / 2^W) |k>, contracted from `CatalystPrep`."""
    engine.load()
    from l2q_full.catalysis.catalyst import CatalystPrep
    g = np.asarray(CatalystPrep(W).tensor_contract()).reshape(-1)
    want = np.exp(-2j * np.pi * np.arange(1 << W) / (1 << W)) / math.sqrt(1 << W)
    g = g * (want[0] / g[0])                                             # the preparation's global phase
    assert np.max(np.abs(g - want)) < 1e-9
    return want


def _cl():
    from export_v2 import cma_leaf
    return cma_leaf


# --------------------------------------------------------------------------- cost


def test_rows_cost_closed_form():
    cl = _cl()
    split = engine.load().fullalg.cc.split
    seen_neg = seen_sub = 0
    for tau, n, W, G in _leaves(200, seed=20261127):
        ands, rows = _plan(tau, n, W, G)
        assert rows == cl.plan_rows(tau, n, W, G)
        c = split(cl.CmaRows(n, W, G, rows))
        assert (c.base, c.rot) == (4 * ands, 0), (tau, n, W, G)
        seen_neg += any(j < G for j, _ in rows)
        seen_sub += any(d < 0 for _, d in rows)
    assert seen_neg and seen_sub


def test_rows_beyond_the_register_are_dropped():
    cl = _cl()
    split = engine.load().fullalg.cc.split
    n, W, G = 22, 40, 16
    _, rows = _plan(Fraction(123456789, 10**9 + 7), n, W, G)
    extra = rows + ((W + G, 1), (W + G + 3, -1))
    assert cl.CmaRows(n, W, G, extra).live_rows == rows
    assert split(cl.CmaRows(n, W, G, extra)) == split(cl.CmaRows(n, W, G, rows))


def test_a_plain_adder_row_would_cost_one_and_more():
    """The |-> top wire is what makes a row L - 2: the engine's plain `Add(QUInt(L))` on the same slice is L - 1."""
    cl = _cl()
    split = engine.load().fullalg.cc.split
    from qualtran import QUInt
    from qualtran.bloqs.arithmetic import Add
    for L in (3, 17, 56):
        assert split(cl.CmaRows(22, L, 0, ((0, 1),))).base == 4 * (L - 2)
        assert split(Add(QUInt(L))).base == 4 * (L - 1)


def test_the_counted_callees_are_the_built_circuit():
    """The costs above read the call graphs; the circuits contracted below are the decompositions. They agree."""
    cl = _cl()
    from qualtran.resource_counting.generalizers import ignore_alloc_free, ignore_split_join
    from qualtran.testing import assert_equivalent_bloq_counts, assert_valid_bloq_decomposition
    rows = _plan(Fraction(987654321, 3**17), 22, 42, 16)[1]
    bloqs = [cl.CmaRow(n, L, t, d) for n, L, t in ((22, 1, 0), (22, 2, 3), (22, 3, 0), (22, 42, 5), (4, 9, 7))
             for d in (1, -1)]
    bloqs += [cl.CmaRows(22, 42, 16, rows), cl.CmaProductLeaf(11, 11, 42, 16, rows, False),
              cl.CmaProductLeaf(11, 10, 42, 16, rows, True)]
    for b in bloqs:
        assert_valid_bloq_decomposition(b)
        assert_equivalent_bloq_counts(b, [ignore_split_join, ignore_alloc_free])


@pytest.mark.parametrize("lx,lz", [(11, 11), (11, 10), (10, 11), (3, 5)])
@pytest.mark.parametrize("controlled", [False, True], ids=["plain", "controlled"])
def test_shell_cost_from_engine(lx, lz, controlled):
    cl = _cl()
    split = engine.load().fullalg.cc.split
    from qualtran.bloqs.mcmt import And
    from l2q_full.catalysis.leaf import SignedProduct
    n, W, G = lx + lz, 42, 16
    _, rows = _plan(Fraction(987654321, 3**17), n, W, G)
    assert (split(And()).base, split(And().adjoint()).base) == (4, 0)      # uncomputed by measurement
    shell = split(SignedProduct(lx, lz)).base + split(SignedProduct(lx, lz, uncompute=True)).base
    assert shell == 2 * 4 * 2 * lx * lz
    rows_t = split(cl.CmaRows(n, W, G, rows)).base
    c = split(cl.CmaProductLeaf(lx, lz, W, G, rows, controlled))
    assert (c.base, c.rot) == (shell + rows_t + (4 * n if controlled else 0), 0)
    t_base, rot, ands = cl.leaf_cost(lx, lz, W, G, rows, controlled)
    assert (t_base, rot) == (c.base, 0) and 4 * ands == t_base


# --------------------------------------------------------------------------- action


def _signed(u, n):
    return u - (1 << n) if u >> (n - 1) & 1 else u


def _row_cases():
    rng = random.Random(5)
    cases = []
    for n in (1, 2, 3, 4):
        for W in (1, 2, 3, 4, 5, 6):
            G = rng.randint(0, n + 1)
            for j in range(W + G):                                         # every single row, both signs
                cases.append((n, W, G, ((j, 1),)))
                cases.append((n, W, G, ((j, -1),)))
            for _ in range(3):
                cases.append((n, W, G, _plan(_tau(rng), n, W, G)[1]))
    return cases


def test_statevector_phase_gradient():
    """Sign: the gradient is exp(-2 pi i k / 2^W) per basis state (the engine's `CatalystPrep`), so adding V applies
    exp(+2 pi i V / 2^W); the opposite sign is checked to fail whenever V is not 0 or 2^(W-1)."""
    cl = _cl()
    for n, W, G, rows in _row_cases():
        U = np.asarray(cl.CmaRows(n, W, G, rows).tensor_contract())       # index: p (MSB first), then cat
        g = _gradient(W)
        out = U @ np.kron(np.eye(1 << n), g[:, None])
        for u in range(1 << n):
            V = _realised(rows, _signed(u, n), W, G)
            col = out[:, u].reshape(1 << n, 1 << W)
            want = np.zeros_like(col)
            want[u] = np.exp(2j * np.pi * V / (1 << W)) * g
            assert np.max(np.abs(col - want)) < 1e-9, (n, W, G, rows, u)
            if 2 * V % (1 << W):
                assert np.max(np.abs(col[u] - np.exp(-2j * np.pi * V / (1 << W)) * g)) > 1e-3


@pytest.mark.parametrize("lx,lz,W,G", [(2, 2, 4, 2), (2, 2, 6, 3), (1, 2, 5, 1), (2, 1, 3, 0)])
def test_the_leaf_is_the_rows_on_the_signed_product(lx, lz, W, G):
    cl = _cl()
    n, rng = lx + lz, random.Random(lx * 100 + W * 10 + G)
    g = _gradient(W)
    for _ in range(3):
        rows = _plan(_tau(rng), n, W, G)[1]
        U = np.asarray(cl.CmaProductLeaf(lx, lz, W, G, rows, False).tensor_contract())
        out = U @ np.kron(np.eye(1 << n), g[:, None])
        for x in range(1 << lx):
            for z in range(1 << lz):
                u = x << lz | z
                V = _realised(rows, _signed(x, lx) * _signed(z, lz), W, G)
                want = np.zeros((1 << n, 1 << W), complex)
                want[u] = np.exp(2j * np.pi * V / (1 << W)) * g
                assert np.max(np.abs(out[:, u].reshape(1 << n, 1 << W) - want)) < 1e-9, (rows, x, z)


@pytest.mark.parametrize("lx,lz,W,G", [(2, 1, 4, 1), (1, 2, 5, 2), (2, 2, 3, 1)])
def test_controlled_q(lx, lz, W, G):
    cl = _cl()
    n, rng = lx + lz, random.Random(7 * W + G)
    g = _gradient(W)
    for _ in range(3):
        rows = _plan(_tau(rng), n, W, G)[1]
        U = np.asarray(cl.CmaProductLeaf(lx, lz, W, G, rows, True).tensor_contract())   # ctrl, x, z, cat
        N = 1 << (n + W)
        assert np.max(np.abs(U[:N, :N] - np.eye(N))) < 1e-9                # ctrl = 0: the identity
        assert np.max(np.abs(U[:N, N:])) < 1e-9 and np.max(np.abs(U[N:, :N])) < 1e-9
        out = U[N:, N:] @ np.kron(np.eye(1 << n), g[:, None])
        for x in range(1 << lx):
            for z in range(1 << lz):
                u = x << lz | z
                V = _realised(rows, _signed(x, lx) * _signed(z, lz), W, G)
                want = np.zeros((1 << n, 1 << W), complex)
                want[u] = np.exp(2j * np.pi * V / (1 << W)) * g
                assert np.max(np.abs(out[:, u].reshape(1 << n, 1 << W) - want)) < 1e-9, (rows, x, z)
