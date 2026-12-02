"""The CMA leaf's live qubits, `phase_overlay.LEAF_QUBITS`, against an allocation walk of the leaf circuit itself.

The formula is symbolic in the leaf's widths (lx, lz), the register width W and the control. Here it is held to the
program-order peak of `cma_leaf.CmaProductLeaf` (every composite in its own order, children inlined; Allocate / And add
their target bits, Free / And-dagger remove them) at shapes from 2 x 3 to the 106 x 106 leaves of the widest planner
policy, asymmetric ones included, at both ends of the register grid and with and without the control. The rows include
one full-width row (a digit below G, so L = W), which is what attains W - 2.
"""
import pytest

from export_v2 import engine, phase_overlay as po

engine.load()

from export_v2 import cma_leaf  # noqa: E402


def program_order_peak(bloq, memo):
    """Peak clean ancillas of `bloq` in program order. A bloq that does not decompose is atomic: its only ancillas are
    its net right-minus-left register bits (And, Allocate, Free and the Clifford gates used here)."""
    if bloq in memo:
        return memo[bloq]
    from qualtran import DecomposeNotImplementedError, DecomposeTypeError
    from qualtran.bloqs.bookkeeping import Join, Split

    def net(b):
        return sum(r.total_bits() for r in b.signature.rights()) - sum(r.total_bits() for r in b.signature.lefts())

    try:
        cb = bloq.decompose_bloq()
    except (DecomposeTypeError, DecomposeNotImplementedError):
        memo[bloq] = max(net(bloq), 0)
        return memo[bloq]
    live = peak = 0
    for binst, _, _ in cb.iter_bloqsoqs():
        b = binst.bloq
        if isinstance(b, (Split, Join)):
            continue
        peak = max(peak, live + program_order_peak(b, memo))
        live += net(b)
    assert live == net(bloq), f"{bloq}: allocations do not balance"
    memo[bloq] = peak
    return peak


SHAPES = [(2, 3), (3, 2), (5, 7), (11, 11), (10, 11), (11, 10), (33, 33), (40, 40), (43, 43), (80, 80), (106, 106)]


@pytest.mark.slow
@pytest.mark.parametrize("lx,lz", SHAPES)
@pytest.mark.parametrize("W", [32, 64])
@pytest.mark.parametrize("controlled", [False, True])
def test_the_symbolic_live_set_is_the_leaf_circuits(lx, lz, W, controlled):
    G = 4
    rows = ((0, 1), (G + 5, -1), (G + 9, 1))       # j = 0 < G: a full-width row
    leaf = cma_leaf.CmaProductLeaf(lx, lz, W, G, rows, controlled)
    walked = program_order_peak(leaf, {})
    assert walked == po.leaf_qubits(lx, lz, W, controlled), (lx, lz, W, controlled, walked)


def test_the_formula_is_one_symbolic_expression():
    """The published rule and the priced number are the same expression: lx + lz + Max(2 lz + 1, q + W - 2)."""
    import sympy as sp

    lx, lz, W, q = po.LEAF_QUBITS_SYMBOLS
    assert sp.simplify(po.LEAF_QUBITS - (lx + lz + sp.Max(2 * lz + 1, q + W - 2))) == 0
    assert po.leaf_qubits(11, 11, 42, False) == 22 + max(23, 40) == 62
    assert po.leaf_qubits(106, 106, 38, True) == 212 + max(213, 212 + 36) == 460
    assert po.QUBIT_RULE == "the step's phase gains n + max(2 lz + 1, q + W - 2), q = n when controlled"
