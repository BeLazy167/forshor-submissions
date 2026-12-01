"""The per-round enumeration of a catalytic phase-product step: pure integer and numpy work, no engine.

Kept apart from `phase_overlay` so that worker processes import only this (numpy and hashlib), and run as
`python -m export_v2.phase_rounds` with their jobs pickled on stdin: a worker never re-imports the caller's `__main__`.
"""
from __future__ import annotations

from hashlib import sha256
import pickle
import sys

import numpy as np

_M64 = (1 << 64) - 1



def _columns(zs, ms, f_top, fs):
    """`_columns_exact`, in two-word numpy arithmetic (Z < 2^128); equal to it on every input (tested)."""
    if any(F >= f_top for F in fs):
        raise ValueError(f"turn words of {f_top} bits cannot fix a constant of {max(fs)} bits")
    if f_top > 127 or not zs:
        return _columns_exact(zs, ms, f_top, fs)
    m = np.asarray(ms, dtype=np.int64)
    lo = np.fromiter((z & _M64 for z in zs), dtype=np.uint64, count=len(zs))
    hi = np.fromiter((z >> 64 for z in zs), dtype=np.uint64, count=len(zs))
    one, s63 = np.uint64(1), np.uint64(63)
    cols = {}
    for F in fs:
        k = f_top - F
        lo2 = lo + np.uint64(1 << (k - 1)) if k <= 64 else lo
        hi2 = hi + (lo2 < lo).astype(np.uint64) if k <= 64 else hi + np.uint64(1 << (k - 65))
        if k < 64:
            klo = (lo2 >> np.uint64(k)) | (hi2 << np.uint64(64 - k))
            khi = hi2 >> np.uint64(k)
        else:
            klo, khi = hi2 >> np.uint64(k - 64), np.zeros_like(hi2)
        if F < 64:
            klo, khi = klo & np.uint64((1 << F) - 1), np.zeros_like(khi)
        else:
            khi = khi & np.uint64((1 << (F - 64)) - 1)
        dlo, dhi = klo << one, (khi << one) | (klo >> s63)
        slo = klo + dlo
        shi = khi + dhi + (slo < klo).astype(np.uint64)
        xlo, xhi = slo ^ klo, shi ^ khi
        words = np.stack([(xlo >> one) | (xhi << s63), xhi >> one], axis=1)
        bits = np.unpackbits(words.view(np.uint8), axis=1, bitorder="little")[:, :F + 1]
        cols[F] = m @ bits.astype(np.int64)
    return cols


def _columns_exact(zs, ms, f_top, fs):
    """For each F in `fs`: the multiplicity-weighted count of nonzero NAF digits of K_F at each position j.

    K_F = round_half_up(frac(tau) 2^F) mod 2^F = ((Z + 2^(k-1)) >> k) mod 2^F with k = f_top - F >= 1, exact because
    floor(x / 2^k) = floor(floor(x) / 2^k). The NAF's nonzero positions are the set bits of ((3 K) ^ K) >> 1."""
    m = np.asarray(ms, dtype=np.int64)
    words = (f_top + 2 + 63) // 64
    cols = {}
    for F in fs:
        k = f_top - F
        mask_f = (1 << F) - 1
        digits = []
        for z in zs:
            K = ((z + (1 << (k - 1))) >> k) & mask_f
            digits.append(((3 * K) ^ K) >> 1)
        arr = np.empty((len(digits), words), dtype=np.uint64)
        for w in range(words):
            arr[:, w] = np.fromiter(((d >> (64 * w)) & _M64 for d in digits), dtype=np.uint64, count=len(digits))
        bits = np.unpackbits(arr.view(np.uint8), axis=1, bitorder="little")[:, :F + 1]
        cols[F] = m @ bits.astype(np.int64)
    return cols


def _grid_counts(cols, grid):
    """`[(sum Ands, nu_lo)]` per grid point, in grid order, from the digit columns."""
    out = []
    for W, G in grid:
        F = W + G
        c = cols[F]
        j = np.arange(len(c))
        live = j < F
        cost = np.maximum(F - np.maximum(j, G) - 2, 0)
        out.append((int((c[live] * cost[live]).sum()), int(c[(j < G) & live].sum())))
    return out


def _reduced(items, N):
    """Each weight as (num mod N den, den): the turn frac(r num / (N den)) only depends on num mod N den."""
    return [(num % (N * den), den) for num, den, *_ in items]


def _round_floors(reduced, r, N, f_top):
    """Z = floor(frac(r w / (N den)) 2^f_top) per weight, exactly.

    For den = 1 with A = floor(r 2^P / N), P = f_top + bits(N) + 64: r w 2^P / N lies in [A w, A w + w), so Z is bits
    [P - f_top, P) of A w unless the bits below them are within w of a carry (probability < 2^-64), where the exact
    division is taken instead."""
    shift = N.bit_length() + 64
    P = f_top + shift
    A = (r << P) // N
    low_mask, top_mask, edge = (1 << shift) - 1, (1 << f_top) - 1, 1 << shift
    out = []
    for w, den in reduced:
        if den == 1:
            t = A * w
            if (t & low_mask) + w < edge:
                out.append((t >> shift) & top_mask)
                continue
        nd = N * den
        out.append(((r * w) % nd << f_top) // nd)
    return out


def rounds_worker(args):
    """Per round of a chunk: the grid's (sum Ands, nu_lo) and the Merkle root of the round's turn words.
    Pure integer and numpy work; no engine."""
    reduced, ms, rs, N, f_top, fs, grid = args
    out = []
    for r in rs:
        zs = _round_floors(reduced, r, N, f_top)
        out.append((_grid_counts(_columns(zs, ms, f_top, fs), grid), merkle_root(zs)))
    return out


# ----------------------------------------------------------------------------- the Merkle tree over a call's turn words


def _leaf(j, z):
    return sha256(b"\x00" + f"{j}:{z:x}".encode()).digest()


def merkle_levels(zs):
    """The tree's levels, leaves first: leaf j is sha256(0x00 || "{j}:{Z in lowercase hex}"), a node is
    sha256(0x01 || left || right), and a level's last node without a sibling is carried up unchanged."""
    level = [_leaf(j, z) for j, z in enumerate(zs)]
    out = [level]
    while len(level) > 1:
        nxt = [sha256(b"\x01" + level[i] + level[i + 1]).digest() for i in range(0, len(level) - 1, 2)]
        if len(level) % 2:
            nxt.append(level[-1])
        out.append(nxt)
        level = nxt
    return out


def merkle_root(zs):
    return merkle_levels(zs)[-1][0].hex()


def merkle_path(levels, j):
    """The siblings from leaf j up to the root, lowest first (a carried-up node has none at that level)."""
    out = []
    for level in levels[:-1]:
        sib = j ^ 1
        if sib < len(level):
            out.append(level[sib].hex())
        j //= 2
    return out


def merkle_verify(root, j, z, n, path):
    """True when leaf j of n, with turn word z, reaches `root` along `path`."""
    h, it = _leaf(j, z), iter(path)
    while n > 1:
        if j ^ 1 < n:
            s = bytes.fromhex(next(it))
            h = sha256(b"\x01" + (s + h if j & 1 else h + s)).digest()
        j, n = j // 2, (n + 1) // 2
    return h.hex() == root and next(it, None) is None


def main():
    jobs = pickle.load(sys.stdin.buffer)
    pickle.dump([rounds_worker(job) for job in jobs], sys.stdout.buffer, protocol=pickle.HIGHEST_PROTOCOL)


if __name__ == "__main__":
    main()
