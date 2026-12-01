"""A catalytic phase-product step of the reference modular multiplier, priced on the frozen coherent engine.

This module does not grant publication authority by itself, and it is NOT an epoch input (it lives in `export_v2` for
the reason `qft_overlay` does). It plans the steps; `qft_overlay.price_design` applies the plan to the census and
divides the synthesis pool ONCE over the families' and the steps' allowances together.

THE CONSTRUCTION
-----------------------------------------------------------------------------------------------------
A catalysed step keeps its Toom-Cook recursion unchanged. At every product leaf (`leaf_census`: turn tau, widths lx x lz,
n = lx + lz) it computes the signed product p with the in-epoch `SignedProduct` shell, forms q = ctrl AND p on the
controlled Steps 1 and 5 (the n site Ands the board already charges), and replaces the leaf's n rotations by additions
into the shared phase-gradient register (`cma_leaf.CmaProductLeaf`):

    K = round_half_up(frac(tau) 2^(W+G)) mod 2^(W+G),   NAF(K) = sum_j d_j 2^j,
    row (j, d), j - G < W:  cat[max(j - G, 0) .. W) += d floor(p 2^(j-G)),
    Ands per row max(L - 2, 0), L = W - max(j - G, 0);  T = 4 sum Ands.

Error, in units of 2^-W turn, per leaf: 2^(n-2-G) + nu_lo, nu_lo = the rows with j < G (ForShor
`Framework/CmaBound.lean`, `Shor.cma_error_le`). The step's bound is 2 PI_UP sum_occurrences units 2^-W, every occurrence
counted, no cancellation credit, and must not exceed the step's declared `max_error` (its TOTAL over every call).

THE CHOICE OF (W, G)
-----------------------------------------------------------------------------------------------------
The lexicographic minimum of (sum Ands, W, G) over W in [32, 64], G in [n_max - 12, n_max] subject to the bound. A
minimum on the grid's edge is refused by name ("grid edge; reported, not priced"): the grid never silently truncates.

THE CENSUS PATCH, per catalysed step
-----------------------------------------------------------------------------------------------------
    TBase     += sum_leaves (T(SignedProduct, compute + uncompute) - T(board leaf product)) + 4 sum Ands
    rotations -= sum_leaves n
The board leaf's product T is `cost_conventions.split(ProductPhaseLeaf)`'s; on Steps 1 and 5 the controlled leaf's
extra n Ands are kept (they are q), which is checked against `CProductPhaseLeaf`. No T is typed in.

QUBITS
-----------------------------------------------------------------------------------------------------
The step's phase on the engine's live-qubit timeline gains the CMA leaf's full transient above its operands,
n + max(2 lz + 1, q + W - 2) (q = n when controlled): the product p, then the larger of the shell's Ands and carries and
q plus one full-width row's W - 2 carries. `qft_overlay.site_excess` charges whatever the new maximum exceeds the frozen
peak extra by.

FAIL CLOSED. A step this module cannot price is refused by name, never priced at the default.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import re

import numpy as np

from . import engine, leaf_census
from .phase_rounds import (_columns, _columns_exact, _grid_counts, _reduced, _round_floors,  # noqa: F401
                           merkle_levels, merkle_path, merkle_root, rounds_worker as _rounds_worker)
from .qft_overlay import QftOverlayRefused

RULE_PHASE = "phase-step-cma-v1"
STEPS = leaf_census.STEPS
BACKENDS = ("ross_selinger", "catalytic")
CONTROLLED = {"step1": True, "step2": False, "step4": False, "step5": True}
#: Each step's index among `policy_peak.modmul_phase_peaks`' eight sequential phases.
STEP_PHASE = {"step1": 0, "step2": 3, "step4": 6, "step5": 7}
W_RANGE = (32, 64)
G_SPAN = 12
PI_UP = Fraction("3.14159265358979323846264338328")
MAX_ERROR_RE = re.compile(r"([0-9]+)e-([0-9]+)")
ERROR_RULE = "2 PI_UP sum over every leaf occurrence of (2^(n-2-G) + nu_lo) 2^-W <= the step's max_error"
CHOICE_RULE = ("the lexicographic minimum of (sum Ands, W, G) over W in [32, 64], G in [n_max - 12, n_max] within the "
               "allowance; a minimum on the grid's edge is refused")
PATCH_RULE = ("TBase += leaves (T(SignedProduct) - T(board leaf product)) + 4 sum Ands; rotations -= n per leaf; the "
              "controlled steps' site Ands are kept as q = ctrl AND p")
QUBIT_RULE = "the step's phase gains n + max(2 lz + 1, q + W - 2), q = n when controlled"
CENSUS_RULE = ("leaves indexed canonically: sub-products in order, then the mixed-radix number of one coefficient per "
               "level, top level most significant; leaf weight = mult * product of its coefficients; tau = frac(scale * "
               "weight), scale = N / 2^width for Steps 2 and 4 and r_e / N for round e of Steps 1 and 5 (step1 r_e = "
               "(a^(2^e) - 1) mod N, step5 r_e = (1 - a^(-2^e)) mod N); Z = floor(tau 2^turnBits)")
MERKLE_RULE = ("a call's root: leaf j is sha256(0x00 || '{j}:{Z in lowercase hex}'), a node is sha256(0x01 || left || right), "
               "a level's last node without a sibling is carried up; constantsSha256 = sha256 of the lines '{call}:{root}\\n'")
SAMPLE_RULE = ("calls e_i = int(sha256('{constantsSha256}:{i}'), 16) mod calls for i = 0, 1, ..., the first 8 distinct; in "
               "each, leaves int(sha256('{constantsSha256}:{e}:{t}'), 16) mod leaves for t = 0, 1, ..., the first 4 distinct; "
               "for Steps 2 and 4, leaves int(sha256('{root}:{t}'), 16) mod leaves, the first 32 distinct")


class PhaseOverlayRefused(QftOverlayRefused):
    """A catalytic phase-product step this overlay will not price. It is reported, never priced at the default."""


def _refuse(message):
    raise PhaseOverlayRefused(message)


def _require(condition, message):
    if not condition:
        _refuse(message)


def rule_fingerprint():
    """This rule's identity: these bytes, the enumeration's, the CMA leaf's and the leaf census's (which covers the pinned instance)."""
    h = sha256(Path(__file__).read_bytes())
    for name in ("phase_rounds.py", "cma_leaf.py"):
        h.update(f"\0{name}\0".encode())
        h.update((Path(__file__).parent / name).read_bytes())
    h.update(b"\0leaf_census\0")
    h.update(leaf_census.rule_fingerprint().encode())
    return h.hexdigest()


# ----------------------------------------------------------------------------- the declaration


def is_catalytic_step(value):
    """True when a step's value asks for the catalytic backend (its other fields are `parse_phase`'s to check)."""
    return hasattr(value, "keys") and hasattr(value, "get") and value.get("backend") == "catalytic"


def allowance_of(step, value):
    """`<units>e-<scale>` as an exact Fraction in (0, 1), or refuse naming the step and the value."""
    _require(isinstance(value, str) and MAX_ERROR_RE.fullmatch(value),
             f"phase-product step {step!r}: max_error {value!r} is not the compiled form '<units>e-<scale>' (two "
             f"non-negative decimal integers, e.g. '1e-3'); it is not priced by guesswork")
    units, scale = MAX_ERROR_RE.fullmatch(value).groups()
    allowance = Fraction(int(units), 10 ** int(scale))
    _require(0 < allowance < 1,
             f"phase-product step {step!r}: max_error {value!r} is {float(allowance)!r}, which is not an error "
             f"allowance in (0, 1)")
    return allowance


def parse_phase(design):
    """`{step: (max_error, allowance)}` for the catalytic steps a flat design mapping names, in step order.

    A step key must carry exactly `{"backend": "catalytic", "max_error": "<units>e-<scale>"}`; anything else is refused
    by name (the default route is the step's absence)."""
    if design is None:
        return {}
    out = {}
    for step in STEPS:
        if step not in design:
            continue
        value = design[step]
        _require(is_catalytic_step(value),
                 f"phase-product step {step!r}: {value!r} is not a catalytic step; only "
                 f"{{'backend': 'catalytic', 'max_error': ...}} is priced, and a step at the default route is omitted")
        extra = sorted(set(value) - {"backend", "max_error"})
        _require(not extra, f"phase-product step {step!r}: unexpected keys {extra} in {dict(value)!r}")
        _require("max_error" in value,
                 f"phase-product step {step!r}: backend 'catalytic' needs a 'max_error'; without one there is no "
                 f"allowance to choose the gradient width against, and the step is refused")
        out[step] = (value["max_error"], allowance_of(step, value["max_error"]))
    return out


# ----------------------------------------------------------------------------- the grid enumeration


def default_grid(n_max):
    return [(W, G) for W in range(W_RANGE[0], W_RANGE[1] + 1) for G in range(max(n_max - G_SPAN, 0), n_max + 1)]


def _floors(leaves, f_top):
    """Z = floor(frac(tau) 2^f_top) per leaf."""
    out = []
    for x in leaves:
        t = Fraction(x.tau) % 1
        out.append((t.numerator << f_top) // t.denominator)
    return out


def _rounding_units(n_mult, G):
    """sum over leaf occurrences of 2^(n-2-G), each leaf with its own n."""
    return sum((m * Fraction(2) ** (n - 2 - G) for n, m in n_mult.items()), Fraction(0))


def _grid_totals(cols, n_mult, grid):
    """`{(W, G): (sum Ands, nu_lo, units)}` from the digit columns; n_mult = Counter[n] of leaf occurrences."""
    return {(W, G): (a, nu, _rounding_units(n_mult, G) + nu)
            for (W, G), (a, nu) in zip(grid, _grid_counts(cols, grid))}


# ----------------------------------------------------------------------------- the per-round steps


#: How many calls of a per-round step a reader re-derives in full, and how many leaves it opens in each; how many leaves
#: of a step with one call shape it opens.
SAMPLE_CALLS = 8
OPENINGS_PER_CALL = 4
SHARED_OPENINGS = 32


def _draw(seed, n, k):
    """The first min(k, n) distinct values of int(sha256("{seed}:{t}"), 16) mod n, t = 0, 1, ..."""
    out, t = [], 0
    while len(out) < min(k, n):
        v = int(sha256(f"{seed}:{t}".encode()).hexdigest(), 16) % n
        if v not in out:
            out.append(v)
        t += 1
    return out


def sample_calls(digest, calls, k=SAMPLE_CALLS):
    """The calls a reader re-derives, drawn from the step's own `constantsSha256` (so the producer cannot pick them
    without changing the constants it has already committed to), in draw order."""
    out, i = [], 0
    while len(out) < min(k, calls):
        e = int(sha256(f"{digest}:{i}".encode()).hexdigest(), 16) % calls
        if e not in out:
            out.append(e)
        i += 1
    return out


def sample_leaves(digest, call, leaves, k=OPENINGS_PER_CALL):
    return _draw(f"{digest}:{call}", leaves, k)


def workers():
    """Worker processes for the per-round enumeration: `FORSHOR_PHASE_WORKERS`, else min(4, cpu count)."""
    import os

    env = os.environ.get("FORSHOR_PHASE_WORKERS")
    return max(1, int(env)) if env else max(1, min(4, os.cpu_count() or 1))


def _run_workers(shares):
    """Each share (a list of `rounds_worker` jobs) in its own `python -m export_v2.phase_rounds` process, in parallel."""
    import concurrent.futures as cf
    import os
    import pickle
    import subprocess
    import sys

    evaluation = str(Path(__file__).resolve().parents[1])
    env = {**os.environ, "PYTHONPATH": os.pathsep.join([evaluation, os.environ.get("PYTHONPATH", "")]).rstrip(os.pathsep)}

    def run(share):
        done = subprocess.run([sys.executable, "-B", "-m", "export_v2.phase_rounds"], input=pickle.dumps(share),
                              capture_output=True, env=env, cwd=evaluation)
        _require(done.returncode == 0, f"a phase-product enumeration worker failed (exit {done.returncode}): "
                                       f"{done.stderr.decode(errors='replace')[-400:]}")
        return pickle.loads(done.stdout)

    with cf.ThreadPoolExecutor(max_workers=len(shares)) as pool:
        return list(pool.map(run, shares))


def enumerate_rounds(items, rs, N, grid, n_workers=None):
    """Every round's grid counts and turn-word digest, `[([(sum Ands, nu_lo) per grid point], sha256) per round]`, over
    `n_workers` processes. The turn word Z = floor(frac(tau) 2^f_top), f_top = max F + 1, fixes K at every F."""
    n = workers() if n_workers is None else n_workers
    f_top = max(W + G for W, G in grid) + 1
    fs = sorted({W + G for W, G in grid})
    reduced, ms = _reduced(items, N), [m for *_, m in items]
    if n <= 1 or len(rs) <= 1:
        return _rounds_worker((reduced, ms, list(rs), N, f_top, fs, grid))
    size = -(-len(rs) // n)
    shares = [[(reduced, ms, list(rs[i:i + size]), N, f_top, fs, grid)] for i in range(0, len(rs), size)]
    return [c for share in _run_workers(shares) for job in share for c in job]


def constants_digest(round_digests):
    """sha256 over the lines "{call}:{that call's Merkle root}\\n"."""
    return sha256("".join(f"{e}:{h}\n" for e, h in enumerate(round_digests)).encode()).hexdigest()


def _sum_totals(acc, add, times=1):
    for key, (a, nu, u) in add.items():
        a0, nu0, u0 = acc.get(key, (0, 0, Fraction(0)))
        acc[key] = (a0 + times * a, nu0 + times * nu, u0 + times * u)
    return acc


def _choose(step, totals, allowance, max_error, grid, need=_require):
    best = None
    for (W, G), (ands, nu, units) in totals.items():
        bound = 2 * PI_UP * units / (1 << W)
        if bound <= allowance and (best is None or (ands, W, G) < best[0]):
            best = ((ands, W, G), nu, units, bound)
    need(best is not None,
         f"phase-product step {step!r}: no gradient width W in [{grid[0][0]}, {grid[-1][0]}] and guard G fits its "
         f"max_error {max_error!r}; the allowance is too small and the step is refused, not priced")
    (ands, W, G), nu, units, bound = best
    ws, gs = [w for w, _ in grid], [g for _, g in grid]
    need(W not in (min(ws), max(ws)) and G not in (min(gs), max(gs)),
         f"phase-product step {step!r}: the cheapest (W, G) = ({W}, {G}) within max_error {max_error!r} lies on the "
         f"edge of the grid W in [{min(ws)}, {max(ws)}], G in [{min(gs)}, {max(gs)}] (grid edge; reported, not "
         f"priced)")
    return {"W": W, "G": G, "ands": ands, "nuLo": nu, "units": units, "bound": bound}


# ----------------------------------------------------------------------------- the costs of the two leaves


def _leaf_costs(lx, lz, controlled, need):
    """(T of the SignedProduct shell, compute + uncompute; T of the board leaf's product arithmetic), from `split`."""
    fa = engine.load().fullalg
    from l2q_full.catalysis.leaf import SignedProduct
    from l2q_full.bloqs.policy_phase_product import CProductPhaseLeaf
    cc = fa.cc
    shell = int(cc.split(SignedProduct(lx, lz)).base) + int(cc.split(SignedProduct(lx, lz, uncompute=True)).base)
    board = cc.split(cc.ProductPhaseLeaf(lx, lz))
    need(int(board.rot) == lx + lz,
         f"the board leaf {lx} x {lz} has {board.rot} rotations, not one per product bit ({lx + lz})")
    if controlled:
        cboard = cc.split(CProductPhaseLeaf(lx, lz))
        need(int(cboard.base) == int(board.base) + 4 * (lx + lz) and int(cboard.rot) == lx + lz,
             f"the controlled board leaf {lx} x {lz} is not the plain one plus its {lx + lz} site Ands, so they cannot "
             f"be kept as q = ctrl AND p")
    return shell, int(board.base)


def _leaf_qubits_expr():
    """The CMA leaf's live qubits above its operands (and control), symbolic in the leaf's widths and the register width:

        lx + lz + Max(2 lz + 1, q + W - 2),   q = lx + lz on the controlled Steps 1 and 5, else 0.

    The product p holds lx + lz throughout. `SignedProduct` runs its lx rows one at a time, each holding its lz And
    targets, one sign-extension qubit and the lz carries of `Add(QUInt(lz + 1))`, and frees them: 2 lz + 1. Then q = ctrl
    AND p is formed (lx + lz targets), and the rows run one at a time on slices of L <= W wires, holding L - 2 carries
    (the slice's top wire is the gradient's |->), which a full-width row attains. Checked against an allocation walk of
    `cma_leaf.CmaProductLeaf` from 2 x 3 to 106 x 106 (`pytests/test_cma_leaf_qubits.py`)."""
    import sympy as sp

    lx, lz, W, q = sp.symbols("lx lz W q", integer=True, nonnegative=True)
    return (lx, lz, W, q), lx + lz + sp.Max(2 * lz + 1, q + W - 2)


LEAF_QUBITS_SYMBOLS, LEAF_QUBITS = _leaf_qubits_expr()


def leaf_qubits(lx, lz, W, controlled):
    """`LEAF_QUBITS` at one leaf shape and register width."""
    sx, sz, sw, sq = LEAF_QUBITS_SYMBOLS
    return int(LEAF_QUBITS.subs({sx: lx, sz: lz, sw: W, sq: (lx + lz) if controlled else 0}))


# ----------------------------------------------------------------------------- the plan


def _check_engine(coherent, need):
    fa = engine.load().fullalg
    need(fa.HEADLINE.leaf == "product",
         f"a catalytic phase-product step replaces the board's product leaf; the engine's leaf is "
         f"{fa.HEADLINE.leaf!r}, so the step is reported as unpriced")


def step_grid(c):
    """The spec grid of a step's census: W in [32, 64], G in [n_max - 12, n_max], n_max its widest leaf product."""
    return default_grid(max(x["lx"] + x["lz"] for x in c.fact))


def census_items(fact):
    """The canonical leaves of a factored census as enumeration items (num, den, lx, lz, 1), in index order."""
    return [(w.numerator, w.denominator, lx, lz, 1) for w, lx, lz in leaf_census.leaf_weights(fact)]


def census_json(c, inst):
    """The factored census as the panel publishes it (every number exact)."""
    return {"instance": {"N": str(inst.N), "a": str(inst.a)},
            "scale": None if c.scale is None else str(c.scale), "leaves": c.leaves_per_call,
            "subs": [{"mult": str(x["mult"]), "lx": x["lx"], "lz": x["lz"],
                      "levels": [[str(v) for v in lv] for lv in x["levels"]]} for x in c.fact]}


def enumerate_step(policy, c, step, grid, n_workers=None, rounds=None):
    """The per-round grid counts and Merkle roots of a per-round step, from the cache when present. `rounds` restricts
    the enumeration to an index range (a shard, `phase_shard`) and bypasses the cache."""
    from . import phase_cache
    from .canon import policy_digest

    items = census_items(c.fact)
    _merged, rs, N = c.per_call.terms()
    if rounds is not None:
        lo, hi = rounds
        got = enumerate_rounds(items, rs[lo:hi], N, grid, n_workers)
        return [r[0] for r in got], [r[1] for r in got]
    k = phase_cache.key(policy_digest(policy.to_json()), step, grid, c.calls, c.leaves_per_call)
    hit = phase_cache.load(k, c.calls, len(grid))
    if hit is not None:
        return hit
    got = enumerate_rounds(items, rs, N, grid, n_workers)
    counts, roots = [r[0] for r in got], [r[1] for r in got]
    phase_cache.store(k, counts, roots)
    return counts, roots


def step_census(policy, coherent, step, *, grid=None, refuse=_refuse, census=None, n_workers=None):
    """Everything about one step that does not depend on its allowance: its factored census, the totals at every grid
    point, the leaf costs, and the Merkle roots and openings its reader checks. `grid` overrides the spec grid (tests
    only); `n_workers` the per-round enumeration's processes (`workers()` by default)."""
    def need(condition, message):
        if not condition:
            refuse(message)

    _check_engine(coherent, need)
    c = census if census is not None else leaf_census.leaf_census(policy, coherent, step)
    row = leaf_census.part_of(coherent, step)
    need(int(row["rotations"]) == c.sites,
         f"phase-product step {step!r}: its leaves hold {c.sites} rotation sites, but the coherent part has "
         f"{row['rotations']}; the step is reported as unpriced")
    need(c.fact is not None and sum(x["leaves"] for x in c.fact) == c.leaves_per_call,
         f"phase-product step {step!r}: its factored census does not hold its {c.leaves_per_call} leaves")
    inst = leaf_census.board_instance()
    per_call = c.per_call is not None
    shapes, n_mult = Counter(), Counter()
    for x in c.fact:
        shapes[(x["lx"], x["lz"])] += x["leaves"]
    for (lx, lz), m in shapes.items():
        n_mult[lx + lz] += m
    grid = list(grid) if grid is not None else step_grid(c)
    f_top = max(W + G for W, G in grid) + 1
    fs = sorted({W + G for W, G in grid})
    L = c.leaves_per_call
    sc = {"step": step, "calls": c.calls, "leaves": L * c.calls, "sites": c.sites, "grid": grid, "fTop": f_top,
          "shapes": shapes, "nMult": n_mult, "perRound": per_call, "census": census_json(c, inst)}
    items = census_items(c.fact)
    if per_call:
        _merged, rs, N = c.per_call.terms()
        need(len(rs) == c.calls, f"phase-product step {step!r}: {len(rs)} rounds for {c.calls} calls")
        counts, roots = enumerate_step(policy, c, step, grid, n_workers)
        totals = {}
        for i, (W, G) in enumerate(grid):
            a = sum(r[i][0] for r in counts)
            nu = sum(r[i][1] for r in counts)
            totals[(W, G)] = (a, nu, c.calls * _rounding_units(n_mult, G) + nu)
        digest = constants_digest(roots)
        reduced = _reduced(items, N)
        openings = []
        for e in sample_calls(digest, c.calls):
            zs = _round_floors(reduced, rs[e], N, f_top)
            lv = merkle_levels(zs)
            for j in sample_leaves(digest, e, L):
                openings.append({"call": e, "leaf": j, "z": f"{zs[j]:x}", "path": merkle_path(lv, j)})
        sc.update(rounds=counts, roots=roots, constantsSha256=digest, openings=openings)
    else:
        zs = [((c.scale * Fraction(num, den)) % 1 * (1 << f_top)).__floor__() for num, den, *_ in items]
        cols = _columns(zs, [1] * len(zs), f_top, fs)
        totals = _sum_totals({}, _grid_totals(cols, n_mult, grid), c.calls)
        lv = merkle_levels(zs)
        root = lv[-1][0].hex()
        sc.update(root=root, openings=[{"leaf": j, "z": f"{zs[j]:x}", "path": merkle_path(lv, j)}
                                       for j in _draw(root, L, SHARED_OPENINGS)])
    sc["totals"] = totals
    shell_delta, costed = 0, []
    for (lx, lz), m in sorted(shapes.items()):
        shell, board = _leaf_costs(lx, lz, CONTROLLED[step], need)
        shell_delta += (shell - board) * m * c.calls
        costed.append([lx, lz, m, shell, board])
    sc.update(shellDeltaT=shell_delta, leafShapes=costed)
    return sc


def plan_of(sc, max_error, allowance, *, refuse=_refuse):
    """One step's choice of (W, G) within `allowance` and its census patch, from its `step_census`."""
    def need(condition, message):
        if not condition:
            refuse(message)

    step, grid = sc["step"], sc["grid"]
    choice = _choose(step, sc["totals"], allowance, max_error, grid, need)
    W, G = choice["W"], choice["G"]
    out = {"step": step, "backend": "catalytic", "maxError": max_error, "allowance": allowance,
           "controlled": CONTROLLED[step], "calls": sc["calls"], "leaves": sc["leaves"], "sitesRemoved": sc["sites"],
           "shellDeltaT": sc["shellDeltaT"], "rowsT": 4 * choice["ands"], **choice,
           "leafQubits": max(leaf_qubits(lx, lz, W, CONTROLLED[step]) for lx, lz in sc["shapes"]),
           "leafShapes": sc["leafShapes"], "turnBits": sc["fTop"], "census": sc["census"], "openings": sc["openings"],
           "grid": {"W": [min(w for w, _ in grid), max(w for w, _ in grid)],
                    "G": [min(g for _, g in grid), max(g for _, g in grid)]}}
    if sc["perRound"]:
        i = grid.index((W, G))
        per_unit = _rounding_units(sc["nMult"], G)
        out["perCall"] = [(r[i][0], per_unit + r[i][1]) for r in sc["rounds"]]
        out["perCallNu"] = [r[i][1] for r in sc["rounds"]]
        out.update(roots=sc["roots"], constantsSha256=sc["constantsSha256"])
    else:
        out["root"] = sc["root"]
    return out


def step_plan(policy, coherent, step, max_error, allowance, *, grid=None, refuse=_refuse, census=None,
              n_workers=None):
    """One step's choice and census patch: `plan_of(step_census(...))`."""
    return plan_of(step_census(policy, coherent, step, grid=grid, refuse=refuse, census=census, n_workers=n_workers),
                   max_error, allowance, refuse=refuse)


def phase_plan(policy, coherent, allowances, *, refuse=_refuse, grid=None):
    """`{step: step_plan}` for the declared steps (`parse_phase`'s output), in step order."""
    return {step: step_plan(policy, coherent, step, max_error, allowance, refuse=refuse, grid=grid)
            for step, (max_error, allowance) in allowances.items()}


def block_of(plans, upper_float):
    """The panel's `phaseSteps` block: every number a reader needs to re-derive the step's price."""
    steps = {}
    for step, p in plans.items():
        entry = {k: p[k] for k in ("backend", "maxError", "controlled", "calls", "leaves", "sitesRemoved", "shellDeltaT",
                                   "rowsT", "W", "G", "ands", "nuLo", "leafQubits", "leafShapes", "turnBits", "grid")}
        entry.update(allowance=str(p["allowance"]), units=str(p["units"]), bound=str(p["bound"]),
                     errorBound=upper_float(p["bound"]))
        entry.update(census=p["census"], censusRule=CENSUS_RULE, merkleRule=MERKLE_RULE, sampleRule=SAMPLE_RULE,
                     openings=p["openings"])
        if "perCall" in p:
            entry.update(perCall=[[a, nu, h] for (a, _u), nu, h in zip(p["perCall"], p["perCallNu"], p["roots"])],
                         constantsSha256=p["constantsSha256"])
        else:
            entry["root"] = p["root"]
        if "phaseExtra" in p:
            entry.update(phase=p["phase"], phaseExtra=p["phaseExtra"])
        steps[step] = entry
    return {"rule": RULE_PHASE, "ruleSha256": rule_fingerprint(), "instanceSha256": leaf_census.instance_fingerprint(),
            "errorRule": ERROR_RULE, "choiceRule": CHOICE_RULE, "patchRule": PATCH_RULE, "qubitRule": QUBIT_RULE,
            "piUp": str(PI_UP), "steps": steps}
