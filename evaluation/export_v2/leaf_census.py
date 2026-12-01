"""The phase-product leaf census: every product leaf of the modular multiplier's Steps 1, 2, 4 and 5, with its exact
turn and its multiplicity, on one pinned board instance.

This module reads the frozen engine and prices nothing. It is not an epoch input: it lives outside
`evaluation/engine` (see `qft_overlay`'s header for why that matters), and it is not yet consumed by any overlay.

WHAT A LEAF IS
-----------------------------------------------------------------------------------------------------
The engine prices each phase-product step as a template call (`site_engine/fullalg.py` `_site_label`):

  step1  `cphase_product (data+1 x work+1)`, controlled by the round's exponent bit, one call per round;
  step2  `phase_product (work+1 x data+2)`;
  step4  `phase_product (work+1 x scratch+1)` inside cmpLtNW, twice per modular multiplication;
  step5  `cphase_product (data+2 x work+1)`, controlled, one call per round.

A `balanced_*` call is first split by its template's own IR body into plain square sub-products, each with an integer
multiplier of the call's angle phi (read here by instantiating the body at phi = 1 and phi = 2 and requiring
linearity). Each plain sub-product is the policy's Toom-Cook recursion (`l2q_full.policy.PhasePolicy.step`): at
(wx, wz) the chosen table T runs 2k - 1 children at width W', child l at angle phi * c_l(2^m), m = min(wx, wz) // k,
c_l = `T.coeff(l, m)` the table's exact Cramer coefficient. The recursion ends in product leaves
(`cost_conventions.ProductPhaseLeaf`): the (lx + lz)-bit two's-complement product p, one Z rotation per bit, bit l of
weight 2^l and the top bit -2^(lx + lz - 1).

So every leaf carries one exact turn

    tau = frac(phi * mult * pathWeight / 2)

(phi in units of pi; mult the sub-product's multiplier of phi; pathWeight the exact product of the Toom coefficients
from the root), and its bit l rotates by tau * w_l turns. A call's leaves are listed as `Leaf(tau, lx, lz, mult)`,
`mult` being how many leaves of that call share that exact turn and those widths.

THE ANGLES (ForShor `ModularExponentiation/Statement.lean`)
-----------------------------------------------------------------------------------------------------
  step2  phi = 2N / 2^(work + dataCarry), work = workW, dataCarry = yW + 1;
  step4  phi = 2N / 2^scratch, scratch = cmpLtNWWidth N dataCarry work = 2 + max(dataCarry + work,
         log2(N + 1) + 1 + work), which must equal the layout's scratchW;
  step1  phi_e = 2 r_e / N, r_e = (c_e - 1) mod N;
  step5  phi_e = 2 r_e / N, r_e = (1 - c_e^-1) mod N;

with c_e = a^(2^e) mod N for round (exponent bit) e = 0 .. xW - 1. Steps 2 and 4 have one phi for every call, so
their leaves are `Census.shared`; Steps 1 and 5 have one phi per round, so `Census.per_call[e]` lists round e's
leaves (computed on access; the phi-independent walk is shared by every round).

The turns depend on N and a, so they are taken on ONE pinned instance, `data/board_instance.json` (an odd 2048-bit
semiprime with certified prime factors and a unit base), whose sha256 enters `rule_fingerprint()`.
"""
from __future__ import annotations

from collections import Counter
from collections.abc import Sequence
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import gcd
import json
from pathlib import Path
from typing import Optional

from . import engine

BOARD_INSTANCE = Path(__file__).resolve().parent / "data" / "board_instance.json"
STEPS = ("step1", "step2", "step4", "step5")
#: The steps whose phi changes every round (one call per exponent bit).
PER_ROUND = ("step1", "step5")
#: Each step's template call, by its operand widths in the run's layout (`fullalg._site_label`).
_CALL = {"step1": ("cphase_product", lambda w: (w["yW"] + 1, w["workW"] + 1)),
         "step2": ("phase_product", lambda w: (w["workW"] + 1, w["yW"] + 2)),
         "step4": ("phase_product", lambda w: (w["workW"] + 1, w["scratchW"] + 1)),
         "step5": ("cphase_product", lambda w: (w["yW"] + 2, w["workW"] + 1))}


class LeafCensusError(ValueError):
    """The census cannot be taken as asked; it is reported, never approximated."""


def _need(condition, message):
    if not condition:
        raise LeafCensusError(message)


@dataclass(frozen=True, order=True)
class Leaf:
    """`mult` product leaves of one call, each lx x lz with exact turn `tau` in [0, 1)."""
    tau: Fraction
    lx: int
    lz: int
    mult: int


@dataclass(frozen=True)
class Census:
    """One step's leaves. `shared` (Steps 2 and 4) holds the leaves every call makes; `per_call` (Steps 1 and 5) is
    indexed by round and yields that round's leaves. `sites` = sum over calls and leaves of (lx + lz) * mult, the
    step's rotation sites in the whole run."""
    step: str
    calls: int
    sites: int
    leaves_per_call: int
    shared: Optional[tuple] = None
    per_call: Optional[Sequence] = None
    #: The factored census (`factored`) and, for Steps 2 and 4, the exact scale of every call's turns, frac(scale * w).
    fact: Optional[tuple] = None
    scale: Optional[Fraction] = None


@dataclass(frozen=True)
class Instance:
    label: str
    N: int
    a: int
    p: int
    q: int


# ----------------------------------------------------------------------------- the pinned instance


def instance_fingerprint() -> str:
    """sha256 of `data/board_instance.json`, the bytes the turns are taken on."""
    return sha256(BOARD_INSTANCE.read_bytes()).hexdigest()


def rule_fingerprint() -> str:
    """This census's identity: the bytes of this module and of the pinned instance."""
    h = sha256(Path(__file__).read_bytes())
    h.update(b"\0board_instance.json\0")
    h.update(BOARD_INSTANCE.read_bytes())
    return h.hexdigest()


def board_instance() -> Instance:
    """The pinned instance, checked: N odd, 2048 bits, N = p q with p != q, 1 < a < N and gcd(a, N) = 1. (The primes'
    certificates are carried in the file; their verification is the source repository's.)"""
    d = json.loads(BOARD_INSTANCE.read_text())["instance"]
    inst = Instance(str(d["label"]), int(d["N"]), int(d["a"]), int(d["p"]), int(d["q"]))
    _need(inst.N.bit_length() == int(d["n"]) == 2048 and inst.N % 2 == 1,
          f"board instance {inst.label}: N is not an odd 2048-bit modulus")
    _need(inst.p * inst.q == inst.N and inst.p != inst.q, f"board instance {inst.label}: N != p q")
    _need(1 < inst.a < inst.N and gcd(inst.a, inst.N) == 1, f"board instance {inst.label}: a is not a unit mod N")
    return inst


# ----------------------------------------------------------------------------- the recursion


def l2q_policy(policy):
    """The policy as the engine prices it at exact widths (`fullalg.to_l2q_full(policy, "exact")`), hashable."""
    eng = engine.load()
    from l2q_full.bloqs import policy_phase_product as ppp
    return ppp._norm_policy(eng.fullalg.to_l2q_full(policy, "exact"))


def _plain(x):
    return x.numerator if isinstance(x, Fraction) and x.denominator == 1 else x


@lru_cache(maxsize=None)
def tree(lp, wx: int, wz: int):
    """(leaf lx, leaf lz, ((path weight, multiplicity), ...)) of the policy's recursion at (wx, wz). The path weight is
    the exact product of the Toom coefficients from the root (an int, or a Fraction when a coefficient is one)."""
    s = lp.step(wx, wz)
    if s is None:
        return wx, wz, ((1, 1),)
    T, w2 = s
    limb = min(wx // T.k, wz // T.k)
    coeffs = []
    for l in range(T.census()["phaseProduct"]):
        c = T.coeff(l, limb)
        _need(isinstance(c, Fraction), f"table {T.name}: coefficient {l} is not an exact Fraction")
        coeffs.append(_plain(c))
    lx, lz, sub = tree(lp, w2, w2)
    acc: Counter = Counter()
    for c in coeffs:
        for p, m in sub:
            acc[_plain(Fraction(c) * p)] += m
    return lx, lz, tuple(sorted(acc.items()))


@lru_cache(maxsize=None)
def levels(lp, wx: int, wz: int):
    """(leaf lx, leaf lz, (level 0 coefficients, level 1 coefficients, ...)) of the recursion at (wx, wz), top level
    first: the factored form of `tree`, whose path weights are the products of one coefficient per level."""
    s = lp.step(wx, wz)
    if s is None:
        return wx, wz, ()
    T, w2 = s
    limb = min(wx // T.k, wz // T.k)
    coeffs = []
    for l in range(T.census()["phaseProduct"]):
        c = T.coeff(l, limb)
        _need(isinstance(c, Fraction), f"table {T.name}: coefficient {l} is not an exact Fraction")
        coeffs.append(Fraction(c))
    lx, lz, below = levels(lp, w2, w2)
    return lx, lz, (tuple(coeffs), *below)


def factored(lp, subs):
    """The factored census of one call made of plain sub-products `subs` = ((a, b, mult), ...): per sub-product its
    angle multiplier, its leaves' widths and its levels' coefficients. Its leaves are indexed canonically: sub-products in
    order, then within one the mixed-radix number of its level choices, top level most significant (`leaf_weight`)."""
    out = []
    for a, b, mult in subs:
        lx, lz, lv = levels(lp, a, b)
        size = 1
        for c in lv:
            size *= len(c)
        out.append({"a": a, "b": b, "mult": mult, "lx": lx, "lz": lz, "levels": lv, "leaves": size})
    return tuple(out)


def leaf_weight(fact, j: int):
    """(phi-free weight = mult * product of one coefficient per level, lx, lz) of leaf `j` of a factored census."""
    for sub in fact:
        if j < sub["leaves"]:
            w = Fraction(sub["mult"])
            for c in reversed(sub["levels"]):
                j, d = divmod(j, len(c))
                w *= c[d]
            return w, sub["lx"], sub["lz"]
        j -= sub["leaves"]
    raise LeafCensusError("leaf index beyond the factored census")


def leaf_weights(fact):
    """Every leaf's (weight, lx, lz), in canonical index order."""
    import itertools

    out = []
    for sub in fact:
        for choice in itertools.product(*sub["levels"]):
            w = Fraction(sub["mult"])
            for c in choice:
                w *= c
            out.append((w, sub["lx"], sub["lz"]))
    return out


def _weights(lp, subs):
    """Counter[(phi-free weight = mult * path weight, lx, lz)] over plain sub-products `subs` = ((a, b, mult), ...)."""
    acc: Counter = Counter()
    for a, b, mult in subs:
        lx, lz, paths = tree(lp, a, b)
        for p, m in paths:
            acc[(_plain(Fraction(p) * mult), lx, lz)] += m
    return acc


def _leaves(weights: Counter, scale: Fraction):
    """The call's leaves at turn = frac(scale * weight), merged by (tau, lx, lz), sorted."""
    acc: Counter = Counter()
    for (w, lx, lz), m in weights.items():
        acc[((scale * w) % 1, lx, lz)] += m
    return tuple(Leaf(t, lx, lz, m) for (t, lx, lz), m in sorted(acc.items()))


def leaves_of_subs(lp, subs, phi) -> tuple:
    """The leaves of one call made of plain sub-products `subs` = ((a, b, mult), ...) at angle `phi` (units of pi)."""
    return _leaves(_weights(lp, subs), Fraction(phi) / 2)


def sites_of(leaves) -> int:
    """Rotation sites of a leaf list: (lx + lz) per leaf."""
    return sum((x.lx + x.lz) * x.mult for x in leaves)


# ----------------------------------------------------------------------------- the step's call and its sub-products


def part_of(coherent, step):
    """The coherent result's part row for `step`'s template call (one row, matched by site and widths)."""
    _need(step in STEPS, f"unknown phase-product step {step!r}; expected one of {STEPS}")
    _need(coherent.get("parts"), "the leaf census needs the coherent result's per-part census (detail=True)")
    kind, shape = _CALL[step]
    xw, zw = shape(coherent["widths"])
    rows = [p for p in coherent["parts"]
            if p["site"] in (kind, "balanced_" + kind) and (p["xw"], p["zw"]) == (xw, zw)]
    _need(len(rows) == 1, f"{step}: the coherent result holds {len(rows)} {kind} parts at {xw} x {zw}, expected one")
    return rows[0]


def _core(lp, coherent):
    import attrs
    fa = engine.load().fullalg
    return attrs.evolve(fa.core(fa.HERO_N), policy=lp, convention=fa.HEADLINE.with_(negate=coherent["negate"]))


def _balanced_site(lp, core, name, xw, zw):
    """The concrete balanced call (name, xw, zw, xCap, zCap) in the run, its reserve capacities resolved from the
    layout the policy gets (`policy_shor_price._caps`), as `expand_sites` resolves them."""
    import sympy as sp
    from l2q_full import policy_shor_price as pr
    caps = pr._caps(lp, dict(core.widths))
    found = set()
    for s, _ in core.raw_sites:
        if s[0] == name and (int(s[1]), int(s[2])) == (xw, zw):
            conc = []
            for x in s[1:]:
                if isinstance(x, int):
                    conc.append(x)
                else:
                    e = sp.sympify(x)
                    conc.append(int(e.subs({y: caps[y.name] for y in e.free_symbols})))
            found.add((name, *conc))
    _need(len(found) == 1, f"no unique balanced call {name}({xw}, {zw}) in the run: {sorted(found)}")
    return found.pop()


def balanced_split(lp, coherent, xw, zw, controlled):
    """((a, b, mult), ...): the plain sub-products one balanced call makes, read from the `balanced_*` template's own
    IR body (the board's document) at the run's reserve capacities; each sub-call's angle is evaluated at phi = 1 and
    phi = 2 and must be linear with a non-zero integer multiplier."""
    fa = engine.load().fullalg
    from l2q_full import ir_v1, policy_shor_price as pr, policy_shor_sym as sy
    from l2q_full.policy_ir import NativeOracle
    name = "balanced_cphase_product" if controlled else "balanced_phase_product"
    core = _core(lp, coherent)
    _, xw_, zw_, xcap, zcap = _balanced_site(lp, core, name, xw, zw)
    doc = fa.native().doc
    t = doc.template(name)

    class _AngleCollector(pr._SiteCollector):
        def node(self, env, nd, fuel):
            if nd[0] == "call" and nd[1] in sy.SITE_TEMPLATES:
                wv = [self.w(env, x) for x in nd[2]]
                av = tuple(self.a(env, x) for x in nd[3])
                self.found[(nd[1], wv[0], wv[1], av)] += 1
                return []
            return super().node(env, nd, fuel)

    def run(phi):
        regs, q = {}, 0
        for rn in t.rParams:
            size, cap = {"ctrl": (1, 0), "x": (xw_, xcap), "z": (zw_, zcap)}[rn]
            regs[rn] = ir_v1.ExtReg(pr._Span(((q, q + size),)), pr._Span(((q + size, q + size + cap),)))
            q += size + cap
        env = ir_v1._Env(dict(zip(t.wParams, (xw_, zw_, xcap, zcap))), {p: phi for p in t.aParams}, regs, t.table)
        col = _AngleCollector(doc, NativeOracle(lp))
        col.node(env, t.body, 400)
        out = []
        for (sub, a, b, av), m in col.found.items():
            _need(len(av) == 1, f"{name}: sub-call {sub} has {len(av)} angle arguments")
            out.extend([(sub, a, b, av[0])] * m)
        return sorted(out, key=lambda r: (r[0], r[1], r[2], r[3]))

    one, two = run(Fraction(1)), run(Fraction(2))
    _need([(s, a, b, 2 * f) for s, a, b, f in one] == two,
          f"{name}({xw}, {zw}): sub-call angles are not linear in phi")
    plain = name.removeprefix("balanced_")
    out = []
    for s, a, b, f in one:
        _need(s == plain, f"{name}: sub-call {s} is not a {plain}")
        f = Fraction(f)
        _need(f.denominator == 1 and f != 0, f"{name}: sub-call multiplier {f} is not a non-zero integer")
        out.append((int(a), int(b), int(f)))
    return tuple(out)


def sub_products(lp, coherent, step):
    """((a, b, mult), ...) of one call of `step`: a plain call is itself (mult 1); a balanced call is split by its IR
    body, and the split must reproduce the coherent part's `balanced_into` widths and counts."""
    row = part_of(coherent, step)
    xw, zw = int(row["xw"]), int(row["zw"])
    if not row["site"].startswith("balanced_"):
        return ((xw, zw, 1),)
    subs = balanced_split(lp, coherent, xw, zw, row["site"] == "balanced_cphase_product")
    got = Counter((a, b) for a, b, _ in subs)
    want = Counter()
    for sub in row["balanced_into"] or ():
        want[(int(sub["xw"]), int(sub["zw"]))] += int(sub["count"])
    _need(got == want, f"{step}: the balanced split {sorted(got.items())} disagrees with the coherent part's "
                       f"balanced_into {sorted(want.items())}")
    return subs


# ----------------------------------------------------------------------------- the angles


def cmp_lt_nw_width(N, data_w, work_w):
    """Lean `cmpLtNWWidth N data work`; Nat.log2 (N + 1) = (N + 1).bit_length() - 1."""
    return 2 + max(data_w + work_w, (N + 1).bit_length() - 1 + 1 + work_w)


def step_phi(coherent, step, inst):
    """phi (units of pi) of Step 2 or Step 4 at instance `inst`, from the Lean register widths of the layout."""
    w = coherent["widths"]
    N = inst.N
    work, carry = int(w["workW"]), int(w["yW"]) + 1
    if step == "step2":
        return Fraction(2 * N, 2 ** (work + carry))
    if step == "step4":
        scratch = cmp_lt_nw_width(N, carry, work)
        _need(scratch == int(w["scratchW"]),
              f"step4: Lean's scratch width {scratch} at this N differs from the layout's scratchW {w['scratchW']}")
        return Fraction(2 * N, 2 ** scratch)
    raise LeafCensusError(f"{step} has one phi per round; see round_r")


def round_r(step, inst, rounds):
    """r_e for e = 0 .. rounds - 1 (phi_e = 2 r_e / N), by repeated squaring c_{e+1} = c_e^2 mod N, c_0 = a mod N."""
    N, c, out = inst.N, inst.a % inst.N, []
    for _ in range(rounds):
        if step == "step1":
            out.append((c + N - 1) % N)
        elif step == "step5":
            _need(gcd(c, N) == 1, "step5: c is not invertible mod N")
            out.append((1 + N - pow(c, -1, N)) % N)
        else:
            raise LeafCensusError(f"{step} has one phi for every call")
        c = c * c % N
    return out


class _Rounds(Sequence):
    """Round e's leaves, computed on access from the shared phi-free weights: tau = frac(r_e * weight / N)."""

    def __init__(self, weights, rs, N):
        self._weights, self._rs, self._N = weights, tuple(rs), N

    def __len__(self):
        return len(self._rs)

    def __getitem__(self, e):
        if isinstance(e, slice):
            return [self[i] for i in range(*e.indices(len(self)))]
        return list(_leaves(self._weights, Fraction(self._rs[e], self._N)))

    def terms(self):
        """(((num, den, lx, lz, mult), ...), (r_0, r_1, ...), N): the phi-free weights as exact num/den, sorted by
        (weight, lx, lz), and the rounds' r_e, so round e's turns are tau = (r_e num mod N den) / (N den) in integer
        arithmetic. Unmerged: two weights with the same turn in one round are two entries."""
        out = []
        for (w, lx, lz), m in sorted(self._weights.items(), key=lambda kv: (Fraction(kv[0][0]), kv[0][1], kv[0][2])):
            f = Fraction(w)
            out.append((f.numerator, f.denominator, lx, lz, m))
        return tuple(out), self._rs, self._N


# ----------------------------------------------------------------------------- the census


def leaf_census(policy, coherent, step: str, instance: Optional[Instance] = None) -> Census:
    """Every leaf of `step` in the run of `policy`, on the frozen coherent result `coherent` (the provider's
    `coherent`, `fullalg.price_full(policy, 2048, delta, detail=True)` for a band policy) and the instance (default:
    the pinned one). `policy` is a tcost policy at exact widths or a PhaseProduct provider (`pp_provider`)."""
    from . import pp_provider
    inst = board_instance() if instance is None else instance
    return pp_provider.of(policy).leaf_census(coherent, step, inst)


def band_leaf_census(policy, coherent, step: str, inst: Instance) -> Census:
    """`leaf_census` of a band policy: its Toom-Cook recursion along the chain (`tree`, `factored`)."""
    row = part_of(coherent, step)
    calls = int(row["count"])
    lp = l2q_policy(policy)
    subs = sub_products(lp, coherent, step)
    weights = _weights(lp, subs)
    fact = factored(lp, subs)
    per_leaf = sum((lx + lz) * m for (_, lx, lz), m in weights.items())
    leaves = sum(weights.values())
    if step in PER_ROUND:
        xW = int(coherent["widths"]["xW"])
        _need(calls == xW, f"{step}: {calls} calls, expected one per exponent bit ({xW})")
        return Census(step, calls, per_leaf * calls, leaves, per_call=_Rounds(weights, round_r(step, inst, calls), inst.N),
                      fact=fact)
    scale = step_phi(coherent, step, inst) / 2
    return Census(step, calls, per_leaf * calls, leaves, shared=_leaves(weights, scale), fact=fact, scale=scale)


def tree_leaf_census(pp, coherent, step: str, inst: Instance) -> Census:
    """`leaf_census` of a provider whose products are lowered through a tree (`pp_provider.TreeProvider`). The call and
    its sub-products are found as for a band policy (`part_of`; a balanced call split by its IR body at the tree's own
    reserve capacities, `balanced_split` on the run's reserve holder, and checked against the part's `balanced_into`);
    each sub-product's leaves are the tree's. The factored census has one entry per frontier of the tree: every
    root-to-frontier path through explicit nodes (each explicit child at its own checkpoint width) is one entry whose
    first levels hold the single Toom coefficient each explicit node applies on the path, followed by the `bands`
    chain's own levels below the frontier (`levels`, as for a band policy) or nothing at a leaf. So every leaf's weight
    is `mult` times one coefficient per level, as in a band policy's census, and on the tree `bands` the census is the
    band policy's entry for entry."""
    row = part_of(coherent, step)
    calls = int(row["count"])
    xw, zw = int(row["xw"]), int(row["zw"])
    run = pp.run
    if row["site"].startswith("balanced_"):
        subs = balanced_split(run.holder, coherent, xw, zw, row["site"] == "balanced_cphase_product")
        got = Counter((a, b) for a, b, _ in subs)
        want = Counter()
        for sub in row["balanced_into"] or ():
            want[(int(sub["xw"]), int(sub["zw"]))] += int(sub["count"])
        _need(got == want, f"{step}: the balanced split {sorted(got.items())} disagrees with the coherent part's "
                           f"balanced_into {sorted(want.items())}")
    else:
        subs = ((xw, zw, 1),)
    from l2q_full.bloqs import policy_phase_product as ppp
    lp = ppp._norm_policy(run.LP)
    fact = []

    def frontier(node, wx, wz, prefix, a, b, mult):
        step_ = None if node in ("leaf", "bands") else run._step(node, wx, wz)
        if node == "bands" or step_ is None:
            lx, lz, lv = levels(lp, wx, wz) if node == "bands" else (wx, wz, ())
            size = 1
            for c in lv:
                size *= len(c)
            fact.append({"a": a, "b": b, "mult": mult, "lx": lx, "lz": lz, "levels": tuple(prefix) + tuple(lv),
                         "leaves": size})
            return
        table, child, children = step_
        limb = min(wx // table.k, wz // table.k)
        for l, (sub, width) in enumerate(zip(children, run._widths(table, wx, wz, child, len(children)))):
            c = Fraction(table.coeff(l, limb))
            frontier(sub, width, width, prefix + [(c,)], a, b, mult)

    for a, b, mult in subs:
        frontier(run.at(a, b), a, b, [], a, b, mult)
    fact = tuple(fact)
    weights: Counter = Counter()
    for w, lx, lz in leaf_weights(fact):
        weights[(_plain(w), lx, lz)] += 1
    per_leaf = sum((lx + lz) * m for (_, lx, lz), m in weights.items())
    leaves = sum(weights.values())
    if step in PER_ROUND:
        xW = int(coherent["widths"]["xW"])
        _need(calls == xW, f"{step}: {calls} calls, expected one per exponent bit ({xW})")
        return Census(step, calls, per_leaf * calls, leaves, per_call=_Rounds(weights, round_r(step, inst, calls), inst.N),
                      fact=fact)
    scale = step_phi(coherent, step, inst) / 2
    return Census(step, calls, per_leaf * calls, leaves, shared=_leaves(weights, scale), fact=fact, scale=scale)
