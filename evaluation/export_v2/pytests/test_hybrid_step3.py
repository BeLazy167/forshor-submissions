"""The flag-carry Step 3 as an opt-in declaration (`submitted_hybrid_step3: "flag_carry"`).

One module check (J1's consumer side): the closed form `expected_sites(..., step3="flag_carry")` is the
port of `Hybrid.hybridRowsFlag` (forshor-hrs-hybrid `integration/ProviderStep3Flag.lean`), `core_ops(..., "flag_carry")`
of `census_coreSkeletonFlag`, and the overlay prices it from the rows alone. Predictions were written before the first
run; every test names the production change that would fail it.

    python -m pytest export_v2/pytests/test_hybrid_step3.py -q      (from evaluation/)
"""
from fractions import Fraction

import pytest

import _hybrid_support as S
from export_v2 import comparator_overlay as co, hybrid_census as hc

pytestmark = pytest.mark.slow
R = 4095
D, W = 2048, 2347
FLAG = "flag_carry"
MEMBERS85 = hc.Cutoffs(wide=85, carry=85, accum=85, low=85)


def lp():
    return S.lp_of(S.sp2("exact"))


def price(readout="measured", cutoffs=hc.EXACT, step3=hc.DEFAULT_STEP3, policy="sp2"):
    P = S.sp2("exact") if policy == "sp2" else S.template_policy()
    b = hc.port_binding(S.lp_of(P), readout=readout, cutoffs=cutoffs, step3=step3)
    return co.project(P, S.coherent_of(policy), b), b


def cls_of(fn):
    try:
        fn()
    except ValueError as e:
        return str(e).split(": ", 1)[0]
    return "accepted"


# --------------------------------------------------------------------------- the closed form (hybridRowsFlag)


def test_the_flag_census_is_hybrid_rows_flag():
    """24 sites per round; Step 3 = cmpWide, cmpWide†, cmpCarry, P3, cmpCarry†; every other site as hybridRows. Production
    change that would fail this: the flag Step 3 emitted with the borrowed helper's four `wide` transforms."""
    pools = (3298, 3297)
    a = hc.expected_sites(D, W, 0, pools=pools)
    f = hc.expected_sites(D, W, 0, pools=pools, step3=FLAG)
    assert len(a) == 26 and len(f) == 24
    step3 = [(s.slot, s.adjoint) for s in f if s.step == 3]
    assert step3 == [("cmpWide", False), ("cmpWide", True), ("cmpCarry", False), ("site3", False), ("cmpCarry", True)]
    assert [s for s in a if s.step != 3] == [s for s in f if s.step != 3]
    assert {(s.template, s.xw) for s in f if s.slot == "cmpWide"} == {("qft", D + 2)}
    rows = {r["slot"]: r["perRound"] for r in hc.grouped(f) if r["slot"] == "cmpWide"}
    assert rows == {"cmpWide": 2}


def test_the_flag_skeleton_is_census_core_skeleton_flag():
    """No CNOT, one phase gradient of d + 2 (`census_coreSkeletonFlag`). Production change that would fail this: the
    skeleton of the borrowed helper (2 CNOT, 2 gradients) kept under the flag Step 3."""
    assert hc.core_ops(D, W, FLAG) == {"H": 2 * W, "X": 5, "CNOT": 0, "Toffoli": 2,
                                        "phase_gradient": [{"n": D + 2, "calls": 1}]}
    assert hc.core_ops(D, W) == hc.core_ops(D, W, hc.DEFAULT_STEP3)
    assert cls_of(lambda: hc.expected_sites(D, W, 0, pools=(1, 1), step3="flagCarry")) == "R:hybrid-step3"


# --------------------------------------------------------------------------- the price against its twin


@pytest.mark.parametrize("readout", ["measured", "coherent"])
@pytest.mark.parametrize("cutoffs", [hc.EXACT, MEMBERS85])
def test_flag_carry_against_its_twin(readout, cutoffs):
    """Predictions: qubits, every timeline term and the static layout equal; TBase lower by exactly
    R (2 TBase(qft 2050) + T(gradient 2050)), rotations by R (2 rot(qft 2050) + rot(gradient 2050)); the comparator
    ledger term lower by exactly 2R ctBound(2050, tW). Production change that would fail this: a flag census whose
    sites or skeleton differ from hybridRowsFlag elsewhere, or a timeline that charges the helper."""
    pa, ba = price(readout, cutoffs)
    pf, bf = price(readout, cutoffs, FLAG)
    assert pf["qubits"] == pa["qubits"] and pf["timeline"]["terms"] == pa["timeline"]["terms"]
    assert pf["layout"] == pa["layout"]
    neg = S.coherent_of("sp2")["negate"]
    wide = {"template": "qft", "xw": D + 2, "zw": 0} if cutoffs.cut("wide") is None else \
        {"template": "approx_qft", "xw": D + 2, "zw": 0, "t": cutoffs.cut("wide")[1]}
    tb, tr = co.row_cost(lp(), wide, neg)
    g = co.gradient_classes(D + 2)
    assert pa["TBase"] - pf["TBase"] == R * (2 * tb + g["t"])
    assert pa["rotations"] - pf["rotations"] == R * (2 * tr + g["rotation"])
    t = cutoffs.cut("wide")
    want = Fraction(0) if t is None else 2 * R * co.ct_bound(D + 2, t[1])
    assert Fraction(pa["budget"]["ledger"]["comparator"]) - Fraction(pf["budget"]["ledger"]["comparator"]) == want
    assert pf["T"] < pa["T"]
    assert pf["step3"] == FLAG and "step3" not in pa


def test_the_measured_saving():
    """Measured, not assumed (T4's estimate was about -5.7 % on standardPolicy2 and -8 % on the template policy): the
    closed form gives -3.99 % and -8.11 % at exact CT, measured readout, delta 1e-2. Production change that would fail
    this: any change to the flag census or to a per-site price."""
    for policy, lo, hi in [("sp2", -0.0400, -0.0398), ("template", -0.0812, -0.0810)]:
        pa, _ = price(policy=policy)
        pf, _ = price(step3=FLAG, policy=policy)
        assert lo < pf["T"] / pa["T"] - 1 < hi
        assert pf["qubits"] == pa["qubits"]


# --------------------------------------------------------------------------- the default is unchanged


def test_the_default_price_is_unchanged_bit_for_bit():
    """`step3` omitted and `step3="borrowed_helper"` are one price, with no `step3` key, equal to the earlier price of the
    same census (the recorded exports' end-to-end test pins the bytes). Production change that would fail this: a
    `step3` key or any field added to the default output."""
    for readout in ("measured", "coherent"):
        P, coh = S.sp2("exact"), S.coherent_of("sp2")
        p0 = co.project(P, coh, hc.port_binding(lp(), readout=readout))
        p1 = co.project(P, coh, hc.port_binding(lp(), readout=readout, step3=hc.DEFAULT_STEP3))
        assert p0 == p1 and "step3" not in p0


@pytest.mark.parametrize("key", ["A", "B", "F"])
def test_recorded_exports_bind_as_borrowed_helper(key):
    """The recorded exports (no `submitted_hybrid_step3`) bind as the hybrid as built and their selection has no `step3`
    key. Production change that would fail this: reading the absence as flag-carry, or stamping a default key."""
    P = S.template_policy()
    b = hc.bind_compiled_hybrid(P, S.doc(key), verifier_pin=co.VERIFIER_PIN, lean_source=b"source")
    assert b.step3 == hc.DEFAULT_STEP3 and len(b.sites) == 26
    assert "step3" not in hc.selection_of(S.doc(key), b.cutoffs)


# --------------------------------------------------------------------------- refusals by name


@pytest.mark.parametrize("value", ["borrowed_helper", "flagCarry", True, None])
def test_a_printed_step3_other_than_flag_carry_is_refused(value):
    """ForShor prints `flag_carry` only. Production change that would fail this: accepting a printed default or a
    misspelling as a selection."""
    d = S.doc("B")
    d[hc.STEP3_KEY] = value
    assert cls_of(lambda: hc.step3_of(d)) == "R:hybrid-step3"
    assert cls_of(lambda: hc.bind_compiled_hybrid(S.template_policy(), d, verifier_pin=co.VERIFIER_PIN,
                                                  lean_source=b"s")) == "R:hybrid-step3"


def test_the_block_must_restate_the_step3():
    """A flag selection whose block does not say `families.step3.form = flag_carry`, or a block saying it without the
    selection, is refused. Production change that would fail this: binding the borrowed-helper census to a flag selection."""
    d = S.doc("B")
    d[hc.STEP3_KEY] = FLAG
    assert cls_of(lambda: hc.bind_compiled_hybrid(S.template_policy(), d, verifier_pin=co.VERIFIER_PIN,
                                                  lean_source=b"s")) == "R:hybrid-step3"
    d = S.doc("B")
    d["hybrid"]["families"]["step3"] = {"form": FLAG}
    assert cls_of(lambda: hc.bind_compiled_hybrid(S.template_policy(), d, verifier_pin=co.VERIFIER_PIN,
                                                  lean_source=b"s")) == "R:hybrid-step3"


def test_a_flag_selection_on_the_borrowed_census_is_refused():
    """The selection and the block agree, but the census is the borrowed helper's 26 sites: refused by the closed form.
    Production change that would fail this: an emitter that stamps the key and the family but keeps Step 3 (mutant)."""
    d = S.doc("B")
    d[hc.STEP3_KEY] = FLAG
    d["hybrid"]["families"]["step3"] = {"form": FLAG}
    assert cls_of(lambda: hc.bind_compiled_hybrid(S.template_policy(), d, verifier_pin=co.VERIFIER_PIN,
                                                  lean_source=b"s")) == "R:hybrid-census"


def test_the_key_without_the_hybrid_is_refused():
    """`submitted_hybrid_step3` alone never reads as the default comparator. Production change that would fail this:
    `applies` not listing the key."""
    d = S.explicit_scratch()
    d[hc.STEP3_KEY] = FLAG
    assert cls_of(lambda: co.applies(d)) == "R:hybrid-comparator"


# --------------------------------------------------------------------------- compiled flag-carry exports, end to end

#: Printed by ForShor at the operational pin (`forshor_policy_submission --balanced --readout submitted`, the template
#: policy with `submittedHybridStep3 := .flagCarry`), sha256 of the bytes.
FLAG_EXPORTS = {"I": ("hybrid_e2e_I_measured_flag_carry", "b72d6ed0ccb088e574a97ae3ff4cd7b30708ba213e1feb3592213cc6d47a6690"),
                "J": ("hybrid_e2e_J_coherent_flag_carry", "7471d7e2e043adfbbf6729bfb558a5598885bc424e74484d706876d3b7c90612")}


def flag_export(key):
    import hashlib, json
    name, sha = FLAG_EXPORTS[key]
    raw = S.raw_bytes(name)
    assert hashlib.sha256(raw).hexdigest() == sha
    return json.loads(raw)


@pytest.mark.parametrize("key,twin", [("I", "B"), ("J", "A")])
def test_the_compiled_flag_carry_exports_price_end_to_end(key, twin):
    """The emitted flag-carry block binds (24 sites, families.step3, the flag skeleton) and prices exactly as the closed
    form; against the recorded borrowed-helper twin of the same policy: same qubits, -8.11 % T. Production change that
    would fail this: an emitter whose flag census, skeleton or selection differs from hybridRowsFlag."""
    import intake_v2
    P, coh = S.template_policy(), S.coherent_of("template")
    d = flag_export(key)
    assert d[hc.STEP3_KEY] == FLAG and d["hybrid"]["families"]["step3"]["form"] == FLAG
    sel = intake_v2.compiled_comparator(d)
    p = co.price_run(P, coh, d, verifier_pin=co.VERIFIER_PIN, lean_source=b"source", selection=sel)
    b = hc.bind_compiled_hybrid(P, flag_export(key), verifier_pin=co.VERIFIER_PIN, lean_source=b"source")
    q = co.project(P, coh, hc.port_binding(S.lp_of(P), readout=b.readout, cutoffs=b.cutoffs, step3=FLAG))
    assert (p["T"], p["TBase"], p["rotations"], p["qubits"]) == (q["T"], q["TBase"], q["rotations"], q["qubits"])
    assert len(b.sites) == 24 and p["step3"] == FLAG and p["ops"]["CNOT"] == 0
    t = co.price_run(P, coh, S.doc(twin), verifier_pin=co.VERIFIER_PIN, lean_source=b"source")
    assert p["qubits"] == t["qubits"] and -0.0812 < p["T"] / t["T"] - 1 < -0.0810
