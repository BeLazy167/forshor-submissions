"""The `exponent` QFT family beside the coherent readout, for the reference multiplier and for the HRS-PP-hybrid.

Verified modularly: ONE judgment check for the one new module -- the priced realisation of the exponent IQFT
slot (each QftChoice corner rs/cat x exact/approximate, against the slot's interface: width xW, one call, error within its
allowance) -- and one seam check per new interface:

  pool       the slot's allowance is carved from the run's ONE pool, beside the hybrid's CT/comparator charges, and the
             ledger closes inside it (comparator_overlay; qft_overlay already does this on the reference run);
  swap       the slot term the hybrid applies equals the term qft_overlay applies to the reference coherent run for the
             same choice (same site, same realisation: census delta, band, error bound, catalyst width) -- the swap
             corollary: the realisation does not depend on which multiplier is around it;
  qubits     the slot's workspace replaces the exponent term of the hybrid's coherent timeline, nothing else;
  readout    beside the measured readout the family stays refused (`R:exponent-measured`), and beside the coherent
             readout another family with it stays refused (`R:semiclassical`).

No combination matrix: the four corners are the judgment's own cases, and each seam is checked once.
Every test names the production change that would fail it.
"""
from fractions import Fraction

import pytest

import _hybrid_support as S
from export_v2 import comparator_overlay as co, hybrid_census as hc, qft_overlay

pytestmark = pytest.mark.slow
R = 4095
RS_EXACT = {"backend": "ross_selinger", "target": "exact"}
RS_APPROX = {"backend": "ross_selinger", "target": "approximate", "max_error": "25e-5"}
CAT_EXACT = {"backend": "catalytic", "target": "exact"}
CAT_APPROX = {"backend": "catalytic", "target": "approximate", "max_error": "25e-5"}
CORNERS = {"rs-exact": RS_EXACT, "rs-approx": RS_APPROX, "cat-exact": CAT_EXACT, "cat-approx": CAT_APPROX}


def _bound(readout="coherent", cutoffs=hc.EXACT):
    return hc.port_binding(S.lp_of(S.sp2("exact")), readout=readout, cutoffs=cutoffs, balanced=True)


def hybrid(design=None, readout="coherent", cutoffs=hc.EXACT):
    return co.project(S.sp2("exact"), S.coherent_of("sp2"), _bound(readout, cutoffs), design=design)


def reference(design):
    return qft_overlay.project(S.sp2("exact"), S.coherent_of("sp2"), design)


def cls_of(fn):
    try:
        fn()
    except co.ComparatorRefused as e:
        return e.cls
    return "accepted"


# --------------------------------------------------------------------------- the judgment (one module)


@pytest.mark.parametrize("corner", list(CORNERS))
def test_judgment_the_exponent_slot_realisation(corner):
    """The exponent IQFT slot, each corner: one call at width xW, its error bound within its allowance (0 for an exact
    target), rs/exact untouched (A0: the undesigned price, bit for bit), the other three substituted. Production change
    that would fail this: pricing the exponent IQFT per round (R calls), at another width, or substituting rs/exact."""
    choice = CORNERS[corner]
    base = hybrid()
    p = hybrid({"exponent": choice})
    if corner == "rs-exact":
        assert p["verdict"] == "A0" and p["identity"]
        assert (p["T"], p["TBase"], p["rotations"], p["qubits"]) == (base["T"], base["TBase"], base["rotations"], base["qubits"])
        assert p["families"] == {}
        return
    assert p["verdict"] == "A" and not p["identity"]
    fam = p["families"]["exponent"]
    (m,) = fam["members"]
    assert (m["slot"], m["width"], m["count"], fam["calls"]) == ("exponent", R, 1, 1)
    assert (m["exactTBase"], m["exactRotations"]) == (p["iqftTBase"], p["iqftRotations"])
    allowance = Fraction(fam["allowance"])
    assert allowance == (Fraction(25, 10 ** 5) if choice["target"] == "approximate" else 0)
    assert Fraction(fam["errorBound"]) <= allowance or fam["errorBound"] == 0.0
    assert m["kMax"] == (R - 1 if choice["target"] == "exact" else m["kMax"]) and 1 <= m["kMax"] <= R - 1
    assert m["construction"] == ("banded" if choice["backend"] == "ross_selinger" else
                                 ("merged" if choice["target"] == "exact" else "bandedMerged"))


# --------------------------------------------------------------------------- the seams


@pytest.mark.parametrize("corner", ["rs-approx", "cat-exact", "cat-approx"])
def test_seam_swap_the_slot_term_is_the_reference_runs(corner):
    """The swap: the census delta, band and error bound the hybrid applies at the exponent slot are the ones qft_overlay
    applies to the reference coherent run for the same choice, and the catalyst is as wide. Production change that would
    fail this: a second exponent pricing rule in the comparator overlay that drifts from qft_overlay's."""
    choice = CORNERS[corner]
    coh = S.coherent_of("sp2")
    ref = reference({"exponent": choice})
    p, base = hybrid({"exponent": choice}), hybrid()
    rf, (m,) = ref["families"]["exponent"], p["families"]["exponent"]["members"]
    assert (p["TBase"] - base["TBase"], p["rotations"] - base["rotations"]) == \
           (ref["TBase"] - int(coh["T_base"]), ref["rotations"] - int(coh["rotations"]))
    assert (m["kMax"], m["width"]) == (rf["kMax"], rf["width"])
    assert p["families"]["exponent"]["errorBound"] == rf["errorBound"]
    assert (p["catalyst"] or {}).get("b") == (ref["catalyst"] or {}).get("b")
    if choice["backend"] == "catalytic":
        assert m["workspaceQubits"] == rf["workspaceQubits"]


@pytest.mark.parametrize("cutoffs", [hc.EXACT, hc.Cutoffs(85, 85, 85)], ids=["exact-ct", "ct85"])
def test_seam_pool_one_division(cutoffs):
    """The pool: the exponent allowance joins the CT and comparator charges in the ONE pool; prep and rate follow from that
    one claimed total, and the ledger closes inside the pool. Production change that would fail this: dividing the pool
    twice (pricing the exponent slot on top of an already-divided hybrid price) or dropping b_CT from the claim."""
    p = hybrid({"exponent": CAT_APPROX}, cutoffs=cutoffs)
    pool = Fraction(1, 2) * Fraction("1e-2")
    b = p["budget"]
    claimed = Fraction(25, 10 ** 5) + Fraction(b["ledger"]["hybridCT"]) + Fraction(b["ledger"]["comparator"])
    assert Fraction(b["pool"]) == pool and Fraction(b["allowances"]) == Fraction(25, 10 ** 5)
    assert Fraction(b["prepBudget"]) == min(pool / 10, (pool - claimed) / 2)
    assert Fraction(b["synthesisBudget"]) == pool - claimed - Fraction(b["prepBudget"])
    assert Fraction(b["ledger"]["total"]) <= pool
    assert p["eps"] == qft_overlay._lower_float(Fraction(b["synthesisBudget"]) / p["rotations"])
    assert p["T"] == p["TBase"] + p["rotations"] * p["tPerRotation"] + p["catalyst"]["prepT"]
    if cutoffs != hc.EXACT:
        assert Fraction(b["ledger"]["hybridCT"]) > 0


@pytest.mark.parametrize("corner", ["rs-approx", "cat-exact"])
def test_seam_qubits_the_exponent_term_of_the_coherent_timeline(corner):
    """The qubits: the slot's workspace replaces the exponent IQFT's term of the coherent timeline and no other term; the
    excess is measured from the coherent peak extra (which includes that term). Production change that would fail this:
    comparing against the multiplication's terms only (double-counting the exponent peak), or touching another slot."""
    p, base = hybrid({"exponent": CORNERS[corner]}), hybrid()
    t = p["timeline"]
    assert t["designedTerms"] == t["terms"] == base["timeline"]["terms"]
    assert t["peakExtra"] == max(max(t["terms"].values()), t["exponentQftPeak"])
    ws = p["families"]["exponent"]["members"][0].get("workspaceQubits")
    designed = max(t["exponentQftPeak"], 1) if ws is None else ws
    assert t["designedExponentQftPeak"] == designed
    excess = max(0, max([*t["terms"].values(), designed]) - t["peakExtra"])
    assert p["workspaceQubits"] == excess
    assert p["qubits"] == base["qubits"] + excess + p["catalystQubits"]
    assert "designedExponentQftPeak" not in base["timeline"]


@pytest.mark.parametrize("design,readout,cls", [
    ({"exponent": CAT_APPROX}, "measured", "R:exponent-measured"),
    ({"exponent": RS_EXACT}, "measured", "R:exponent-measured"),
    ({"exponent": CAT_EXACT, "data": RS_EXACT}, "coherent", "R:semiclassical"),
    ({"exponent": RS_APPROX, "comparator": CAT_EXACT}, "coherent", "R:semiclassical"),
    ({"exponent": RS_APPROX, "scratch": None}, "coherent", "R:cmp-scratch-family"),
    ({"exponent": CAT_APPROX}, "coherent", "accepted"),
])
def test_seam_readout_the_family_is_offered_beside_the_coherent_readout_only(design, readout, cls):
    """The readout seam: beside the measured readout the exponent IQFT does not exist (R:exponent-measured, before any
    collapse); beside the coherent one it is offered alone. Production change that would fail this: admitting the family
    on the measured route, or admitting another family beside the coherent readout with it."""
    assert cls_of(lambda: hybrid(design, readout=readout)) == cls


def test_the_exponent_slot_is_qualified_at_1e_2_only():
    """A design applies to the DESIGN_DELTA panel alone, the exponent family included. Production change that would fail
    this: pricing an exponent design at another delta."""
    with pytest.raises(co.ComparatorRefused, match="R:design-delta"):
        co.project(S.sp2("exact"), S.coherent_of("sp2", 1e-4), _bound(), design={"exponent": CAT_APPROX})
