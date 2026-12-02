"""The HRS-PP-hybrid on the COHERENT readout beside a synthesis method (fallback, mixed fallback, direct).

One pool rule, as on the measured run: the pool is carved once (cuts, members, catalyst preparation), the rest is divided
once over the run's rotations -- here the exponent IQFT's included -- and each method re-prices its sites at that
tolerance. A coherent run offers methods alone: no QFT choice, no catalytic phase-product step, no Step 4 method, no
exponent family; the global method reaches the exponent IQFT. The coherent reference run keeps its refusals.

WHAT IS REAL: the recorded coherent exports A, D and G (`_hybrid_support`) and their sources, the comparator binding, the
engine, the overlays, the verifier route (`verify_submission`) and the publisher (`publish_verification`). STOOD IN FOR:
ForShor's build (the recorded document with the synthesis selection added, as in `test_hybrid_publication.with_methods`)
and the STO mirror.
"""
from __future__ import annotations

import json
from fractions import Fraction

import pytest

import _synthesis_support as SS  # noqa: F401  (puts evaluation/ on the path)
import intake_v2  # noqa: E402
from export_v2 import comparator_overlay, fallback_overlay as fo, mapping, pricing  # noqa: E402

import _hybrid_support as S  # noqa: E402
import test_hybrid_publication as H  # noqa: E402

ctx, publisher = H.ctx, H.publisher
METHODS = ("fallback", "mixed_fallback", "direct")
KEYS = ("A", "D", "G")


def coherent_with(key, method=None, **kw):
    doc, text = S.raw(key), H.source(key).decode()
    return SS.with_methods(doc, text, method, **kw) if method else (doc, text)


def steps(key, body, fields):
    return SS.with_design(S.raw(key), H.source(key).decode(), body, fields)


def forshor_of(ctx, doc):
    P = ctx["eng"].tables.Policy.from_json(H.policy_json_of(ctx, doc))
    return intake_v2.forshor_record(ctx["eng"], P, intake_v2.without_full_run(intake_v2.without_comparator(doc)),
                                    ctx["model"]["forshor"]["pin"])


def request_of(ctx, doc, text):
    from export_v2 import request
    return json.loads(json.dumps(request.build_hybrid_request(
        H.policy_json_of(ctx, doc), compiled=doc, verifier_pin=comparator_overlay.VERIFIER_PIN, lean_source=text.encode(),
        **{**ctx["common"], "forshor": forshor_of(ctx, doc)})))


def priced(key, doc, text):
    """The coherent hybrid's synthesis price on the frozen coherent reference (`fallback_overlay.price_hybrid`)."""
    P = S.template_policy()
    return fo.price_hybrid(P, S.coherent_of("template"), doc, verifier_pin=comparator_overlay.VERIFIER_PIN,
                           lean_source=text.encode())


# ---------------------------------------------------------------- the price (engine)

@pytest.mark.slow
@pytest.mark.parametrize("method", METHODS)
@pytest.mark.parametrize("key", KEYS)
def test_a_method_on_the_coherent_hybrid_is_priced_at_the_runs_own_tolerance(key, method):
    # Fails if `price_hybrid` refuses the coherent hybrid (`R:fallback-route`), or prices it with another route, another
    # census or another tolerance than the coherent projection's: the global method reaches the exponent IQFT's rotations.
    doc, text = coherent_with(key, method)
    out = priced(key, doc, text)
    P, coherent = S.template_policy(), S.coherent_of("template")
    stripped, _ = fo.strip_document(doc, hybrid=True)
    base = comparator_overlay.project(P, coherent, comparator_overlay.bind_compiled_hybrid(
        P, stripped, verifier_pin=comparator_overlay.VERIFIER_PIN, lean_source=text.encode()))
    assert base["mode"] == "hrs-pp-hybrid-coherent" and out["route"] == "hybrid-coherent"
    assert out["baseMode"] == base["mode"] and out["baseT"] == base["T"] and out["eps"] == base["eps"]
    assert out["rotations"] == base["rotations"] and out["epsExact"] == str(fo.exact_eps(base))
    sites = out["sites"]
    assert set(sites) == {"comparator", "rest"} and sites["rest"]["method"] == method
    assert sites["rest"]["rotations"] >= base["iqftRotations"]
    assert sum(v["rotations"] for v in sites.values()) == base["rotations"]
    assert out["tKind"] == "expected" and "T" not in out and out["tExpected"] < base["T"]
    assert out["qubits"] == base["qubits"] + (1 if method != "direct" else 0)
    assert out["measuredAncillaQubits"] == (1 if method != "direct" else 0)
    rs = base["tPerRotation"]
    assert out["tExpected"] == pytest.approx(base["T"] + sum(v["rotations"] * (v["tPerRotation"] - rs) for v in sites.values()),
                                             rel=1e-12)


@pytest.mark.slow
def test_the_steps_of_the_coherent_hybrid_take_methods_and_the_exponent_iqft_stays_with_the_global_one():
    doc, text = steps("A", {"phase_product": {"step1": {"backend": "fallback"}, "step2": {"backend": "direct"},
                                              "step5": {"backend": "mixed_fallback"}}},
                      "step1 := some .fallback, step2 := some .direct, step5 := some .mixedFallback")
    out = priced("A", doc, text)
    assert {k: v["method"] for k, v in out["sites"].items()} == {"step1": "fallback", "step2": "direct", "step5": "mixed_fallback"}
    assert out["route"] == "hybrid-coherent" and "rest" not in out["sites"]
    assert all(out["sites"][s]["rotations"] > 0 for s in out["sites"])


def cut_members(t):
    """Export G with its four comparator members cut at `t` instead of 85, and its source declaring that cut (as
    `test_hybrid_publication.cut_members`; ForShor prints these keys for that declaration, these bytes were not printed by it)."""
    body = json.dumps(S.raw("G"))
    for was, now in (('"t": 85', f'"t": {t}'), ("approx_qft(t=85)", f"approx_qft(t={t})"), ('"85", "pX"', f'"{t}", "pX"')):
        body = body.replace(was, now)
    text = H.source("G").decode()
    old = "{ wide := some 85, carry := some 85, accum := some 85, low := some 85 }"
    assert text.count(old) == 1
    return json.loads(body), text.replace(old, f"{{ wide := some {t}, carry := some {t}, accum := some {t}, low := some {t} }}")


@pytest.mark.slow
@pytest.mark.parametrize("method", METHODS)
@pytest.mark.parametrize("key", ["A", "G", "G-cut"])
def test_the_coherent_cuts_and_the_methods_share_one_pool(key, method):
    # Fails if a method re-divides the pool, or a site is priced at another tolerance than the run's: what the pool
    # carves (cuts, members) plus the methods' share (R eps; R g / 2 for direct) stays inside the pool, the exponent
    # IQFT's rotations in the base total.
    from test_synthesis_error_budget import share
    doc, text = SS.with_methods(*(cut_members(33) if key == "G-cut" else coherent_with(key)), method, fields="", qft={})
    P, coherent = S.template_policy(), S.coherent_of("template")
    stripped, rotations = fo.strip_document(doc, hybrid=True)
    base = comparator_overlay.project(P, coherent, comparator_overlay.bind_compiled_hybrid(
        P, stripped, verifier_pin=comparator_overlay.VERIFIER_PIN, lean_source=text.encode()))
    out = fo.project(base, fo.sites_of(coherent, base, rotations, route="hybrid-coherent"), route="hybrid-coherent")
    budget = base["budget"]
    pool, eps, rest = Fraction(budget["pool"]), fo.exact_eps(base), Fraction(budget["synthesisBudget"])
    ledger = budget["ledger"]
    carved = Fraction(ledger["hybridCT"]) + Fraction(ledger["comparator"]) + Fraction(budget["prepBudget"])
    assert pool == Fraction(1, 200) and rest == eps * int(base["rotations"])
    assert (carved > Fraction(1, 1000)) == (key == "G-cut") and carved + rest <= pool
    rot, grids = share(out, eps)
    assert rot <= rest and all(g <= 2 * eps for g in grids) and carved + rot <= pool


@pytest.mark.slow
def test_the_pricing_hook_offers_methods_beside_the_coherent_hybrid_only():
    # Fails if `price_views` refuses a coherent hybrid with a method, or stops refusing the coherent reference run
    # (and a hybrid at another delta).
    doc, text = coherent_with("A", "fallback")
    P = S.template_policy()
    stripped, rotations = fo.strip_document(doc, hybrid=True)
    bound = comparator_overlay.bind_compiled_hybrid(P, stripped, verifier_pin=comparator_overlay.VERIFIER_PIN,
                                                    lean_source=text.encode())
    full = pricing.price_views(P, "t", mapping.HYBRID_DELTA, ["full"], measured=False, hybrid=bound, fallback=rotations)["full"]["full"]
    assert full["hybrid"]["mode"] == "hrs-pp-hybrid-coherent" and "readout" not in full
    assert full["expected"]["methods"] == ["rotation-fallback"] and full["synthesis"]["route"] == "hybrid-coherent"
    assert full["expected"]["baseT"] == full["hybrid"]["T"]
    with pytest.raises(ValueError, match="semiclassical readout"):
        pricing.price_views(P, "t", mapping.DESIGN_DELTA, ["full"], measured=False, fallback={"global": "fallback"})
    with pytest.raises(ValueError, match="1e-2 only"):
        pricing.price_views(P, "t", "3e-4", ["full"], measured=False, hybrid=bound, fallback=rotations)


# ---------------------------------------------------------------- the intake matrix (no engine)

def gate(document):
    """The readout route's checks on a compiled coherent hybrid export (`policy_from_lean`'s hybrid branch)."""
    intake_v2.readout_route_gate(document)
    return intake_v2.compiled_comparator(intake_v2.fallback_rotations(document, hybrid=True)[0])


@pytest.mark.parametrize("method", METHODS)
@pytest.mark.parametrize("body", [{"synthesis": {"global": "FALLBACK"}},
                                  {"qft": {"comparator": {"rotation_backend": "FALLBACK"}}},
                                  {"qft": {"data": {"rotation_backend": "FALLBACK"}, "work": {"rotation_backend": "FALLBACK"}}},
                                  {"phase_product": {"step1": {"backend": "FALLBACK"}, "step5": {"backend": "FALLBACK"}}}])
def test_a_coherent_hybrid_export_with_methods_is_admitted(body, method):
    # Fails if the readout route's gate refuses a coherent hybrid whose design holds methods only.
    text = json.loads(json.dumps(body).replace("FALLBACK", method))
    document = {**S.raw("A"), "submitted_full_run": {"schema": "forshor.full-run-selection/v1",
                                                     "design": {"schema": "forshor.design-local/v1", **text}}}
    selection = gate(document)
    assert selection["readout"] == "coherent" and selection["design"] is None


@pytest.mark.parametrize("body, why", [
    ({"phase_product": {"step4": {"backend": "fallback"}}}, "Step 4"),
    ({"qft": {"exponent": {"rotation_backend": "fallback"}}}, "R:fallback-exponent"),
    ({"qft": {"exponent": {"backend": "catalytic", "target": "exact"}}, "synthesis": {"global": "fallback"}}, "exponent"),
    ({"qft": {"exponent": {"backend": "ross_selinger", "target": "exact"}, "comparator": {"rotation_backend": "direct"}}}, "exponent"),
    ({"qft": {"data": {"backend": "catalytic", "target": "exact"}}, "synthesis": {"global": "fallback"}}, "coherent readout"),
    ({"phase_product": {"step2": {"backend": "catalytic", "max_error": "1e-3"}}, "synthesis": {"global": "fallback"}}, "coherent readout"),
    ({"qft": {"scratch": {"rotation_backend": "fallback"}}}, "R:cmp-scratch-family"),
])
def test_a_coherent_hybrid_export_beside_a_design_or_step4_or_exponent_is_refused(body, why):
    # Fails if the gate admits a QFT choice, a catalytic step, a Step 4 method, an exponent family or exponent methods
    # beside the coherent hybrid's methods.
    document = {**S.raw("A"), "submitted_full_run": {"schema": "forshor.full-run-selection/v1",
                                                     "design": {"schema": "forshor.design-local/v1", **body}}}
    with pytest.raises(intake_v2.Refused, match=why):
        gate(document)


def test_the_coherent_reference_run_keeps_its_refusal():
    reference = S.raw("A")
    reference = {k: v for k, v in reference.items() if not k.startswith("submitted_comparator") and k != "hybrid"}
    document = {**reference, "submitted_full_run": {"schema": "forshor.full-run-selection/v1", "design": {
        "schema": "forshor.design-local/v1", "synthesis": {"global": "fallback"}}}}
    with pytest.raises(intake_v2.Refused, match=intake_v2.COHERENT_DESIGN_REFUSAL):
        intake_v2.readout_route_gate(document)


# ---------------------------------------------------------------- verify, then publish, one document (engine)

@pytest.mark.slow
@pytest.mark.parametrize("key, method", [("A", "fallback"), ("A", "mixed_fallback"), ("A", "direct"), ("D", "fallback"),
                                         ("G", "mixed_fallback"), ("G", "direct")])
def test_verify_then_publish_binds_the_same_coherent_document(ctx, publisher, monkeypatch, tmp_path, key, method):
    # Fails if the verifier route and the publisher bind different documents for a coherent hybrid beside a method (the
    # document without its methods), if either refuses it, or if the published price is not the request's.
    doc, text = coherent_with(key, method)
    v = json.loads(json.dumps(SS.verify(ctx, monkeypatch, tmp_path, doc, text, login=H.LOGIN)))
    assert v["localReadoutQualification"] == {"mode": "coherent", "evidence": None}
    assert v["localFallbackQualification"]["sites"]["comparator"] == method
    publisher.publish(v, tmp_path)
    payload = json.loads(json.dumps(publisher.sent[-1]))
    req = request_of(ctx, doc, text)
    assert payload["priced"] == req["priced"] and payload["archive"]["comparator"] == req["archive"]["comparator"]
    blocks = H._full_blocks(payload)
    assert list(blocks) == ["1e-2"]
    run = blocks["1e-2"]["panel"]["fullRun"]
    assert run["hybrid"]["mode"] == "hrs-pp-hybrid-coherent" and run["synthesis"]["route"] == "hybrid-coherent"
    assert blocks["1e-2"]["row"]["tKind"] == "expected" and blocks["1e-2"]["row"]["T"] == run["expected"]["T"]
    assert req["archive"]["comparator"]["readout"] == "coherent"
    kind = publisher.archived[-1]
    assert kind["readout"] == "coherent" and set(kind["synthesis"].values()) == {method}


@pytest.mark.slow
def test_the_panels_without_methods_do_not_move(ctx):
    # Fails if the coherent hybrid's request changes without a method: every panel is the one it was.
    plain = H.hybrid_request(ctx, "A")
    doc, text = coherent_with("A", "fallback")
    mine = request_of(ctx, doc, text)
    for a, b in zip(mine["priced"], plain["priced"]):
        if (a["board"], a["delta"]) == ("full", mapping.DESIGN_DELTA):
            assert a["panel"]["fullRun"]["hybrid"]["T"] == b["panel"]["fullRun"]["hybrid"]["T"]
        else:
            assert a["row"] == b["row"] or a["board"] == "pp"
