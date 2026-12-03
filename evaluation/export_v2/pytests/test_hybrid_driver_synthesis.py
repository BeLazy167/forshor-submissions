"""The HRS-PP-hybrid beside the approximate-QFT driver and a synthesis method (fallback, mixed fallback, direct).

On the hybrid the driver IS its cuts (`aqft_overlay.fold_into_hybrid`), so the pool is carved once for the cuts, then
divided once over the run's rotations, and each method re-prices its sites at that tolerance: the same rule as the cuts
declared directly. The reference-route driver keeps `R:aqft-synthesis`; a catalytic phase-product step beside any driver
keeps `R:aqft-catalytic-step`.

WHAT IS REAL: the recorded driver export `aqft_hybrid_driver_B` and its source, the readout, comparator and driver
bindings, the engine, the overlays, the verifier route (`verify_submission`) and the publisher (`publish_verification`).
STOOD IN FOR: ForShor's build (the recorded document with the synthesis selection added, as in
`test_hybrid_publication.with_methods`) and the STO mirror.
"""
from __future__ import annotations

import json
from fractions import Fraction

import pytest

import _synthesis_support as SS  # noqa: F401  (puts evaluation/ on the path)
import intake_v2  # noqa: E402
from export_v2 import comparator_overlay, fallback_overlay as fo  # noqa: E402

import _hybrid_support as S  # noqa: E402
import test_hybrid_publication as H  # noqa: E402

ctx, publisher = H.ctx, H.publisher
DRIVER = "aqft_hybrid_driver_B"
METHODS = ("fallback", "mixed_fallback", "direct")
CUTS = {"t1": {"cut": "leading_bit", "t": 85}, "t5": {"cut": "leading_bit", "t": 85}, "t2": {"cut": "truncated", "t": 85}}


def driver_with_methods(method, name=DRIVER, **kw):
    doc, text = SS.recorded(name)
    return SS.with_methods(doc, text, method, **kw)


def declared_cuts(doc, text):
    """The same cuts declared directly (`submittedHybridApproxCT`), the driver removed."""
    driver = "def submittedAqftDriver : Shor.AqftDriver := { work := .directCT 85, dataCarry := .arithmeticCT 85 }"
    assert driver in text
    text = text.replace(driver, "def submittedHybridApproxCT : Shor.HybridApproxCT := "
                                "{ t1 := some (.leadingBit 85), t5 := some (.leadingBit 85), t2 := some (.truncated 85) }")
    text = text.replace("import ForShor.ShorVerification.Framework.AqftDriver\n", "")
    doc = {k: v for k, v in doc.items() if k != "submitted_aqft_driver"}
    doc["submitted_hybrid_approx_ct"] = {"schema": "forshor.hybrid-approx-ct/v2", **CUTS}
    return doc, text


def request_of(ctx, doc, text):
    from export_v2 import request
    extra = {}
    if doc["submitted_readout"] == "coherent":
        bare = intake_v2.without_full_run(intake_v2.without_aqft(intake_v2.without_comparator(doc)))
        P = ctx["eng"].tables.Policy.from_json(H.policy_json_of(ctx, doc))
        extra["forshor"] = intake_v2.forshor_record(ctx["eng"], P, bare, ctx["model"]["forshor"]["pin"])
    return json.loads(json.dumps(request.build_hybrid_request(
        H.policy_json_of(ctx, doc), compiled=doc, verifier_pin=comparator_overlay.VERIFIER_PIN, lean_source=text.encode(),
        **{**ctx["common"], **extra})))


def without_hashes(value):
    """The value without the keys that name the document or its source (the one thing the two spellings differ in)."""
    if isinstance(value, dict):
        return {k: without_hashes(v) for k, v in value.items() if k not in ("sourceSha256", "irSha256", "documentSha256")}
    return [without_hashes(v) for v in value] if isinstance(value, list) else value


def design(**body):
    return {"schema": "forshor.full-run-selection/v1", "design": {"schema": "forshor.design-local/v1", **body}}


# ---------------------------------------------------------------- the refusal, by name (no engine)

@pytest.mark.parametrize("body", [{"synthesis": {"global": "fallback"}},
                                  {"qft": {"comparator": {"rotation_backend": "mixed_fallback"}}},
                                  {"qft": {"data": {"rotation_backend": "direct"}}, "synthesis": {"global": "direct"}},
                                  {"phase_product": {"step5": {"backend": "mixed_fallback"}}}])
def test_a_driver_on_the_hybrid_is_admitted_beside_a_synthesis_method(body):
    # Fails if `check_aqft_beside` refuses a method beside the driver on the hybrid (R:aqft-synthesis).
    hyb = {**S.raw("B"), "submitted_aqft_driver": json.loads(json.dumps(SS.recorded(DRIVER)[0]["submitted_aqft_driver"]))}
    assert intake_v2.compiled_aqft({**hyb, "submitted_full_run": design(**body)}) == hyb["submitted_aqft_driver"]


@pytest.mark.parametrize("body", [{"synthesis": {"global": "fallback"}},
                                  {"qft": {"scratch": {"rotation_backend": "direct"}}},
                                  {"phase_product": {"step5": {"backend": "mixed_fallback"}}}])
def test_the_reference_route_driver_keeps_the_synthesis_refusal(body):
    reference = SS.recorded("aqft_reference_driver_A2")[0]
    with pytest.raises(intake_v2.Refused, match="R:aqft-synthesis"):
        intake_v2.compiled_aqft({**reference, "submitted_full_run": design(**body)})


def test_a_catalytic_step_beside_the_driver_on_the_hybrid_keeps_its_refusal():
    hyb = SS.recorded(DRIVER)[0]
    step = {"phase_product": {"step2": {"backend": "catalytic", "max_error": "1e-3"}}, "synthesis": {"global": "fallback"}}
    with pytest.raises(intake_v2.Refused, match="R:aqft-catalytic-step"):
        intake_v2.compiled_aqft({**hyb, "submitted_full_run": design(**step)})


# ---------------------------------------------------------------- the price (engine)

@pytest.mark.slow
@pytest.mark.parametrize("method", METHODS)
def test_the_driver_beside_a_method_prices_as_the_same_cuts_declared_directly(ctx, method):
    # Fails if the folded driver and the directly declared cuts are priced by different rules beside a method: the two
    # requests are equal except `archive.aqft` and the hashes of the document and source the evidence names.
    mine = request_of(ctx, *driver_with_methods(method))
    direct = request_of(ctx, *declared_cuts(*driver_with_methods(method)))
    assert mine["archive"].pop("aqft") == SS.recorded(DRIVER)[0]["submitted_aqft_driver"]
    assert "aqft" not in direct["archive"]
    full = [p for p in mine["priced"] if p["board"] == "full"]
    assert [p["delta"] for p in full] == ["1e-2"] and "expected" in full[0]["panel"]["fullRun"]
    assert full[0]["row"]["tKind"] == "expected"

    assert without_hashes(mine["priced"]) == without_hashes(direct["priced"])
    assert without_hashes(mine["submission"]) == without_hashes(direct["submission"])


def truncated_driver(t):
    """Export C (all three cut slots truncated at 85) as ONE driver, `work := arithmeticCT t, dataCarry := arithmeticCT t`,
    cut at `t` (the same construction as `test_hybrid_publication.cut_members`: ForShor prints these keys for that
    declaration; these bytes were not printed by it). At t = 33 the cuts fit the 1e-2 pool, at t = 30 they do not."""
    doc, text = SS.recorded("hybrid_e2e_C_measured_approx85")
    body = json.dumps(doc)
    for was, now in (('"t": 85', f'"t": {t}'), ("approx_qft(t=85)", f"approx_qft(t={t})"), ('"85", "pX"', f'"{t}", "pX"')):
        body = body.replace(was, now)
    doc = json.loads(body)
    cuts = doc.pop("submitted_hybrid_approx_ct")
    assert {k: v for k, v in cuts.items() if k != "schema"} == {s: {"cut": "truncated", "t": t} for s in ("t1", "t2", "t5")}
    doc["submitted_aqft_driver"] = {"schema": "forshor.aqft-driver/v1", "work": {"choice": "arithmeticCT", "t": t},
                                    "dataCarry": {"choice": "arithmeticCT", "t": t}}
    old = [l for l in text.splitlines() if l.startswith("def submittedHybridApproxCT")][-1]
    text = text.replace(old, f"def submittedAqftDriver : Shor.AqftDriver := {{ work := .arithmeticCT {t}, dataCarry := .arithmeticCT {t} }}")
    old = [l for l in text.splitlines() if l.startswith("def submittedHybridApproxCT")][0]
    text = text.replace(old + "\n", "").replace("ComparatorChoice\n", "ComparatorChoice\nimport ForShor.ShorVerification.Framework.AqftDriver\n", 1)
    return doc, text


@pytest.mark.slow
@pytest.mark.parametrize("method", METHODS)
@pytest.mark.parametrize("cuts", ["leading-bit-85", "truncated-33"])
def test_the_cuts_and_the_methods_share_one_pool(ctx, method, cuts):
    # Fails if a method re-divides the pool beside the cuts, or prices a site at another tolerance than the run's: the
    # pool is carved once for the cuts, the rest divided once over the run's rotations, and the methods' share (R eps; R g / 2
    # for direct) stays inside that rest.
    from export_v2 import readout_overlay
    from test_synthesis_error_budget import share
    recorded = SS.recorded(DRIVER) if cuts == "leading-bit-85" else truncated_driver(33)
    doc, text = SS.with_methods(*recorded, method, fields="", qft={})
    stripped, rotations = fo.strip_document(intake_v2.aqft_folded(doc), hybrid=True)
    P = intake_v2.policy_from_document(S.eng(), stripped)
    coherent = S.coherent_of("template")
    bound = comparator_overlay.bind_compiled_hybrid(P, stripped, verifier_pin=readout_overlay.VERIFIER_PIN, lean_source=text.encode())
    base = comparator_overlay.project(P, coherent, bound)
    out = fo.project(base, fo.sites_of(coherent, base, rotations, route="hybrid-measured"), route="hybrid-measured")
    budget = base["budget"]
    ledger = budget["ledger"]
    pool, eps, rest = Fraction(budget["pool"]), fo.exact_eps(base), Fraction(budget["synthesisBudget"])
    carved = Fraction(ledger["hybridCT"]) + Fraction(ledger["comparator"]) + Fraction(budget["prepBudget"])
    assert pool == Fraction(1, 200) and rest == eps * int(base["rotations"])
    assert (carved > Fraction(1, 1000)) == (cuts == "truncated-33") and carved + rest <= pool
    rot, grids = share(out, eps)
    assert rot <= rest and all(g <= 2 * eps for g in grids)
    assert carved + rot <= pool
    assert (out["baseT"], out["eps"], out["epsExact"], out["rotations"]) == (base["T"], base["eps"], str(eps), base["rotations"])


@pytest.mark.slow
@pytest.mark.parametrize("method", ["fallback", "direct"])
def test_the_pool_check_rules_on_cuts_beside_a_method(ctx, monkeypatch, tmp_path, method):
    # Fails if a method beside the driver lets the verifier skip `check_hybrid_pool`, so cuts outside the 1e-2 pool would
    # be refused at publication instead (R:budget), or if a method makes cuts that fit the pool unpriceable.
    with pytest.raises(intake_v2.Refused) as caught:
        SS.verify(ctx, monkeypatch, tmp_path, *SS.with_methods(*truncated_driver(30), method), login=H.LOGIN)
    assert caught.value.stage == "forshor"
    assert caught.value.reason.startswith(f"{intake_v2.HYBRID_POOL_REFUSAL}: R:budget: ") and "pool 0.005" in caught.value.reason
    v = SS.verify(ctx, monkeypatch, tmp_path, *SS.with_methods(*truncated_driver(33), method), login=H.LOGIN)
    assert v["localComparatorQualification"]["evidence"]["selection"]["approx_ct"]["t2"] == {"cut": "truncated", "t": 33}


# ---------------------------------------------------------------- verify, then publish, one document (engine)

@pytest.mark.slow
@pytest.mark.parametrize("method", METHODS)
def test_verify_then_publish_binds_the_same_document(ctx, publisher, monkeypatch, tmp_path, method):
    # Fails if the verifier route and the publisher bind different documents for a driver beside a method (the
    # hybrid's readout evidence hashes the document without its methods and with the cuts restated), or either refuses.
    doc, text = driver_with_methods(method)
    v = json.loads(json.dumps(SS.verify(ctx, monkeypatch, tmp_path, doc, text, login=H.LOGIN)))
    assert v["localAqftQualification"]["multiplication"] == "hybrid"
    assert v["localFallbackQualification"]["sites"]["comparator"] == method
    publisher.publish(v, tmp_path)
    payload = json.loads(json.dumps(publisher.sent[-1]))
    req = request_of(ctx, doc, text)
    assert payload["priced"] == req["priced"] and payload["archive"]["aqft"] == req["archive"]["aqft"]
    assert list(H._full_blocks(payload)) == ["1e-2"]
    for p in H._full_blocks(payload).values():
        assert "expected" in p["panel"]["fullRun"] and p["row"]["tKind"] == "expected"
    kind = publisher.archived[-1]
    assert kind["aqft"] == req["archive"]["aqft"] and kind["comparator"] == req["archive"]["comparator"]
    assert set(kind["synthesis"].values()) == {method}


@pytest.mark.slow
@pytest.mark.parametrize("name, method", [("aqft_F_hybrid_classic", "fallback"), ("aqft_D_hybrid_coherent", "mixed_fallback"),
                                          ("aqft_D_hybrid_coherent", "direct")])
def test_the_other_recorded_drivers_verify_and_publish_beside_a_method(ctx, publisher, monkeypatch, tmp_path, name, method):
    # Fails if the classic driver (measured) or the coherent driver, which share the folding of the cuts, is refused
    # beside a method on either route, or the two routes bind different documents.
    doc, text = driver_with_methods(method, name=name)
    v = json.loads(json.dumps(SS.verify(ctx, monkeypatch, tmp_path, doc, text, login=H.LOGIN)))
    publisher.publish(v, tmp_path)
    payload, req = json.loads(json.dumps(publisher.sent[-1])), request_of(ctx, doc, text)
    assert payload["priced"] == req["priced"] and payload["archive"]["aqft"] == doc["submitted_aqft_driver"]
    run = H._full_blocks(payload)["1e-2"]["panel"]["fullRun"]
    assert run["synthesis"]["route"] == ("hybrid-coherent" if doc["submitted_readout"] == "coherent" else "hybrid-measured")
    assert set(publisher.archived[-1]["synthesis"].values()) == {method}
