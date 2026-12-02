"""Publishing a coherent HRS-PP-hybrid with the `exponent` QFT family, as the hybrid publishes any design
(`request.build_hybrid_request`): the design at 1e-2, the design-free price of the same selection at the other
three deltas, every block's evidence and `archive.comparator` the declared selection.

REAL: the coherent hybrid export with `submittedFullRunDesign := { exponent := catalytic/approximate 25e-5 }` printed by a
development build of ForShor (`data/hybrid_coherent_exponent_cat_approx.*`)
and the undesigned coherent export A it must equal off 1e-2. STOOD IN FOR: the STO mirror and the
publisher, as in `test_hybrid_publication.py`. Seam checks only: request -> panels, the design-free seam against A,
and the publisher. Each test names the production change that fails it.
"""
from __future__ import annotations

import gzip
import hashlib
import json

import pytest

import _hybrid_support as S
import intake_v2
from export_v2 import canon, comparator_overlay, evidence, mapping, request
from test_hybrid_publication import AT, HEAD, LOGIN, ctx, policy_json_of, price_of, publisher, source  # noqa: F401

pytestmark = pytest.mark.slow
NAME = "hybrid_coherent_exponent_cat_approx"
SHA256 = "0b0283d6ba40c8fcec05425878803e88104192e2e64add711916c5de62b3b81c"
CAT_A = {"backend": "catalytic", "target": "approximate", "max_error": "25e-5"}


def doc():
    raw = gzip.decompress((S.DATA / f"{NAME}.json.gz").read_bytes())
    assert hashlib.sha256(raw).hexdigest() == SHA256
    return json.loads(raw)


def text() -> bytes:
    return gzip.decompress((S.DATA / f"{NAME}.Policy.lean.gz").read_bytes())


def forshor_of(ctx, d):
    P = ctx["eng"].tables.Policy.from_json(policy_json_of(ctx, d))
    return intake_v2.forshor_record(ctx["eng"], P, request.hybrid_gated(d), ctx["model"]["forshor"]["pin"])


def build(ctx, d, t):
    return json.loads(json.dumps(request.build_hybrid_request(
        policy_json_of(ctx, d), compiled=d, verifier_pin=comparator_overlay.VERIFIER_PIN, lean_source=t,
        **{**ctx["common"], "forshor": forshor_of(ctx, d)})))


@pytest.fixture(scope="module")
def built(ctx):
    return {"X": build(ctx, doc(), text()), "A": build(ctx, S.raw("A"), source("A"))}


def full_blocks(req):
    return {p["delta"]: p for p in req["priced"] if p["board"] == "full"}


def test_the_exponent_design_is_priced_at_1e2_only(built):
    # Fails if the exponent hybrid has a full row off 1e-2, or its design is dropped at 1e-2.
    req = built["X"]
    assert list(full_blocks(req)) == [mapping.HYBRID_DELTA]
    key = req["archive"]["comparator"]
    assert key["readout"] == "coherent" and key["design"] == {"exponent": CAT_A} and key["approx_ct"] is None
    for delta, p in full_blocks(req).items():
        h = p["panel"]["fullRun"]["hybrid"]
        assert h["mode"] == "hrs-pp-hybrid-coherent" and h["evidence"]["selection"] == key
        assert (p["row"]["T"], p["row"]["qubits"]) == (h["T"], h["qubits"])
        if delta == mapping.DESIGN_DELTA:
            assert (h["design"], h["verdict"], sorted(h["families"])) == ({"exponent": CAT_A}, "A", ["exponent"])
            m = h["families"]["exponent"]["members"][0]
            assert (m["slot"], m["width"], m["count"], m["kMax"]) == ("exponent", h["rounds"], 1, 26)
            assert h["catalyst"]["b"] == 27 and h["timeline"]["designedExponentQftPeak"] == m["workspaceQubits"]
        else:
            assert (h["design"], h["verdict"], h["families"], h["catalyst"]) == (None, "A0", {}, None)
            assert "designedExponentQftPeak" not in h["timeline"]


def test_the_exponent_hybrid_keeps_the_undesigned_hybrids_other_panels(built):
    # The seam: fails if the 1e-2 block equals export A's (the same policy, readout and cuts with no design), or the
    # panels around it (pp at four deltas, the reference full panel at 1e-2) differ from A's.
    x, a = full_blocks(built["X"]), full_blocks(built["A"])
    assert list(x) == list(a) == [mapping.HYBRID_DELTA]
    assert price_of(x["1e-2"]["panel"]["fullRun"]["hybrid"]) != price_of(a["1e-2"]["panel"]["fullRun"]["hybrid"])
    # the pp panels and the reference full panels around the block are A's
    for p, q in zip(built["X"]["priced"], built["A"]["priced"]):
        pp, qq = json.loads(json.dumps(p["panel"])), json.loads(json.dumps(q["panel"]))
        for panel in (pp, qq):
            panel.pop("verification")
            (panel.get("fullRun") or {}).pop("hybrid", None)
        assert pp == qq, (p["board"], p["delta"])


def test_the_publisher_publishes_the_coherent_exponent_hybrid(ctx, built, publisher, tmp_path):
    # Fails if `publish_verification` refuses the coherent exponent hybrid (e.g. reads its design as a reference design
    # priced with the readout, or refuses its source), or sends anything but the request built above.
    d, t = doc(), text()
    pj = policy_json_of(ctx, d)
    P = ctx["eng"].tables.Policy.from_json(pj)
    v = {"schema": intake_v2.VERIFICATION_SCHEMA, "digest": canon.policy_digest(pj), "mode": pj["mode"], "board": "pp",
         "policy": pj, "printed": d, "envelope": {"record": {}}, "model": ctx["model"], "login": LOGIN, "createdAt": AT,
         "forshor": forshor_of(ctx, d), "leanSource": t.decode(), "leanSha256": hashlib.sha256(t).hexdigest(),
         "localReadoutQualification": {"mode": "coherent", "evidence": None},
         "localComparatorQualification": {"comparator": "HRS-PP-hybrid",
                                          "evidence": intake_v2.bind_comparator(P, d, t.decode()).evidence}}
    out = publisher.publish(json.loads(json.dumps(v)), tmp_path)
    assert out["boards"] == ["full", "pp"]
    payload = json.loads(json.dumps(publisher.sent[-1]))
    assert payload["priced"] == built["X"]["priced"]
    assert publisher.archived[-1] == {"readout": "coherent", "primitive": None, "design": None,
                                      "comparator": built["X"]["archive"]["comparator"]}


def test_a_coherent_exponent_hybrid_whose_source_declares_no_design_is_refused(ctx, publisher, tmp_path):
    # Fails if the publisher prices an exponent design its source does not declare (export A's source with this export).
    d = doc()
    pj = policy_json_of(ctx, d)
    t = source("A")
    v = {"schema": intake_v2.VERIFICATION_SCHEMA, "digest": canon.policy_digest(pj), "mode": pj["mode"], "board": "pp",
         "policy": pj, "printed": d, "envelope": {"record": {}}, "model": ctx["model"], "login": LOGIN, "createdAt": AT,
         "forshor": None, "leanSource": t.decode(), "leanSha256": hashlib.sha256(t).hexdigest(),
         "localReadoutQualification": {"mode": "coherent", "evidence": None},
         "localComparatorQualification": {"comparator": "HRS-PP-hybrid", "evidence": {}}}
    with pytest.raises(intake_v2.Refused, match="does not match the submitted Lean file"):
        publisher.publish(v, tmp_path)
    assert not publisher.sent and not publisher.archived
