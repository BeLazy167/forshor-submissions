"""The intake's comparator binding (`intake_v2.compiled_comparator`, `intake_v2.bind_comparator`) after the rulings
the cut and route rules. The readout route reaches the binding (`_verify_submission` calls `bind_comparator` after the
readout binding); these tests pin what the binding reads off a compiled document and hands to the hybrid overlay. No Lean runs: the compiled keys are written exactly as ForShor prints them (the JSON byte strings
pinned in ForShor's `Submission/PolicyTests.lean`). At least two examples per refusal class, exact messages; each test
names the production change that would fail it.

    python -m pytest test_intake_comparator.py -q      (from evaluation/)
"""
import json
from pathlib import Path
import sys
import types

import pytest

EVAL = Path(__file__).resolve().parent
sys.path.insert(0, str(EVAL))
sys.path.insert(0, str(EVAL.parent))
sys.path.insert(0, str(EVAL / "starter" / "pack" / "harness"))
import intake_v2  # noqa: E402
import policy_options  # noqa: E402

DROPIN = EVAL / "starter" / "pack" / "examples" / "forshor_dropin.policy.json"
BIND = "the compiled comparator selection cannot be bound: "
BLOCK = {"schema": "forshor.hybrid/v1", "provider": "balanced"}
RS_E = {"backend": "ross_selinger", "target": "exact"}
CAT_E = {"backend": "catalytic", "target": "exact"}
CAT_A = {"backend": "catalytic", "target": "approximate", "max_error": "25e-5"}
RS_A = {"backend": "ross_selinger", "target": "approximate", "max_error": "25e-5"}
# What ForShor prints for `{ t1 := some (.truncated 85), t2 := some (.leadingBit 38), low := some 40 }`
# (`PolicyTests.lean`, the `HybridApproxCT.attest` guard), byte for byte.
APPROX_CT_PRINTED = ('{"low":{"cut":"truncated","t":40},"schema":"forshor.hybrid-approx-ct/v2",'
                     '"t1":{"cut":"truncated","t":85},"t2":{"cut":"leading_bit","t":38}}')


@pytest.fixture(scope="module")
def base():
    return json.loads(DROPIN.read_text())


def hybrid(base, readout="semiclassical", **keys):
    doc = {**base, "submitted_comparator": "HRS-PP-hybrid", "submitted_readout": readout, "hybrid": BLOCK}
    doc.update(keys)
    return {k: v for k, v in doc.items() if v is not None}


def design(**families):
    return {"schema": "forshor.full-run-selection/v1", "design": {"schema": "forshor.design-local/v1", "qft": families}}


def refused(doc):
    with pytest.raises(intake_v2.Refused) as caught:
        intake_v2.compiled_comparator(doc)
    assert caught.value.stage == "format"
    return caught.value.reason


# ---- the default: no key, no binding

def test_the_default_comparator_binds_nothing(base):
    # Fails if a document without `submitted_comparator` is ever handed to the hybrid overlay.
    assert intake_v2.compiled_comparator(base) is None
    assert intake_v2.compiled_comparator({**base, "submitted_full_run": design(data=CAT_A)}) is None
    assert intake_v2.compiled_comparator("not a document") is None
    assert intake_v2.bind_comparator(None, base, "namespace PolicySubmission\nend PolicySubmission\n") is None


@pytest.mark.parametrize("key,value", [("submitted_hybrid_approx_ct", json.loads(APPROX_CT_PRINTED)),
                                       ("submitted_scaled_catalytic_route", "B-Y"), ("hybrid", BLOCK)])
def test_a_hybrid_key_without_the_comparator_is_refused(base, key, value):
    # Fails if an approximate CT, a route or a block is silently ignored on the scratch comparator.
    assert refused({**base, key: value}) == (f"{BIND}the export carries {key} without submitted_comparator; they are "
                                             "printed only with the HRS-PP-hybrid comparator")


# ---- the binding, accepted

def test_the_minimal_hybrid_binding(base):
    # Fails if exact CT, route A or the reference design is bound as anything but None / "A".
    assert intake_v2.compiled_comparator(hybrid(base, readout="coherent")) == {
        "comparator": "HRS-PP-hybrid", "readout": "coherent", "approx_ct": None, "scaled_route": "A",
        "design": None, "hybrid": BLOCK}


def test_the_printed_approx_ct_is_bound_slot_for_slot(base):
    # Fails if a slot or its cut name (`leading_bit`, never `approximate`) is dropped or renamed on the way.
    assert intake_v2.compiled_comparator(hybrid(base, submitted_hybrid_approx_ct=json.loads(APPROX_CT_PRINTED)))["approx_ct"] == {
        "low": {"cut": "truncated", "t": 40}, "t1": {"cut": "truncated", "t": 85}, "t2": {"cut": "leading_bit", "t": 38}}


def test_the_full_hybrid_binding_passes_every_selector_through(base):
    # Fails if the route or the comparator family is dropped, or a family is bound under another name.
    doc = hybrid(base, submitted_hybrid_approx_ct={"schema": "forshor.hybrid-approx-ct/v2", "t2": {"cut": "leading_bit", "t": 38}},
                 submitted_scaled_catalytic_route="B-ext", submitted_full_run=design(work=CAT_A, comparator=CAT_E))
    assert intake_v2.compiled_comparator(doc) == {
        "comparator": "HRS-PP-hybrid", "readout": "semiclassical", "approx_ct": {"t2": {"cut": "leading_bit", "t": 38}},
        "scaled_route": "B-ext", "design": {"work": CAT_A, "comparator": CAT_E}, "hybrid": BLOCK}


@pytest.mark.parametrize("cuts,families", [
    ({"t1": {"cut": "truncated", "t": 85}, "t5": {"cut": "truncated", "t": 85}}, {"data": CAT_A}),          # the stacking rule
    ({"t2": {"cut": "leading_bit", "t": 85}}, {"work": RS_A, "comparator": CAT_E}),
    ({"wide": {"cut": "truncated", "t": 40}}, {"data": RS_A, "work": CAT_A}),
    ({"t2": {"cut": "truncated", "t": 85}}, {"data": RS_E}),                                                 # collapses
])
def test_stacking_across_families_is_bound(base, cuts, families):
    # Fails if the intake still refuses cross-family stacking (now allowed) or a Ross-Selinger exact cut family.
    doc = hybrid(base, submitted_hybrid_approx_ct={"schema": "forshor.hybrid-approx-ct/v2", **cuts},
                 submitted_full_run=design(**families))
    bound = intake_v2.compiled_comparator(doc)
    assert bound["approx_ct"] == cuts and bound["design"] == families


# ---- refusals, by class

@pytest.mark.parametrize("label", ["scratch", "HRS-PP", ""])
def test_another_comparator_label_is_refused(base, label):
    assert refused(hybrid(base, submitted_comparator=label)) == (
        f"{BIND}submitted_comparator is {label!r}; the only non-default comparator is 'HRS-PP-hybrid' (the scratch "
        "comparator prints no key)")


@pytest.mark.parametrize("readout", [None, "measured", 1])
def test_the_hybrid_needs_the_submitted_readout(base, readout):
    doc = hybrid(base)
    doc = {k: v for k, v in doc.items() if k != "submitted_readout"} if readout is None else {**doc, "submitted_readout": readout}
    assert refused(doc) == f"{BIND}the hybrid is exported with `--readout submitted`, and submitted_readout is {readout!r}"


@pytest.mark.parametrize("block", [None, {"schema": "forshor.hybrid/v0"}, "hybrid"])
def test_the_hybrid_needs_its_block(base, block):
    doc = hybrid(base)
    doc = {k: v for k, v in doc.items() if k != "hybrid"} if block is None else {**doc, "hybrid": block}
    assert refused(doc) == f"{BIND}the export carries no forshor.hybrid/v1 `hybrid` block"


@pytest.mark.parametrize("value", [{"schema": "forshor.hybrid-approx-ct/v1", "t1": 85, "t2": 85, "t5": 85}, [85, 85, 85]])
def test_an_approx_ct_of_another_schema_is_refused(base, value):
    # Fails if the first draft's v1 shape (three bare numbers) is read as v2.
    assert refused(hybrid(base, submitted_hybrid_approx_ct=value)) == (
        f"{BIND}submitted_hybrid_approx_ct is not a forshor.hybrid-approx-ct/v2 object: {value!r}")


@pytest.mark.parametrize("slot", ["lowM", "scaled"])
def test_an_unknown_slot_is_refused_and_the_a_minus_m_member_has_none(base, slot):
    value = {"schema": "forshor.hybrid-approx-ct/v2", slot: {"cut": "truncated", "t": 4}}
    assert refused(hybrid(base, submitted_hybrid_approx_ct=value)) == (
        f"{BIND}submitted_hybrid_approx_ct names unknown slots {[slot]} (known: {list(intake_v2.APPROX_CT_SLOTS)}; the "
        "a = -M member has no slot, it is exact only)")


@pytest.mark.parametrize("slot,cut", [("wide", {"cut": "leading_bit", "t": 4}), ("t1", {"cut": "approximate", "t": 4}),
                                      ("t2", {"cut": "truncated", "t": -1}), ("t5", {"cut": "truncated", "t": True}),
                                      ("carry", {"cut": "truncated", "t": 4, "x": 1}), ("low", 40)])
def test_a_malformed_cut_is_refused(base, slot, cut):
    # Fails if a comparator member takes ApproxQFT's plan, `approximate` is accepted as a cut name, or a bool/negative t.
    family = intake_v2.APPROX_CT_SLOTS[slot]
    assert refused(hybrid(base, submitted_hybrid_approx_ct={"schema": "forshor.hybrid-approx-ct/v2", slot: cut})) == (
        f"{BIND}submitted_hybrid_approx_ct.{slot} must be {{\"cut\": one of {list(intake_v2.APPROX_CT_CUTS[family])}, "
        f"\"t\": a non-negative integer}}: {cut!r}")


def test_an_approx_ct_that_cuts_nothing_is_refused(base):
    # ForShor canonicalises `{}` to exact CT and prints no key, so a printed empty object is not ForShor's.
    for value in ({"schema": "forshor.hybrid-approx-ct/v2"},) * 2:
        assert refused(hybrid(base, submitted_hybrid_approx_ct=value)) == (
            f"{BIND}submitted_hybrid_approx_ct cuts nothing; ForShor prints no key for exact CT")


@pytest.mark.parametrize("route", ["A", "B-Q", "b-y"])
def test_a_route_label_forshor_does_not_print_is_refused(base, route):
    assert refused(hybrid(base, submitted_scaled_catalytic_route=route, submitted_full_run=design(comparator=CAT_E))) == (
        f"{BIND}submitted_scaled_catalytic_route is {route!r}; ForShor prints one of ['B-Y', 'B-ext', 'B-pp'] (route A prints no key)")


@pytest.mark.parametrize("route,families", [("B-Y", None), ("B-pp", {"comparator": RS_E}), ("B-ext", {"data": CAT_E})])
def test_a_route_without_a_catalytic_comparator_family_is_refused(base, route, families):
    doc = hybrid(base, submitted_scaled_catalytic_route=route,
                 submitted_full_run=design(**families) if families else None)
    assert refused(doc) == (f"{BIND}route {route} builds the a = -M member under a catalytic comparator family, and the "
                            "design has none")


@pytest.mark.parametrize("choice", [RS_A, CAT_A])
def test_an_approximate_comparator_family_is_refused(base, choice):
    # The a = -M member: the comparator family's QftChoice applies to it too.
    assert refused(hybrid(base, submitted_full_run=design(comparator=choice))) == (
        f"{BIND}an approximate target on the comparator family would approximate the a = -M member, which is exact only")


@pytest.mark.parametrize("slot,family,choice", [("t2", "data", CAT_E), ("t1", "work", RS_A), ("wide", "comparator", CAT_E)])
def test_stacking_within_one_family_is_refused(base, slot, family, choice):
    doc = hybrid(base, submitted_hybrid_approx_ct={"schema": "forshor.hybrid-approx-ct/v2", slot: {"cut": "truncated", "t": 85}},
                 submitted_full_run=design(**{family: choice}))
    assert refused(doc) == (f"{BIND}the `{family}` family carries a cutoff ({slot}) and a {choice['backend']}/"
                            f"{choice['target']} QFT choice: two constructions of the same transforms")


@pytest.mark.parametrize("selection", [{"schema": "forshor.full-run-selection/v1", "profile": "quotient-exact"},
                                       {"schema": "forshor.full-run-selection/v1", "profile": "split-step4-kicks"}])
def test_a_profile_is_refused_with_the_hybrid(base, selection):
    assert refused(hybrid(base, submitted_full_run=selection)) == (
        f"{BIND}the hybrid takes no qualified full-run profile (`{selection['profile']}` sets a multiplier topology or a "
        "phase step); declare a design body on the reference topology")


@pytest.mark.parametrize("families", [{"scratch": RS_E}, {"exponent": RS_E, "data": RS_E}])
def test_a_family_the_hybrid_does_not_have_is_refused(base, families):
    assert refused(hybrid(base, submitted_full_run=design(**families))) == (
        f"{BIND}the hybrid design names the families {sorted(set(families) - {'data', 'work', 'comparator'})}, and it "
        "takes only ['data', 'work', 'comparator'] (it has no scratch register, and the exponent register is replaced by "
        "the readout)")


@pytest.mark.parametrize("choice", [{"backend": "catalytic"}, {"backend": "ross_selinger", "target": "approximate"},
                                    {"backend": "kick", "target": "exact"}])
def test_a_malformed_family_choice_is_refused(base, choice):
    assert refused(hybrid(base, submitted_full_run=design(comparator=choice))) == (
        f"{BIND}the design's `comparator` family is not a QFT choice ForShor prints: {choice!r}")


@pytest.mark.parametrize("selection", [{"schema": "forshor.full-run-selection/v1", "design": {"qft": {"data": RS_E}}},
                                       {"schema": "forshor.full-run-selection/v1",
                                        "design": {"schema": "forshor.design-local/v1", "qft": {}, "modmul": "x"}}])
def test_a_body_that_is_not_qft_families_only_is_refused(base, selection):
    assert refused(hybrid(base, submitted_full_run=selection)) == (
        f"{BIND}submitted_full_run does not carry a forshor.design-local/v1 body with QFT families only: {selection!r}")


# ---- the hand-over to the overlay

def test_the_binding_hands_the_selection_to_the_overlay(base, monkeypatch):
    # Fails if `bind_comparator` calls the overlay with anything but the documented keyword arguments, or passes the
    # submitted source as text.
    seen = {}
    stub = types.ModuleType("export_v2.comparator_overlay")
    stub.VERIFIER_PIN = "pin"
    stub.bind_compiled_hybrid = lambda policy, printed, **kw: seen.update(policy=policy, printed=printed, **kw) or "evidence"
    monkeypatch.setitem(sys.modules, "export_v2.comparator_overlay", stub)
    import export_v2
    monkeypatch.setattr(export_v2, "comparator_overlay", stub, raising=False)
    doc = hybrid(base, submitted_full_run=design(comparator=CAT_E), submitted_scaled_catalytic_route="B-Y")
    assert intake_v2.bind_comparator("P", doc, "source") == "evidence"
    assert seen == {"policy": "P", "printed": doc, "verifier_pin": "pin", "lean_source": b"source",
                    "selection": intake_v2.compiled_comparator(doc)}


def test_an_overlay_refusal_is_a_forshor_refusal(base, monkeypatch):
    stub = types.ModuleType("export_v2.comparator_overlay")
    stub.VERIFIER_PIN = "pin"

    def refuse(*_a, **_k):
        raise ValueError("census differs")
    stub.bind_compiled_hybrid = refuse
    monkeypatch.setitem(sys.modules, "export_v2.comparator_overlay", stub)
    import export_v2
    monkeypatch.setattr(export_v2, "comparator_overlay", stub, raising=False)
    with pytest.raises(intake_v2.Refused, match="^forshor: census differs$"):
        intake_v2.bind_comparator("P", hybrid(base), "source")


def test_without_the_overlay_the_binding_refuses(base, monkeypatch):
    # This checkout has no `comparator_overlay` (the overlay module adds it): the binding must refuse, never price as the scratch comparator.
    import export_v2
    monkeypatch.setitem(sys.modules, "export_v2.comparator_overlay", None)
    monkeypatch.delattr(export_v2, "comparator_overlay", raising=False)
    with pytest.raises(intake_v2.Refused) as caught:
        intake_v2.bind_comparator("P", hybrid(base), "source")
    assert caught.value.reason == f"{BIND}this checkout has no comparator overlay"


# ---- the pack's gates still refuse a route on presence; the intake binds it to the source

@pytest.mark.parametrize("value", ["B-Y", "A"])
def test_a_compiled_route_is_refused_on_presence_on_every_gate(base, value):
    # Fails if any export gate lets a route-bearing document through to be priced as the default.
    document = {**base, "submitted_scaled_catalytic_route": value}
    expected = f"{policy_options.COMPARATOR_ROUTE} (the export carries submitted_scaled_catalytic_route)"
    for gate in (policy_options.check_coherent_export, policy_options.check_no_full_run_export,
                 policy_options.check_measured_full_run_export, policy_options.check_no_comparator_export):
        with pytest.raises(ValueError) as caught:
            gate(document)
        assert str(caught.value) == expected, gate.__name__
    with pytest.raises(intake_v2.Refused) as caught:
        intake_v2.check_comparator_binding(document, False)
    assert caught.value.reason == (f"{intake_v2.COMPARATOR_BINDING_MISMATCH}: the export carries "
                                   "submitted_scaled_catalytic_route and the file declares no HRS-PP-hybrid comparator")


@pytest.mark.parametrize("key", ["submittedScaledCatalyticRoute", "submitted_scaled_catalytic_route"])
def test_table_json_cannot_select_the_route(key):
    with pytest.raises(ValueError, match="table policy JSON cannot select circuit design options"):
        policy_options.check_table_options({"bands": [], key: "B-Y"})


@pytest.mark.parametrize("body", ["def submittedScaledCatalyticRoute : Shor.ScaledCatalyticRoute := .leafY",
                                  "def submittedHybridApproxCT : Shor.HybridApproxCT := { wide := some 40 }"])
def test_the_source_refusal_comes_before_any_build(body, tmp_path, monkeypatch):
    # Fails if `policy_from_lean` builds a route or cutoff declared WITHOUT the hybrid before refusing it.
    text = ("import ForShor.ShorVerification.Framework.Policy\nimport ForShor.ShorVerification.Framework.ComparatorChoice\n"
            f"namespace PolicySubmission\n{body}\ndef points := #[1, 2, 3]\nend PolicySubmission\n")
    monkeypatch.setattr(intake_v2, "forshor_build", lambda *a, **k: pytest.fail("built a refused source"))
    for route in ({}, {"qualify_readout": True}, {"qualify_primitive": True}):
        with pytest.raises(intake_v2.Refused, match="^format: submittedComparator is not accepted as written: line 4"):
            intake_v2.policy_from_lean(None, text, Path("/nonexistent"), tmp_path, **route)


def test_the_explicit_defaults_take_the_omitting_files_path(tmp_path, monkeypatch):
    seen = []
    monkeypatch.setattr(intake_v2, "forshor_build", lambda tree, text, workdir, timeout=7200, kind="pp", **kw:
                        seen.append(kind) or (_ for _ in ()).throw(intake_v2.Refused("forshor", "stub")))
    defaults = ("def submittedComparator : Shor.ComparatorChoice := .scratch\n"
                "def submittedHybridApproxCT : Shor.HybridApproxCT := {}\n"
                "def submittedScaledCatalyticRoute : Shor.ScaledCatalyticRoute := .inPlaceMultiply\n")
    for body in ("", defaults):
        text = ("import ForShor.ShorVerification.Framework.Policy\nimport ForShor.ShorVerification.Framework.ComparatorChoice\n"
                f"namespace PolicySubmission\n{body}def points := #[1, 2, 3]\nend PolicySubmission\n")
        with pytest.raises(intake_v2.Refused, match="^forshor: stub$"):
            intake_v2.policy_from_lean(None, text, Path("/nonexistent"), tmp_path)
    assert seen == ["pp", "pp"]


# ---- the verifier route binds and records the hybrid; the publisher refuses to publish it, by name

def test_the_verifier_route_records_the_bound_hybrid(base, tmp_path, monkeypatch):
    # Fails if `_verify_submission` stops calling `bind_comparator` on a hybrid export, or does not record its evidence.
    import export_v2.evidence
    doc = hybrid(base, readout="coherent", schema="forshor.policy-submission/v1")
    monkeypatch.setattr(intake_v2, "policy_from_lean", lambda eng, text, tree, wd, **kw: (intake_v2.policy_from_document(eng, base).to_json(), doc))
    monkeypatch.setattr(intake_v2, "bind_comparator", lambda P, printed, source: types.SimpleNamespace(evidence={"verdict": "A0", "seen": printed is doc}))
    # The stand-in binding has no census to price: the 1e-2 pool check is tested on real bindings (test_hybrid_publication).
    monkeypatch.setattr(intake_v2, "check_hybrid_pool", lambda *a: None)
    # The record rules on the document without the hybrid's keys (its export gate refuses them on presence): fails if
    # the coherent hybrid's full document reaches `forshor_record` (found by an end-to-end run).
    monkeypatch.setattr(intake_v2, "forshor_record", lambda eng, P, d, pin: {"stub": not any(k in d for k in intake_v2.HYBRID_EXPORT_KEYS)})
    monkeypatch.setattr(export_v2.evidence, "stomirror_from_envelope", lambda *a: ({"ok": True}, None))
    out = intake_v2.verify_submission(None, lean_policy="namespace PolicySubmission\nend PolicySubmission\n", login="t",
                                      tree=tmp_path, workdir=tmp_path / "w", forshor_tree=tmp_path, qualify_readout=True,
                                      run_mirror_fn=lambda *a, **k: {"record": {}}, log=lambda s: None)
    assert out["localComparatorQualification"] == {"comparator": "HRS-PP-hybrid", "evidence": {"verdict": "A0", "seen": True}}
    assert out["localReadoutQualification"] == {"mode": "coherent", "evidence": None}
    assert out["forshor"] == {"stub": True}


def test_a_hybrid_receipt_without_its_qualification_is_not_published(base, tmp_path):
    # Hybrid publication replaced the earlier blanket refusal (the contract now has a hybrid panel; `export_v2/pytests/test_hybrid_publication.py`
    # publishes one). Fails if a receipt that carries hybrid keys, or an empty qualification, without the readout
    # route's hybrid evidence reaches pricing for publication.
    want = ("format", f"{intake_v2.COMPARATOR_PUBLICATION_REFUSAL}: {intake_v2.COMPARATOR_RECEIPT_UNQUALIFIED}")
    for v in ({"printed": hybrid(base)}, {"printed": base, "localComparatorQualification": {}},
              {"printed": hybrid(base), "localComparatorQualification": {"comparator": "HRS-PP-hybrid", "evidence": None}}):
        with pytest.raises(intake_v2.Refused) as caught:
            intake_v2.publish_verification(v, login="t", pull=1, url="http://x", token="t", workdir=tmp_path, qualified_in_run=True)
        assert (caught.value.stage, caught.value.reason) == want


# ---- a failed build that names several Lean causes keeps every cause's line

THREE_CAUSES_LOG = EVAL / "export_v2" / "pytests" / "data" / "three_causes_forshor.log.gz"
#: sha256 of the reason recorded for this build under the old cut.
THREE_CAUSES_RECORDED_REASON_SHA256 = "4bcb38b0151afa725be57adfae2677993369957c28c0a2ed2b4559d42e41b367"


def _old_cut(text):
    errors = [line for line in text.splitlines() if "error" in line.lower()]
    return ("\n".join(errors[:6]) or text[-500:])[:900]


def test_a_three_cause_build_failure_keeps_every_cause():
    # Fails if `lean_build_errors` cuts inside a cause again (the old six-line / 900-character cut ended inside the
    # third `Shor.OptIn` message of the recorded build, and would have hidden a fourth).
    import gzip
    import hashlib
    text = gzip.decompress(THREE_CAUSES_LOG.read_bytes()).decode()
    old = intake_v2.BUILD_FAILED + _old_cut(text)
    assert hashlib.sha256(old.encode()).hexdigest() == THREE_CAUSES_RECORDED_REASON_SHA256   # the fixture is the recorded build
    causes = intake_v2.lean_causes([line for line in text.splitlines() if "error" in line.lower()])
    assert [c.split(": ", 2)[1].rsplit(":", 2)[1] for c in causes] == ["358", "368", "393"]
    assert sum(c in old for c in causes) == 2                                          # the old cut lost the third
    new = intake_v2.BUILD_FAILED + intake_v2.lean_build_errors(text)
    assert all(c in new.split("\n") or new.startswith(intake_v2.BUILD_FAILED + c) for c in causes)
    assert len(new) <= intake_v2.MULTI_CAUSE_CHARS and new.startswith(intake_v2.BUILD_FAILED + causes[0] + "\n" + causes[1])


def test_a_build_failure_with_one_cause_reads_byte_for_byte_as_before():
    # Fails if the new cut changes any single-cause refusal: one cause with its audit line and `build failed`, one cause
    # longer than 900 characters, and a log that names no error at all.
    import gzip
    text = gzip.decompress(THREE_CAUSES_LOG.read_bytes()).decode()
    lines = text.splitlines()
    first = next(i for i, l in enumerate(lines) if l.startswith("error:"))
    one = "\n".join(l for i, l in enumerate(lines) if not (l.startswith("error:") and i != first
                                                           and "is not kernel-checked" not in l and "build failed" not in l))
    long = "info: building\nerror: X.lean:1:1: " + "a very long cause " * 80 + "\nerror: build failed\n"
    for log in (one, long, "no error words at all\n" * 60, ""):
        assert intake_v2.lean_build_errors(log) == _old_cut(log)
    assert len(intake_v2.lean_causes(one.splitlines())) == 1


# ---- the flag-carry Step 3: the hybrid's Step 3, `submitted_hybrid_step3` (ForShor prints "flag_carry" only)

def test_the_flag_carry_step3_is_bound(base):
    # Fails if the flag-carry selection is dropped on the way to the overlay, or stamped on a default binding.
    assert intake_v2.compiled_comparator(hybrid(base, submitted_hybrid_step3="flag_carry"))["step3"] == "flag_carry"
    assert "step3" not in intake_v2.compiled_comparator(hybrid(base))


@pytest.mark.parametrize("value", ["borrowed_helper", "flagCarry", None, 1])
def test_a_step3_value_forshor_does_not_print_is_refused(base, value):
    # Fails if a printed default or a misspelling is read as a selection.
    doc = {**hybrid(base), "submitted_hybrid_step3": value}
    assert refused(doc) == (f"{BIND}submitted_hybrid_step3 is {value!r}; ForShor prints 'flag_carry' only (the hybrid's "
                            "Step 3 as built prints no key)")


def test_the_step3_key_without_the_comparator_is_refused(base):
    # Fails if the flag-carry key is silently ignored on the scratch comparator.
    assert refused({**base, "submitted_hybrid_step3": "flag_carry"}) == (
        f"{BIND}the export carries submitted_hybrid_step3 without submitted_comparator; they are printed only with the "
        "HRS-PP-hybrid comparator")


def test_the_step3_key_is_a_hybrid_export_key(base):
    # Fails if the ordinary gates see the hybrid's Step 3 key, or the binding check misses it without the hybrid.
    assert "submitted_hybrid_step3" in intake_v2.HYBRID_EXPORT_KEYS
    assert "submitted_hybrid_step3" not in intake_v2.without_comparator(hybrid(base, submitted_hybrid_step3="flag_carry"))
    with pytest.raises(intake_v2.Refused):
        intake_v2.check_comparator_binding({**base, "submitted_hybrid_step3": "flag_carry"}, False)
    assert "submitted_hybrid_step3" in policy_options.COMPARATOR_KEYS
    assert {"submittedHybridStep3", "submitted_hybrid_step3"} <= policy_options.DESIGN_KEYS
