"""Publish a tree submission: the request `intake_v2.publish_verification` sends for a tree's verification record.

A tree is published and ranked as a band policy is: one row per board and delta, priced from the same views and mapped by
the same `mapping.panel_of` / `mapping.row_of`, so its rows sort with every other row on T, Q and Q x T. What differs is
where the numbers come from (`export_v2.tree_view`, the tree's own recursion on the engine's primitives) and the panel's
`tree`, which the site draws instead of the band ladder.

Nothing in the record is trusted. Before anything is priced this module re-checks it (`check_record`): the printed raw is
the digest's; the Python mirror and the board rules hold; the bands carry accepted policy-check evidence for this
epoch's model (`verification.stoMirror`, the evidence every submission row carries); and the PhaseProduct board's Q,
which the row presents as kernel-checked, is the one the record's proof module states. A record that claims a proved Q
without its proof module, or whose module states another number, is refused by name.

Qubits: on the PhaseProduct board the ranked Q is 2n + e, kernel-checked for the submission (`TreePolicyQubits`); on
the full board it is the evaluated order-finding peak, labelled as evaluated (`tree_view.FULL_QUBITS_LABEL`).
"""
from __future__ import annotations

import hashlib
import json
from typing import Any, Callable, Dict, List, Optional

from . import VERIFICATION_SCHEMA, board as boards, lean_modules, mirror
from .verify import digest_of

N = 2048
BOARDS = ("pp", "full")
PROOF_REFUSAL = "a tree's PhaseProduct-board Q is ranked as kernel-checked only with its proof module"
WIDTHS_REFUSAL = "a tree is priced at the widths the kernel proved for its calls, and this record has no such proof"
FULL_PROOF_REFUSAL = ("a tree's full-board Q is ranked as kernel-checked only with the module that proves it for the "
                      "balanced circuit the board prices")


class TreeRefused(ValueError):
    def __init__(self, stage: str, detail: str):
        super().__init__(f"{stage}: {detail}")
        self.stage, self.detail = stage, detail


def policy_json_of(raw: dict) -> Dict[str, Any]:
    """The bands of a tree as a policy document (the policy check's input; `intake_v2.normalise`d)."""
    from export_v2 import tree_overlay
    from intake_v2 import normalise
    return normalise(tree_overlay.policy_of(raw).to_json())


def check_record(v: Dict[str, Any], *, model: Dict[str, Any], store) -> Dict[str, Any]:
    """Re-derive what a tree's verification record claims, or raise `TreeRefused`. Returns
    `{"raw", "policy", "mirror", "proof"}`: the printed submission, the bands' policy document, their policy-check evidence
    and the PhaseProduct board's proof record."""
    from export_v2 import tree_overlay

    def need(condition, stage, detail):
        if not condition:
            raise TreeRefused(stage, detail)

    need(isinstance(v, dict) and v.get("schema") == VERIFICATION_SCHEMA and v.get("route") == "tree", "format",
         "not a tree verification record")
    need(v.get("status") == "success", "format", f"the record's verdict is {v.get('status')!r}, not success")
    need(v.get("board") == "pp", "format", "a tree is published from its PhaseProduct-board record, which carries the "
                                           "kernel-checked qubit count")
    printed = v.get("printed")
    need(isinstance(printed, dict) and isinstance(printed.get("raw"), dict), "format", "the record has no printed tree")
    raw = printed["raw"]
    need(digest_of(raw) == v.get("digest"), "format", "the record's printed tree does not match its digest")
    checked = mirror.check_raw(raw)
    need(checked["admissible"], "mirror", f"the Python mirror refuses the printed tree: {checked.get('problems')}")
    try:
        boards.check(raw, "pp")
    except boards.BoardRefused as refusal:
        raise TreeRefused("board", str(refusal)) from None
    policy = policy_json_of(raw)
    need(v.get("policy") == policy, "format", "the record's bands are not the printed tree's")
    evidence, why = store.stomirror(policy, model, "pp")
    need(evidence is not None, "mirror", f"the bands carry no accepted policy-check evidence for this epoch: {why}")
    proof = v.get("qubitsProof")
    priced = tree_overlay.price_pp(raw, N, [0.01])
    extra = priced["qubits"] - 2 * N
    need(isinstance(proof, dict) and (v.get("claim") or {}).get("qubitsProved") is True, "qubits", PROOF_REFUSAL)
    need(proof.get("n") == N and proof.get("extra") == extra and proof.get("qubits") == priced["qubits"]
         and proof.get("source") == lean_modules.qubits_source(N, extra)
         and proof.get("theorem") == f"{lean_modules.QUBITS_NAMESPACE}.qubits", "qubits",
         f"{PROOF_REFUSAL}: the record's module does not state Q = 2n + e = {priced['qubits']} at n = {N}")
    axioms = v.get("axioms") or {}
    need(all(name in axioms for name in lean_modules.QUBIT_OBLIGATIONS), "qubits",
         f"{PROOF_REFUSAL}: the record has no axiom report for {list(lean_modules.QUBIT_OBLIGATIONS)}")
    widths = v.get("widthsProof")
    code = tree_overlay.width_code(raw, N)
    source = lean_modules.widths_source(N, code)
    need(isinstance(widths, dict) and widths.get("code") == code and widths.get("source") == source
         and widths.get("sha256") == hashlib.sha256(source.encode("utf-8")).hexdigest() and widths.get("n") == N
         and widths.get("theorem") == f"{lean_modules.WIDTHS_NAMESPACE}.widths"
         and all(name in axioms for name in lean_modules.WIDTH_OBLIGATIONS), "widths", WIDTHS_REFUSAL)
    kernel = evidence.get("kernel")
    need(kernel is None or kernel.get("widthsModuleSha256") == widths["sha256"], "widths",
         f"{WIDTHS_REFUSAL}: the palette's kernel record names another widths module")
    full = v.get("fullQubitsProof")
    extras = tree_overlay.full_peak_extras(raw)
    need(len(set(extras.values())) == 1, "full-qubits",
         f"{FULL_PROOF_REFUSAL}: the peak extra differs between the exponent widths ({extras})")
    full_extra = next(iter(extras.values()))
    full_source = lean_modules.full_qubits_source(full_extra)
    need(isinstance(full, dict) and full.get("extra") == full_extra and full.get("source") == full_source
         and full.get("sha256") == hashlib.sha256(full_source.encode("utf-8")).hexdigest()
         and full.get("theorem") == f"{lean_modules.FULL_QUBITS_NAMESPACE}.fullQubits"
         and all(name in axioms for name in lean_modules.FULL_QUBIT_OBLIGATIONS), "full-qubits",
         f"{FULL_PROOF_REFUSAL}: the record's module does not state xW + 8795 + {full_extra}")
    return {"raw": raw, "policy": policy, "mirror": evidence, "proof": proof, "widths": widths, "fullQubits": full}


def selections_of(printed: Dict[str, Any]) -> Dict[str, Any]:
    """The full board's selections from the printed tree document, by the converters a policy document's go through:
    the readout, the full-run design (`intake_v2.compiled_full_run`), the approximate-QFT driver (`intake_v2.compiled_aqft`:
    priced on the reference multiplication at every delta, `aqft`; on the hybrid its cuts, `aqftHybrid`, the archive's key)
    and the hybrid comparator's census (`hybrid_census.bind_tree_hybrid`). Returns `price_views`-style keywords for
    `pricing.full_hooks`."""
    from intake_v2 import COMPARATOR_KEY, compiled_aqft, compiled_full_run, fallback_rotations

    measured = printed.get("submitted_readout") == "semiclassical"
    hybrid = COMPARATOR_KEY in printed
    selection, design = (None, None)
    if not hybrid and "submitted_full_run" in printed:
        selection, design = compiled_full_run(printed, measured=measured)
    rotations = fallback_rotations(printed, hybrid=hybrid)[1] if "submitted_full_run" in printed else {}
    aqft = compiled_aqft(printed)
    return {"measured": measured, "design": design, "selection": selection, "hybrid": hybrid,
            "fallback": rotations or None, "aqft": None if hybrid else aqft, "aqftHybrid": aqft if hybrid else None}


def build_tree_request(v: Dict[str, Any], checked: Dict[str, Any], *, model, head_sha: str, pull_number: int,
                       github_login: str, run_id: str, submitted_at: str, evaluated_at: str, archive_commit: str,
                       accepted_ids: List[str], number: int, evaluation_key: str, base_generation: str,
                       readout: Optional[Dict[str, Any]] = None, hybrid=None,
                       log: Callable[[str], None] = lambda s: None) -> Dict[str, Any]:
    """The `forshor.publish/v2` request of a checked tree record, in `request._build_request`'s shape: every board and
    delta priced from `tree_view`, mapped by `mapping`, with the panel's `tree`."""
    from export_v2 import mapping, pp_provider, tree_view
    from export_v2.canon import epoch_of, policy_digest
    from export_v2.request import SUBMISSIONS_REPO, archive_aqft_of, archive_comparator_of

    raw, policy = checked["raw"], checked["policy"]
    sel = selections_of(v["printed"])
    if sel["measured"] != (readout is not None):
        raise TreeRefused("readout", "a semiclassical tree is published with its readout evidence, a coherent one without")
    verification = {"stoMirror": checked["mirror"], "forshorPolicy": None, **({"readout": readout} if readout else {})}
    epoch = epoch_of(model)
    pr_url = f"https://github.com/{SUBMISSIONS_REPO}/pull/{pull_number}"
    pp = pp_provider.TreeProvider(raw)
    priced = []
    for delta in mapping.DELTA_KEYS:
        value = mapping.DELTA_VALUES[delta]
        hooks = {"measured": sel["measured"]}
        if sel["design"] and delta == mapping.DESIGN_DELTA:
            hooks["design"] = sel["design"]
        if sel["fallback"] and delta == mapping.DESIGN_DELTA:
            hooks["fallback"] = sel["fallback"]
        if hybrid is not None:
            hooks["hybrid"] = hybrid
        if sel["aqft"] is not None:
            hooks["aqft"] = sel["aqft"]
        views = {"pp": tree_view.pp_view(raw, N, value, f"Submission {head_sha[:12]}"),
                 "full": tree_view.full_view(pp, N, value, delta, f"Submission {head_sha[:12]}, full order finding, "
                                                                  f"n = {N}", **hooks)}
        for board in BOARDS:
            log(f"priced tree {board} {delta}")
            detail = mapping.panel_path(epoch, head_sha, board, delta)
            panel = tree_view.tree_panel(views[board], raw, board=board, epoch=epoch, row_id=head_sha, delta=delta,
                                         verification=verification)
            panel["tree"]["widthsProof"] = {"theorem": checked["widths"]["theorem"],
                                            "moduleSha256": checked["widths"]["sha256"]}
            if board == "full":
                panel["tree"]["fullQubitsProof"] = {"theorem": checked["fullQubits"]["theorem"],
                                                    "moduleSha256": checked["fullQubits"]["sha256"],
                                                    "extra": checked["fullQubits"]["extra"]}
            row = mapping.row_of(panel, origin="submission", name=f"{github_login}_sub{number}", created_at=submitted_at,
                                 pull_request_url=pr_url, submission_id=head_sha, detail=detail)
            priced.append({"board": board, "delta": delta, "row": row, "panel": json.loads(json.dumps(panel))})
    comparator = archive_comparator_of(priced)
    aqft = archive_aqft_of(priced, sel["aqftHybrid"])
    return {
        "schema": "forshor.publish/v2", "evaluationKey": evaluation_key, "baseGeneration": base_generation,
        "evaluation": {"repository": SUBMISSIONS_REPO, "headSha": head_sha, "archiveCommit": archive_commit, "runId": run_id,
                       "githubLogin": github_login, "pullRequestUrl": pr_url, "evaluatedAt": evaluated_at,
                       "submittedAt": submitted_at},
        "archive": {"policyId": head_sha, "runId": run_id, "pullRequestNumber": str(pull_number), "acceptedIds": accepted_ids,
                    **({"comparator": comparator} if comparator is not None else {}),
                    **({"aqft": aqft} if aqft is not None else {})},
        "model": model,
        "submission": {"id": head_sha, "pullRequestUrl": pr_url, "submittedAt": submitted_at,
                       "contributors": [{"githubLogin": github_login, "role": "submitter", "evidenceUrl": pr_url}],
                       "policyDigest": policy_digest(policy), "boards": list(BOARDS), "verification": verification},
        "priced": priced,
    }
