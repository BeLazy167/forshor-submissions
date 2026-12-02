"""The readout verifier pin, and the one earlier pin whose recorded evidence stays valid.

`readout_overlay.VERIFIER_PIN` is the checkout a NEW measured verification compiles in, and `rule_fingerprint()` (the
sha256 of `readout_overlay.py`) is the `ruleSha256` that evidence carries. Moving the pin moves both, and every measured
receipt archived before the move names the earlier pair. Those receipts are already verified and published, so the
publisher must keep accepting them as STORED evidence -- and must never accept the earlier pair for a new verification.

THE RULE (`recorded-readout-evidence-v1`): a measured readout evidence object is admitted when it equals the evidence
re-derived HERE at the current pin (the ordinary case), or when ALL of these hold:

  1. its (verifierPin, ruleSha256) is a pair in `RECORDED_READOUT_PAIRS` (an unknown pair is refused, exactly as before);
  2. it is offered as stored evidence -- a receipt the publisher did not just produce (`stored=True`); a verification
     made in this run names the current pair or is refused;
  3. its canonical sha256 is in `RECORDED_READOUT_EVIDENCE`: one of the measured evidence objects archived on
     `submission-results` under that pair up to `RECORDED_SNAPSHOT` (a closed list, read offline), so no other receipt
     can claim the earlier pair;
  4. with its pair replaced by the current one it equals the re-derived evidence, field for field: same compiled
     document, same policy, same source, same rule -- only the pin label differs.

The stored evidence is then returned unchanged, so a stored receipt is priced and published with the pair it was
recorded under, byte for byte as before the move. Nothing else is relaxed: every other gate runs as for a new receipt.

This module is not `readout_overlay.py` on purpose: editing that file rotates the published `ruleSha256`.
"""
from __future__ import annotations

from hashlib import sha256
from typing import Any, Dict, Optional, Tuple

from . import readout_overlay
from .canon import canonical_json

RULE = "recorded-readout-evidence-v1"
#: The pairs measured evidence was recorded under before the current pin, with what recorded them.
RECORDED_READOUT_PAIRS: Dict[Tuple[str, str], str] = {
    ("3a2b878c7e6194e182e10ad9bc06dec90e027a06",
     "892db5df3fba435e93509499862f804dc95d65faaa21aace116775f735f70903"):
        "the operational pin before the comparator integration (ForShor 3a2b878); the measured receipts archived on submission-results",
}
#: The `submission-results` commit the ledger below was read from (every measured receipt archived up to and including
#: it). A receipt archived under a recorded pair after this snapshot is refused (`RECORDED_ONLY`) until it is appended.
RECORDED_SNAPSHOT = "86b6457a6274ba67531492d9780055baab93140c"
#: sha256 of `canonical_json` of every measured readout evidence object archived under a recorded pair
#: (`origin/submission-results`, `results/policy-submissions/<head>/verification.json`). Append-only, one block per
#: snapshot read.
RECORDED_READOUT_EVIDENCE = frozenset({
    # 9904f4a: 9 heads, 8 objects (0082340d98c6 and 5fd97dc2a202 carry the same source and document)
    "45d5d241b8e3d8f207fde310b34b3b2d6eb538056e6f605864cd506417096568",  # 0082340d98c6, 5fd97dc2a202
    "5fcea3e451e737ec9e8eda0bcd6dca1195fe6378f0c3471ef67700806da21910",  # 5ffcee408e77
    "758da98d81c35c7d37bf3213d50a6cfad97d1a5692edc9838a9f040607656719",  # b3438c236c9f
    "8af52c0b89355c391be21b9c147200fc0783645627100ad086845ab1f7acd3e6",  # f00353fd7fa1
    "9aacec34df8f855fcc16ed48c1ee282abf440c2f828546135507ff04ed86d6e8",  # 7ad16dbe4eaf
    "b4bdc9fcf2536d806f14a63d0b1225d91d763088b37fe5a155aa50c9cd5a7be8",  # ae4764955c89
    "c83c056a9195fbb262ea687c4c1a8f067ec4118585e5f894852390e26e631a1f",  # 478d40b1e174
    "d75e19ad0adbdd0952186a2995e957b1c01ef4f88d5042462d4a801d209db8e8",  # fa406b341212
    # 9904f4a..86b6457 (PRs #163-#181): 12 heads, 12 objects
    "1f260c1506167088265915b3cff11c4c67dbdeb9fc1582d748d976dd67f674ac",  # c479c1f7db79
    "e9b3e46bde5d34c317ecc9f55c784fbe93efe0a868cbe0a6d519307b0cda42dc",  # 5e80c115160c
    "ec72a10cd8bb513d09739f42a0935fee42928e65eef5a53a3c706f83610eb95b",  # 150b4f2a2ad9
    "9d3d3601f894b76a42aae0a029ce876b37aa0b3af7a4d99a5f7877f978414724",  # d19275a105b5
    "ad760822e2041129cfe5830b93b6f7f1608ed5dfe820484e8ab33b0b94133a47",  # db8bddb0dbb9
    "e9536dd9f8e84fbceef3b9d44bdc345d6ce48667735e9e15825f56b406773c67",  # 7ddd6d07de6e
    "a4b80b4f65ad29fc73e2b83299a3a5db4ea3e5265910cecb618cefbc3bf12178",  # 3e7e0da94aa2
    "8e068c3abae4092c59354f9faf024eb6a2196c770c5c4a6f2d548ca0476480c4",  # c08f4080a718
    "2f773c949d47743fbfb8a1a9bf5ca2aa777449a40c8bbebe54661cb9cdf841ad",  # 7c66de5758a6
    "600e1a2441582c0208c7b08d139baf5a153af35f145e5190e504a1e0844a96f9",  # f9addc6ff541
    "47ff02100be515174f1180ec3621a7c6321c3edc3f8711d270c63e5db12d5af9",  # b008b4bbaad0
    "1913b245fcbb4665c1a2dab79d5995cb7a4882e2a6224d5e7135d92da6dcf6c1",  # 0e578e269f75
})
#: The refusal for evidence that binds neither the current verifier nor a recorded one (the standing message).
NOT_BOUND = "the qualified readout evidence does not bind this source and this verifier"
#: The refusal for the recorded pair offered by a verification made now, or by evidence that was never archived.
RECORDED_ONLY = ("the qualified readout evidence names a recorded earlier verifier pin, which is accepted only for a "
                 "measured receipt archived under it, never for a new verification")


def current_pair() -> Tuple[str, str]:
    return readout_overlay.VERIFIER_PIN, readout_overlay.rule_fingerprint()


def pair_of(evidence: Any) -> Optional[Tuple[Any, Any]]:
    return (evidence.get("verifierPin"), evidence.get("ruleSha256")) if isinstance(evidence, dict) else None


def is_recorded(evidence: Any) -> bool:
    """Whether `evidence` names a recorded earlier pair (not whether it is admitted: see `admit`)."""
    return pair_of(evidence) in RECORDED_READOUT_PAIRS


#: The QFT design rule and the composed readout rule, each with the rule-file sha256, as every receipt recorded under a
#: recorded pair was published with them. The catalytic phase-product step moved both labels and both files' bytes, and
#: no number: a stored receipt republishes with these original values, a freshly priced design carries the current ones.
RECORDED_DESIGN_RULES: Dict[str, Tuple[str, str]] = {
    "qft": ("qft-design-axis-v4", "bd0a5b1fbccf408f16a388389ae7928d6201de69a6d46d40eed38af2dd29f465"),
    "composed": ("readout-qft-compose-v3", "1ade694346e2954fdecc22bc552d7886f14a97644f14750b368759a17e71f879"),
}
#: Why a stored receipt's view cannot be given its recorded design labels.
NOT_RECORDED_DESIGN = ("a stored receipt recorded under an earlier verifier pin cannot carry a catalytic phase-product step: "
                       "no publisher before the step priced one")


def as_recorded_design(views: Any) -> Any:
    """`views` (a stored receipt's priced views) with the design rule labels it was published under.

    Exactly four values are mapped back: the current QFT design and composed readout rule ids and their rule-file sha256
    (`RECORDED_DESIGN_RULES`). Everything else, every number included, is untouched; the views are priced by the current
    rules, which price a design without phase-product steps exactly as the recorded ones did. A view that carries
    phase-product steps is refused (`NOT_RECORDED_DESIGN`) rather than relabelled."""
    from . import qft_overlay, readout_qft_overlay
    back = {qft_overlay.RULE: RECORDED_DESIGN_RULES["qft"][0],
            qft_overlay.rule_fingerprint(): RECORDED_DESIGN_RULES["qft"][1],
            readout_qft_overlay.RULE: RECORDED_DESIGN_RULES["composed"][0],
            readout_qft_overlay.rule_fingerprint(): RECORDED_DESIGN_RULES["composed"][1]}

    def walk(o):
        if isinstance(o, dict):
            if o.get("phaseSteps"):
                raise ValueError(NOT_RECORDED_DESIGN)
            return {k: walk(v) for k, v in o.items()}
        if isinstance(o, list):
            return [walk(v) for v in o]
        return back.get(o, o) if isinstance(o, str) else o
    return walk(views)


def evidence_sha256(evidence: Dict[str, Any]) -> str:
    return sha256(canonical_json(evidence).encode()).hexdigest()


def admit(stored: Any, derived: Dict[str, Any], *, stored_evidence: bool) -> Dict[str, Any]:
    """`stored` if it is admitted against `derived` (the evidence `bind_compiled_readout` re-derived at the current pin)
    under the rule above; raises `ValueError` otherwise (`NOT_BOUND` or `RECORDED_ONLY`)."""
    if stored == derived:
        return stored
    if not is_recorded(stored) or pair_of(derived) != current_pair():
        raise ValueError(NOT_BOUND)
    if not stored_evidence or evidence_sha256(stored) not in RECORDED_READOUT_EVIDENCE:
        raise ValueError(RECORDED_ONLY)
    if {**stored, "verifierPin": derived["verifierPin"], "ruleSha256": derived["ruleSha256"]} != derived:
        raise ValueError(NOT_BOUND)
    return stored
