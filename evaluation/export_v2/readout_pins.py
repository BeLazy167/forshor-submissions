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
     `submission-results` under that pair, so no other receipt can claim the earlier pair;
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
#: sha256 of `canonical_json` of every measured readout evidence object archived under a recorded pair
#: (`origin/submission-results` 9904f4a, `results/policy-submissions/<head>/verification.json`; 9 heads, 8 objects:
#: 0082340d98c6 and 5fd97dc2a202 carry the same source and document). Append-only.
RECORDED_READOUT_EVIDENCE = frozenset({
    "45d5d241b8e3d8f207fde310b34b3b2d6eb538056e6f605864cd506417096568",  # 0082340d98c6, 5fd97dc2a202
    "5fcea3e451e737ec9e8eda0bcd6dca1195fe6378f0c3471ef67700806da21910",  # 5ffcee408e77
    "758da98d81c35c7d37bf3213d50a6cfad97d1a5692edc9838a9f040607656719",  # b3438c236c9f
    "8af52c0b89355c391be21b9c147200fc0783645627100ad086845ab1f7acd3e6",  # f00353fd7fa1
    "9aacec34df8f855fcc16ed48c1ee282abf440c2f828546135507ff04ed86d6e8",  # 7ad16dbe4eaf
    "b4bdc9fcf2536d806f14a63d0b1225d91d763088b37fe5a155aa50c9cd5a7be8",  # ae4764955c89
    "c83c056a9195fbb262ea687c4c1a8f067ec4118585e5f894852390e26e631a1f",  # 478d40b1e174
    "d75e19ad0adbdd0952186a2995e957b1c01ef4f88d5042462d4a801d209db8e8",  # fa406b341212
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
