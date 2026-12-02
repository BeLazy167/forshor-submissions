"""Certified catalyst-preparation words for catalyticB2 on the PhaseProduct board. Runs in synthback's venv.

    python b2_prep_driver.py REQUEST.json OUT.json

REQUEST is `{"cases": {key: {"b": b, "budget": "p/q"}}}` (one per delta: the standalone board's uniform catalyst width
and its preparation budget, `primitive_overlay.uniform_b`). For each case the PhaseGradientState(b) preparation needs one
word per resolution k = 4..b: the phase P(tau) with tau = (2^k - 1) / 2^k on |+> (synthback `constructions.gradient`:
tau_j = -2^j / 2^b, bit weight j = b - k; the three coarsest bits are exact Z, S-dagger, T-dagger). Each word is
synthesised by synthback's Ross-Selinger (`synth.rs.rs_word`, pygridsynth 2.0.0) at the per-word share of the budget,
tol = budget / (b - 3), and VERIFIED from the exact ring representation in projective operator norm (`exact.certify`,
the metric `PhaseGradientPrep` certifies in): the preparation's error is at most (b - 3) tol = budget. The consumer
(`primitive_overlay._prep_t`) recounts the T and holds it under the engine's own allowance `catalyst_prep_T(b, budget)`.
"""
from __future__ import annotations

import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path

SCHEMA = "forshor.b2-catalyst-preparation/v1"


def words_for(b: int, budget: F):
    from synthback.exact.certify import certify
    from synthback.exact.words import t_count, word_to_matrix
    from synthback.synth.rs import rs_word
    if b < 4 or not 0 < budget < 1:
        raise ValueError("expected b >= 4 and a budget in (0, 1)")
    tol = budget / (b - 3)
    words, t = {}, 0
    for k in range(4, b + 1):
        turn = F((1 << k) - 1, 1 << k)
        word = rs_word(turn, tol)[0]
        if not certify(word_to_matrix(word, "chronological"), turn, tol, "op_projective"):
            raise ValueError(f"the preparation word for {turn} does not certify within {tol}")
        words[str(turn)] = word
        t += t_count(word)
    return {"b": b, "budget": str(budget), "wordTolerance": str(tol), "metric": "op_projective", "words": words,
            "T": t}


def main(argv):
    if len(argv) != 2:
        raise SystemExit(__doc__)
    request = json.loads(Path(argv[0]).read_text())
    cases = {key: words_for(int(c["b"]), F(c["budget"])) for key, c in sorted(request["cases"].items())}
    src = Path(__file__).read_bytes()
    out = {"schema": SCHEMA, "cases": cases,
           "provenance": {"driverSha256": hashlib.sha256(src).hexdigest(), "synthesiser": "synthback synth.rs.rs_word "
                          "(pygridsynth 2.0.0), verified by synthback exact.certify"}}
    Path(argv[1]).write_text(json.dumps(out, sort_keys=True) + "\n")


if __name__ == "__main__":
    main(sys.argv[1:])
