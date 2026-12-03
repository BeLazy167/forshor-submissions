"""Shared helpers of the hybrid + synthesis combination tests: a recorded export with a full-run synthesis selection
ADDED (ForShor prints exactly these keys for that declaration; these bytes were not printed by it), and the real
verifier route followed by the real publisher on the same document."""
from __future__ import annotations

import gzip
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import intake_v2  # noqa: E402
from export_v2 import evidence  # noqa: E402

DATA = Path(__file__).parent / "data"
LEAN_METHOD = {"fallback": ".fallback", "mixed_fallback": ".mixedFallback", "direct": ".direct"}
FULL_RUN_IMPORT = "import ForShor.ShorVerification.Framework.FullRunDesign\n"
ANCHOR = "import ForShor.ShorVerification.Framework.ComparatorChoice\n"


def recorded(name: str):
    """A recorded export and its Lean source (`<name>.json.gz`, `<name>.Policy.lean[.gz]`)."""
    doc = json.loads(gzip.decompress((DATA / f"{name}.json.gz").read_bytes()))
    plain, packed = DATA / f"{name}.Policy.lean", DATA / f"{name}.Policy.lean.gz"
    text = plain.read_bytes() if plain.exists() else gzip.decompress(packed.read_bytes())
    return doc, text.decode()


def with_design(doc, text, body, fields):
    """The export with `submitted_full_run` holding the design `body` (a `forshor.design-local/v1` object without its
    schema) and its source declaring `fields` (the body of `submittedFullRunDesign`)."""
    doc = {**doc, "submitted_full_run": {"schema": "forshor.full-run-selection/v1",
                                         "design": {"schema": "forshor.design-local/v1", **body}}}
    text = text.replace(ANCHOR, ANCHOR + FULL_RUN_IMPORT, 1)
    head, tail = text.rsplit("\n\nend PolicySubmission", 1)
    decl = f"def submittedFullRunDesign : Shor.FullRunDesign := {{ {fields} }}"
    return doc, head + "\n" + decl + "\n\nend PolicySubmission" + tail


def with_methods(doc, text, method, *, qft=None, fields=None):
    """The export with the global method, and the comparator family's unless `qft`/`fields` say otherwise."""
    qft = {"comparator": {"rotation_backend": method}} if qft is None else qft
    fields = f"comparatorRotations := some {LEAN_METHOD[method]}" if fields is None else fields
    body = {**({"qft": qft} if qft else {}), "synthesis": {"global": method}}
    return with_design(doc, text, body, f"{fields + ', ' if fields else ''}synthesis := some {LEAN_METHOD[method]}")


def verify(ctx, monkeypatch, tmp_path, doc, text, login):
    """`verify_submission` on the readout route with ForShor's build and the STO mirror stood in for."""
    monkeypatch.setattr(intake_v2, "forshor_build", lambda *a, **kw: doc)
    monkeypatch.setattr(evidence, "stomirror_from_envelope", lambda *a: (ctx["mirror"], None))
    return intake_v2.verify_submission(None, lean_policy=text, login=login, tree=tmp_path, workdir=tmp_path / "verify",
                                       forshor_tree=tmp_path, run_mirror_fn=lambda *a, **kw: {"record": {"verdict": "accepted"}},
                                       qualify_readout=True, log=lambda s: None)
