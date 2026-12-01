"""A content-addressed cache of a per-round phase-product step's enumeration.

A catalysed step's per-round grid counts and Merkle roots depend on nothing a design chooses (not its allowance, the
QFT families or the other steps): only on the policy, the step, the board instance, the enumeration code and the grid.
They are computed once per policy and reused for every resubmission, re-export and allowance search. An entry is also
how sharded enumeration (`phase_shard`) hands its merged result to pricing.

The key is the sha256 of exactly those inputs; an entry carries its own key and the shape it was computed at, and is
used only if both match (a mismatch is a miss, never a price). The directory is `$FORSHOR_PHASE_CACHE`, else
`~/.cache/forshor-phase`; `FORSHOR_PHASE_CACHE=off` disables it.
"""
from __future__ import annotations

from hashlib import sha256
import io
import json
import os
from pathlib import Path
import tempfile

import numpy as np

HERE = Path(__file__).resolve().parent
#: The code whose bytes decide an entry: the enumeration, the census and the canonical leaf order.
CODE = ("phase_rounds.py", "leaf_census.py", "phase_overlay.py", "data/board_instance.json")
SCHEMA = "forshor.phase-enumeration/v1"


def directory():
    env = os.environ.get("FORSHOR_PHASE_CACHE")
    if env == "off":
        return None
    return Path(env) if env else Path.home() / ".cache" / "forshor-phase"


def code_fingerprint():
    h = sha256()
    for name in CODE:
        h.update(f"\0{name}\0".encode())
        h.update((HERE / name).read_bytes())
    return h.hexdigest()


def key(policy_digest, step, grid, calls, leaves):
    """The entry's key: sha256 of the policy digest, the step, the grid, the shape and the enumeration code."""
    doc = {"schema": SCHEMA, "policy": policy_digest, "step": step, "grid": [list(g) for g in grid], "calls": calls,
           "leaves": leaves, "code": code_fingerprint()}
    return sha256(json.dumps(doc, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def encode(k, counts, roots, lo=0):
    """`counts[r][i] = (sum Ands, nu_lo)` per round and grid point, `roots[r]` the round's Merkle root (hex)."""
    buf = io.BytesIO()
    np.savez_compressed(buf, key=np.array(k), lo=np.array(lo, dtype=np.int64),
                        counts=np.asarray(counts, dtype=np.int64), roots=np.array(roots, dtype="U64"))
    return buf.getvalue()


def decode(raw):
    z = np.load(io.BytesIO(raw), allow_pickle=False)
    return {"key": str(z["key"]), "lo": int(z["lo"]), "counts": z["counts"], "roots": [str(r) for r in z["roots"]]}


def load(k, calls, n_grid):
    """The entry for key `k` as (counts, roots), or None: absent, unreadable, or not the shape asked for."""
    d = directory()
    if d is None or not (d / f"{k}.npz").is_file():
        return None
    try:
        e = decode((d / f"{k}.npz").read_bytes())
    except (OSError, ValueError, KeyError):
        return None
    if e["key"] != k or e["lo"] != 0 or e["counts"].shape != (calls, n_grid, 2) or len(e["roots"]) != calls:
        return None
    return [[(int(a), int(nu)) for a, nu in row] for row in e["counts"]], e["roots"]


def store(k, counts, roots):
    d = directory()
    if d is None:
        return None
    d.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=d, suffix=".tmp")
    with os.fdopen(fd, "wb") as f:
        f.write(encode(k, counts, roots))
    os.replace(tmp, d / f"{k}.npz")
    return d / f"{k}.npz"
