"""Shared fixtures of the hybrid comparator tests: the recorded hybrid exports, standardPolicy2, the frozen reference model.

Every export A-H is a `forshor_policy_submission --balanced --readout submitted` document printed by the COMMITTED
emitter at ForShor `93d6562` (the comparator field with `R:cmp-unpriced` lifted, no temporary patch), on the shipped template policy
(sources `<key>_*.Policy.lean`, recorded under `data/`):
A coherent exact, B measured exact, C measured `{t1, t2, t5} truncated 85`, D coherent the same, E measured
`{t1 truncated 85, t2 leading_bit 85}`, F measured comparator members wide/carry/accum/low truncated 85, G coherent the
same, H measured members 85 + data catalytic/exact. F, G and H are byte-identical to earlier runs (made with
a temporary `comparatorPriced` patch); A-E were re-emitted and differ from earlier runs only by the keys
The member cuts and the intake binding added (`families.cmp*`, `checks.selection`, the v2 approximate-CT object, the longer agreement list).
`doc(key)` re-labels a v1 approximate-CT object to v2 (none of the current exports carries one; kept for the mutants);
`raw(key)` is the recorded document unchanged. `explicit_scratch_semiclassical` is the same executable's default
measured document with an explicit `.scratch`, byte-identical to the baseline (sha256 below).
"""
from __future__ import annotations

import copy
import gzip
import hashlib
import importlib
import json
import os
import sys
from functools import lru_cache
from pathlib import Path

import pytest

DATA = Path(__file__).parent / "data"
DOCS = {"A": "hybrid_e2e_A_coherent", "B": "hybrid_e2e_B_measured", "C": "hybrid_e2e_C_measured_approx85",
        "D": "hybrid_e2e_D_coherent_approx85", "E": "hybrid_e2e_E_measured_t1trunc_t2leading",
        "F": "hybrid_e2e_F_measured_members85", "G": "hybrid_e2e_G_coherent_members85",
        "H": "hybrid_e2e_H_measured_members85_data_cat"}
#: sha256 of the printed bytes, before compression.
DOC_SHA256 = {"A": "9cceca94666cff9c941f9fb7e22f231d30b475931299f69b430ed232b2fe4649",
              "B": "cd08ee849cdd2ca19f467cf54244e96468ad1df67b751e474d03720c31e4a10b",
              "C": "ac09dbf1362ae37fd9a259d4908b3047d6b35e33e7c5eba3da731ca6034f77a5",
              "D": "4542826fe5922ba1df61e84b7ef9aa8e2c32bf8fdbfe7634cdf9bfd45718a5f1",
              "E": "1a06a5f38198b478b692c1931c17dedeabd5a904808456d2c34a6f6cac241ba4",
              "F": "6881823179903ab75a51089887e7f569363fc31c28d3502a76b10e0e15cebac1",
              "G": "d4bdab9a3274780bb3e2db183e68d5296a7c1bd45ec652dbf47f692d3ac7f536",
              "H": "abdc082d18737fe66672fcac9ec8c8cbc1c4a6e5c050714e729a45897c260355"}
EXPLICIT_SCRATCH_SHA256 = "b28e1912b7c071d724893662c6b0c77a433e32e731a1e27597fb1c9865457961"

#: The frozen reference model lives outside this repository; it is named only by its environment variable, and the
#: cross-checks against it skip by name when the variable is unset.
REFMODEL_DIR = Path(os.environ.get("HRS_REFMODEL_DIR", "/nonexistent-hrs-refmodel"))
#: The reference model must be byte-identical to its frozen record (file name -> sha256).
REFMODEL_FROZEN = {"refmodel.py": "d7cce7b6a23b5377731439a74b6735ceadc694423518882f53c1c778b1f07562",
                   "test_refmodel.py": "cfa0043358b800bff4094ae83b132cef8879d8259e7d56d9dfd85dc9d8560079",
                   "MUTANTS.md": "ee830cb262430d8a4d583bb892022cbcf3096a054907deda792f8e40d9a5d814",
                   "FROZEN.md": "11e042012cdd727645970c18de6e5fed9c3166be9382a85970294b89c2044c21"}


def raw_bytes(name: str) -> bytes:
    return gzip.decompress((DATA / f"{name}.json.gz").read_bytes())


@lru_cache(maxsize=None)
def _doc(key: str):
    raw = raw_bytes(DOCS[key])
    assert hashlib.sha256(raw).hexdigest() == DOC_SHA256[key]
    return json.loads(raw)


def raw(key: str):
    """A fresh deep copy of a recorded export, unchanged."""
    return copy.deepcopy(_doc(key))


def doc(key: str):
    """A fresh deep copy of a recorded export (tests mutate it); an earlier v1 approximate-CT object re-labelled to v2."""
    d = raw(key)
    v1 = d.get("submitted_hybrid_approx_ct")
    if isinstance(v1, dict) and v1.get("schema") == "forshor.hybrid-approx-ct/v1":
        v2 = {"schema": "forshor.hybrid-approx-ct/v2",
              **{k: {"cut": "truncated", "t": v1[k]} for k in ("t1", "t2", "t5") if v1.get(k) is not None}}
        d["submitted_hybrid_approx_ct"] = v2
        d["hybrid"]["approx_ct"] = copy.deepcopy(v2)
    return d


def explicit_scratch():
    raw = raw_bytes("explicit_scratch_semiclassical")
    assert hashlib.sha256(raw).hexdigest() == EXPLICIT_SCRATCH_SHA256
    return json.loads(raw)


def eng():
    from export_v2 import engine
    return engine.load()


def template_policy():
    """The policy the recorded hybrid exports carry (ForShor's shipped template), as the engine's policy at the board's width rule."""
    from intake_v2 import policy_from_document
    return policy_from_document(eng(), _doc("B")).with_widths("exact")


@lru_cache(maxsize=None)
def sp2(rule: str = "exact"):
    """`standardPolicy 2` (one band at threshold 0, ForShor's standard k = 2 table, the REAL-LEAN bundle) as a tcost
    policy; its l2q form has the same reserveNeed as the reference model's `standard_policy(2)` (checked in the tests)."""
    from intake_v2 import policy_from_document
    fa = eng().fullalg
    k2 = json.loads((fa.ENGINE / "paper_model" / "artifacts" / "lean" / "k2.forshor.json").read_text())
    P = policy_from_document(eng(), {"bands": [{"threshold": 0, "k": 2, "points": k2["schedule"]["points"],
                                                "ops": k2["schedule"]["ops"]}]})
    return P.with_widths(rule)


def lp_of(P, rule="exact"):
    return eng().fullalg.to_l2q_full(P, rule)


@lru_cache(maxsize=None)
def coherent_of(name: str, delta: float = 1e-2):
    P = {"sp2": sp2(), "template": template_policy()}[name]
    return eng().fullalg.price_full(P, 2048, delta, detail=True)


def refmodel():
    """The frozen reference model, imported read-only (no bytecode), against THIS tree's engine. Skips when absent."""
    if not (REFMODEL_DIR / "refmodel.py").exists():
        pytest.skip(f"the frozen reference model is not at {REFMODEL_DIR} (set HRS_REFMODEL_DIR to run these checks)")
    for name, want in REFMODEL_FROZEN.items():
        got = hashlib.sha256((REFMODEL_DIR / name).read_bytes()).hexdigest()
        assert got == want, f"{name} is not the frozen reference model ({got})"
    if "refmodel" in sys.modules:
        return sys.modules["refmodel"]
    os.environ.setdefault("REFMODEL_ENGINE", str(Path(__file__).resolve().parents[2] / "engine"))
    eng()
    before = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(REFMODEL_DIR))
    try:
        return importlib.import_module("refmodel")
    finally:
        sys.path.remove(str(REFMODEL_DIR))
        sys.dont_write_bytecode = before
