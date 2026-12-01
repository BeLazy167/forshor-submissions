"""The tree overlay (`export_v2/tree_overlay.py`) against the frozen engine: calibration on band policies, the recorded
prices of three tree submissions, and the panel's tree.

Every test names the production change that would fail it. The overlay touches nothing under `evaluation/engine`, so
the epoch does not move (`test_the_epoch_does_not_move`).
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

import pytest

EVALUATION = Path(__file__).resolve().parents[2]
if str(EVALUATION) not in sys.path:
    sys.path.insert(0, str(EVALUATION))

from export_v2 import tree_overlay as overlay  # noqa: E402
from tree_route import mirror, starter  # noqa: E402

FIXTURES = EVALUATION / "tree_route" / "fixtures"
DELTAS = [0.01, 3e-4, 1e-4, 1e-6]
#: `fullalg.price_full` of the shipped two-band policy at delta 1e-2: the engine's own pinned figure.
SHIPPED_FULL_T, SHIPPED_FULL_QUBITS, SHIPPED_FULL_PEAK = 3_633_237_524_122.465, 43_904, 13_302
#: `score_policy` / `live_peak_qubits` of the same policy at 2048 bits.
SHIPPED_PP_T, SHIPPED_PP_QUBITS = 24_921_215.432462126, 4207


def fixture(name):
    return json.loads((FIXTURES / f"{name}.json").read_text(encoding="utf-8"))


@pytest.mark.slow
@pytest.mark.parametrize("name", ["ref_mixed", "anneal_free_min_qt", "narrow_live_min_t"])
def test_recorded_prices_are_reproduced_exactly(name):
    """Each fixture carries the prices one verification record of the source route recorded at four deltas. Fails if the
    recursion, the checkpoint widths, the peak or the currency drift from what was recorded."""
    rec = fixture(name)
    got = overlay.price_pp(rec["raw"], 2048, [row["delta"] for row in rec["recorded"]["priced"]])
    assert [row["T"] for row in got["priced"]] == [row["T"] for row in rec["recorded"]["priced"]]
    assert got["qubits"] == rec["recorded"]["qubits"]
    assert got["leaf_calls"] == rec["recorded"]["leaves"]
    assert got["t_without_rotations"] == rec["recorded"]["tWithoutRotations"]
    assert got["rotations"] == rec["recorded"]["rotations"]


@pytest.mark.slow
def test_the_pp_price_is_the_engines_on_band_policies():
    # Fails if a `bands` subtree or an explicit node at the common width prices differently from the engine's chain.
    for raw in (starter.EXAMPLES["bands"](), starter.submission([(60, starter.TOOM3), (20, starter.KARATSUBA)], "bands")):
        result = overlay.calibrate_pp(raw)
        assert result["agree"], result
    shipped = overlay.calibrate_pp(starter.EXAMPLES["bands"]())
    assert (shipped["engine"]["T"], shipped["engine"]["qubits"]) == (SHIPPED_PP_T, SHIPPED_PP_QUBITS)


@pytest.mark.slow
def test_the_full_price_is_the_engines_on_band_policies():
    result = overlay.calibrate_full(starter.EXAMPLES["bands"](), depths=[1, 2, 3])
    assert result["agree"], result
    assert (result["bands"]["T"], result["bands"]["qubits"], result["bands"]["qubits_peak"]) == \
        (SHIPPED_FULL_T, SHIPPED_FULL_QUBITS, SHIPPED_FULL_PEAK)
    # A policy whose reserves are too small for the balanced split: the tree's reserves decide as the engine's do.
    assert overlay.calibrate_full(starter.submission([(2400, starter.KARATSUBA)], "bands"), depths=[1])["agree"]


@pytest.mark.slow
def test_a_node_that_cannot_recurse_is_a_leaf():
    leaf = overlay.price_pp(starter.EXAMPLES["leaf"](), 2048, [0.01])
    for tree in (("node", 7, ["bands"] * 5), ("node", 0, ["bands"] * 3), ("node", 1, ["bands"] * 5)):
        got = overlay.price_pp(starter.submission(starter.REFERENCE_BANDS, tree), 2048, [0.01])
        assert (got["priced"][0]["T"], got["qubits"], got["leaf_calls"]) == \
            (leaf["priced"][0]["T"], leaf["qubits"], leaf["leaf_calls"]), tree


@pytest.mark.slow
def test_options_the_boards_do_not_price_are_refused():
    for change in ({"exact_widths": False}, {"scratch_negation": True}):
        with pytest.raises(ValueError):
            overlay.price_pp(dict(starter.EXAMPLES["bands"](), **change), 2048, [0.01])
        with pytest.raises(ValueError):
            overlay.price_full(dict(starter.EXAMPLES["bands"](), **change), [0.01])


@pytest.mark.slow
def test_the_panel_tree_draws_siblings_of_different_arity_at_their_own_widths():
    """The structure the site's figure draws. Fails if siblings are forced to one arity or one width, or if a node's
    children are not one per checkpoint of its own table."""
    tree = overlay.panel_tree(starter.EXAMPLES["mixed"]())
    root = tree["root"]
    assert (root["kind"], root["k"], root["width"]) == ("node", 3, 2048)
    kids = root["children"]
    assert [c["kind"] for c in kids] == ["bands", "node", "bands", "leaf", "node"]
    assert sorted(c["k"] for c in kids if c["kind"] == "node") == [2, 3]
    assert len({c["width"] for c in kids}) > 1                 # checkpoint widths differ between siblings
    assert all(c["width"] <= root["workWidth"] < root["width"] for c in kids)

    def walk(node):
        if node["kind"] == "node":
            assert len(node["children"]) == 2 * node["k"] - 1
            for child in node["children"]:
                walk(child)
    walk(root)
    raw = starter.EXAMPLES["mixed"]()
    assert {n["digest"] for n in kids if n["kind"] == "node"} == \
        {overlay.policy_of(raw).bands[b].table.digest[:12] for b in (0, 1)}
    bad = overlay.panel_tree(starter.submission(starter.REFERENCE_BANDS, ("node", 1, ["bands"] * 5)))
    assert bad["root"] == {"kind": "leaf", "width": 2048, "lowersAs": "wrongArity"}
    assert mirror.check_raw(raw)["nodes"] == 3


@pytest.mark.slow
def test_the_epoch_does_not_move():
    from export_v2 import canon, epoch
    assert canon.epoch_of(epoch.model_of()) == "ab1f8887b1b50e56"
