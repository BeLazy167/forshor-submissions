"""The tripwire for the one engine premise a non-dyadic point breaks: that every Toom weight c_l(2^m) is an integer, so a
dyadic root turn stays dyadic with resolution at most the root's. Engine helpers built on it (`point_rule.DYADIC_ONLY_HELPERS`,
`DYADIC_ONLY_MODULES`) would under-price a table on a point such as 3 or 1/3. No board pricer calls them today; these
tests keep it that way, or make the caller refuse such a table by name (`point_rule.require_dyadic_for`).

Every test names the production change that would fail it."""
from __future__ import annotations

import ast
import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

EVALUATION = Path(__file__).resolve().parents[2]
if str(EVALUATION) not in sys.path:
    sys.path.insert(0, str(EVALUATION))

from export_v2 import point_rule as pr  # noqa: E402

DATA = Path(__file__).parent / "data"
SCALED_ADD = json.loads((DATA / "nondyadic_tables.json").read_text())["scaledAdd"]["policy"]
REFERENCE = json.loads((EVALUATION.parent / "policies" / "ref_pp_2048.json").read_text())

#: Call sites that use a dyadic-only helper on data that is not a policy's tables, with the reason.
ALLOWED = {
    ("comparator_overlay.py", "leaf_cost_class"):
        "route B-Y prices the HRS comparator's own a = -M constant recursion: its turns are dyadic of resolution m by "
        "construction (the comparator's QFT twiddles), not Toom weights of a submitted table",
}


def _sources():
    files = sorted(p for p in (EVALUATION / "export_v2").glob("*.py"))
    return files + [EVALUATION / "intake_v2.py"]


def _hits(path: Path):
    """(name, line, guarded) for every reference to a dyadic-only helper or module in `path`. `guarded`: the enclosing
    function calls `require_dyadic_for`."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    parents = {}
    for node in ast.walk(tree):
        for child in ast.iter_child_nodes(node):
            parents[child] = node

    def guarded(node):
        while node in parents:
            node = parents[node]
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                return any(isinstance(n, ast.Call) and (getattr(n.func, "attr", None) == "require_dyadic_for"
                                                       or getattr(n.func, "id", None) == "require_dyadic_for")
                           for n in ast.walk(node))
        return False

    out = []
    for node in ast.walk(tree):
        name = None
        if isinstance(node, ast.Attribute) and node.attr in pr.DYADIC_ONLY_HELPERS:
            name = node.attr
        elif isinstance(node, ast.Name) and node.id in pr.DYADIC_ONLY_HELPERS:
            name = node.id
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if any(mod.endswith(m) for m in pr.DYADIC_ONLY_MODULES):
                name = mod
            for alias in node.names:
                if alias.name in pr.DYADIC_ONLY_HELPERS or any(f"{mod}.{alias.name}".endswith(m) for m in pr.DYADIC_ONLY_MODULES):
                    out.append((alias.name if alias.name in pr.DYADIC_ONLY_HELPERS else f"{mod}.{alias.name}",
                                node.lineno, guarded(node)))
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if any(alias.name.endswith(m) for m in pr.DYADIC_ONLY_MODULES):
                    out.append((alias.name, node.lineno, guarded(node)))
        elif (isinstance(node, ast.Call) and getattr(node.func, "attr", None) == "tcount_module" and node.args
              and isinstance(node.args[0], ast.Constant) and node.args[0].value in ("leaf_census", "catalysis")):
            name = f"tcount.{node.args[0].value}"
        if name is not None:
            out.append((name, getattr(node, "lineno", 0), guarded(node)))
    return out


def test_no_pricer_uses_a_dyadic_only_helper_unguarded():
    # Fails if an export_v2 pricer or the intake starts pricing a policy's leaves with the class "dyadic, resolution at
    # most the root's" (or integer Toom weights) without refusing a non-dyadic table first: call
    # `point_rule.require_dyadic_for(policy, "<pricer>")` in the same function, or price exact turns (`leaf_census`).
    found = []
    for path in _sources():
        for name, line, guarded in _hits(path):
            if not guarded and (path.name, name) not in ALLOWED:
                found.append(f"{path.name}:{line} {name}")
    assert not found, "dyadic-only engine helpers used without point_rule.require_dyadic_for: " + ", ".join(found)


def test_the_allowed_call_sites_still_exist():
    # Fails if an allowed site moves or disappears: the allowance must then be removed, not left to cover a new call.
    present = {(p.name, name) for p in _sources() for name, _, _ in _hits(p)}
    assert set(ALLOWED) <= present


def test_the_guard_refuses_a_non_dyadic_table_by_name_and_passes_a_dyadic_one():
    with pytest.raises(pr.NonDyadicRefused) as caught:
        pr.require_dyadic_for(SCALED_ADD, "a catalysis pricer")
    text = str(caught.value)
    assert "a catalysis pricer" in text and "band 0, point 3 = 3" in text and "under-priced" in text
    pr.require_dyadic_for(REFERENCE, "a catalysis pricer")


@pytest.mark.slow
def test_the_guard_reads_the_engines_policy_too():
    from export_v2 import engine
    eng = engine.load()
    with pytest.raises(pr.NonDyadicRefused):
        pr.require_dyadic_for(eng.tables.Policy.from_json(SCALED_ADD), "x")
    pr.require_dyadic_for(eng.tables.Policy.from_json(REFERENCE), "x")


@pytest.mark.slow
def test_the_hazard_is_real_on_non_dyadic_points_and_absent_on_dyadic_ones():
    # The premise itself, on the engine's own helper (`l2q_full/catalysis/spec.child_turn`): a dyadic parent turn's
    # children stay dyadic with resolution at most the parent's for the reference tables, and do not for the k = 6
    # table on +-3 and +-1/3. Fails if the guard above were unnecessary (then remove it) or if the engine changed.
    from export_v2 import engine
    eng = engine.load()
    from l2q_full.catalysis import spec
    parent = Fraction(1, 2 ** 20)

    def children(policy, m):
        T = eng.tables.Policy.from_json(policy).bands[0].table
        return [spec.resolution(spec.child_turn(parent, poly, m)) for poly in T.coeff_polys()]

    widths = range(1, 65)                           # limb widths m: the weights are evaluated at 2^m
    assert all(r is not None and r <= 20 for m in widths for r in children(REFERENCE, m))
    generic = [m for m in widths if any(r is None for r in children(SCALED_ADD, m))]
    assert generic                                  # a dyadic parent with a generic child: the class bound fails
