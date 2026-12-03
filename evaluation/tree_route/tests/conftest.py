"""Tests marked `engine` price a tree with the vendored engine (Qualtran and its dependencies), as the hosted verifier's
environment has it. The contributor-CLI maintenance job installs pytest alone, so there they are skipped, by name; every
other test of this directory (the source gate, the mirror, the stages that do not price) runs in both environments."""
import pytest

_available = None


def engine_available() -> bool:
    global _available
    if _available is None:
        try:
            import sys
            from pathlib import Path
            sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
            from export_v2 import engine
            engine.load()
            _available = True
        except ImportError:
            _available = False
    return _available


def pytest_configure(config):
    config.addinivalue_line("markers", "engine: prices with the vendored engine; skipped where its dependencies are not installed")
    config.addinivalue_line("markers", "slow: prices with the engine (about a minute or more)")


def pytest_collection_modifyitems(config, items):
    marked = [item for item in items if "engine" in item.keywords]
    if marked and not engine_available():
        skip = pytest.mark.skip(reason="the vendored engine's dependencies (attrs, sympy, numpy, ...) are not installed")
        for item in marked:
            item.add_marker(skip)
