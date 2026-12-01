import os
import tempfile

import pytest

# The phase-step enumeration cache (`export_v2/phase_cache.py`) of a test run lives and dies with it: a test never reads
# an entry an earlier run or the developer's own pricing left in ~/.cache, unless the caller names a directory itself.
os.environ.setdefault("FORSHOR_PHASE_CACHE", tempfile.mkdtemp(prefix="forshor-phase-test-"))


def pytest_addoption(parser):
    parser.addoption("--runslow", action="store_true", help="run tests that price policies with the vendored engine")


def pytest_configure(config):
    config.addinivalue_line("markers", "slow: prices policies with the engine (about a minute or more)")


def pytest_collection_modifyitems(config, items):
    if config.getoption("--runslow"):
        return
    skip = pytest.mark.skip(reason="needs the engine; run with --runslow")
    for item in items:
        if "slow" in item.keywords:
            item.add_marker(skip)
