"""Evidence for the fallback law on the native QFT families (not a price).

A native family's rotations are the leaves of the policy's Toom-Cook twiddles, c / 2^s with mostly large odd c, so the
generic KLMPP fit applies to them. The recorded spot check certifies every distinct turn of each reference native
family's exact multiset (377,853 distinct turns over the three, none above the tolerance) with fallback words at the reference run's per-site
tolerance: their mean T is work -3.70 %, data -3.31 %, scratch -1.70 % against 1.03 log2(1 / 2 eps) + 5.75, inside the
5 % band. Every family is priced by the law (`fallback_overlay`); this file only records how close it is."""
from fractions import Fraction
import hashlib
import json
from pathlib import Path

import pytest

from export_v2 import fallback_overlay as fo

DATA = Path(__file__).parent / "data" / "native_family_spot_check.json"
SHA256 = "28b31f6a2011ba0e64462c91b2eb3a9930a19885384f9329936022a9755f3b55"


def test_the_native_families_spot_check_the_law_within_the_band():
    b = DATA.read_bytes()
    assert hashlib.sha256(b).hexdigest() == SHA256
    doc = json.loads(b)
    assert doc["schema"] == "forshor.native-family-spot-check/v1" and doc["method"] == "fallback"
    assert doc["provenance"]["errorsAboveEps"] == 0 and doc["provenance"]["certifiedTurns"] == 377853
    # the families share a few turns: 377,853 distinct over the union, 377,953 counted per family
    assert sum(v["distinctTurns"] for v in doc["families"].values()) == 377953
    eps = float(Fraction(doc["eps"]))
    # the reference run's per-instance census (sites per family / instances: 8,190 data and work, 16,380 scratch)
    census = {"data": 1237771080 // 8190, "work": 1371153420 // 8190, "scratch": 7225185240 // 16380}
    for f, v in doc["families"].items():
        assert v["sitesPerInstance"] == census[f]
        mean = float(Fraction(v["exactTotalT"])) / v["sitesPerInstance"]
        assert mean == pytest.approx(v["exactMeanT"], rel=1e-12)
        assert v["law"] == pytest.approx(fo.fallback_rate(eps), rel=1e-12)
        assert mean / fo.fallback_rate(eps) - 1 == pytest.approx(v["relative"], abs=1e-12)
        assert abs(v["relative"]) <= doc["band"]
    assert {f: round(v["relative"], 4) for f, v in doc["families"].items()} == {"work": -0.037, "data": -0.0331,
                                                                                 "scratch": -0.017}
