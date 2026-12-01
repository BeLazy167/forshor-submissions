"""A catalytic phase-product step beside the HRS-PP-hybrid, catalyticB2 and a rotation fallback.

`qft_overlay.parse_design` admits a catalytic step key, so every pricer that takes a flat design and does not price the
step itself must refuse it by name rather than drop it. These are the three: the hybrid's design check (Lean's
`Shor.OptIn.comparatorCatalyticStep`), catalyticB2 on the reference board (Lean's `Shor.OptIn.catalyticStepPrimitive`)
and the rotation fallback (Lean's `FullRunDesign.body?` has no body for a step and a rotation backend together). The
intake's hybrid binding refuses a `phase_product` body key before any of them. Every test names the production change
that would fail it.
"""
import pytest

import _hybrid_support as S  # noqa: F401  (puts evaluation/ on the path, as the other seam tests do)
import intake_v2
from export_v2 import comparator_overlay as co, fallback_overlay as fo, full_board_primitive as fbp

STEP2 = {"backend": "catalytic", "max_error": "1e-3"}
SEL = "forshor.full-run-selection/v1"
BODY = "forshor.design-local/v1"


def test_the_hybrid_design_check_refuses_a_catalytic_step():
    """Fails if `comparator_overlay.check_design` prices a hybrid design whose catalytic step it would silently drop."""
    for design in ({"step2": STEP2}, {"comparator": {"backend": "catalytic", "target": "exact"}, "step4": STEP2}):
        with pytest.raises(co.ComparatorRefused, match="R:cmp-catalytic-step"):
            co.check_design(design, "measured", None)


def test_the_hybrid_binding_refuses_a_phase_product_body():
    """Fails if the intake's hybrid binding reads a design body that carries `phase_product` beside its QFT families."""
    printed = {intake_v2.FULL_RUN_KEY: {"schema": SEL, "design": {
        "schema": BODY, "qft": {"comparator": {"backend": "catalytic", "target": "exact"}},
        "phase_product": {"step2": STEP2}}}}
    with pytest.raises(intake_v2.Refused, match="QFT families only"):
        intake_v2._hybrid_design_of(printed)


def test_the_rotation_fallback_refuses_a_catalytic_step():
    """Fails if the fallback route prices a design whose catalytic step it was never qualified with."""
    selection = {"schema": SEL, "design": {"schema": BODY, "qft": {"scratch": {"rotation_backend": "fallback"}},
                                           "phase_product": {"step2": STEP2}}}
    with pytest.raises(fo.FallbackRefused, match="R:fallback-catalytic-step"):
        fo.price_reference(None, None, selection)


@pytest.mark.slow
def test_catalytic_b2_refuses_a_catalytic_step():
    """Fails if catalyticB2 on the reference board prices a design with a catalytic step (the step's census would be
    dropped and its leaves kicked as rotations)."""
    P = S.template_policy()
    coherent = S.coherent_of("template")
    b2 = {"schema": "forshor.primitive-selection/v1", "scope": "pp", "backend": "catalytic-b2"}
    with pytest.raises(fbp.PrimitiveRefused, match="R:catalytic-step-primitive"):
        fbp.project_reference(P, coherent, b2, design={"step2": STEP2}, measured=True)
