"""Beside the coherent readout and the HRS-PP-hybrid a full-run design may hold synthesis methods alone.

Lean decides validity (`FullRunDesign.methodsOnly`); the gate is lexical. Without the hybrid, and beside any QFT choice,
catalytic step, Step 4 method or the exponent family, the coherent readout keeps its standing refusals."""
import unittest

import policy_source as ps

HEAD = ('import ForShor.ShorVerification.Framework.ToomCookTable\nimport ForShor.ShorVerification.Framework.Policy\n'
        'import ForShor.ShorVerification.Submission.Decide\nimport ForShor.ShorVerification.Framework.ComparatorChoice\n'
        'import ForShor.ShorVerification.Framework.FullRunDesign\n')
HYBRID = 'def submittedComparator : Shor.ComparatorChoice := .hrsPPHybrid\n'
MEASURED = 'def submittedDesign : Shor.SubmissionDesign := { readout := .semiclassical }\n'
DESIGN = 'def submittedFullRunDesign : Shor.FullRunDesign :=\n  {{ {} }}\n'


def src(body):
    return f'{HEAD}namespace PolicySubmission\n{body}\nend PolicySubmission\n'


class CoherentHybridMethods(unittest.TestCase):
    def test_methods_alone_are_admitted(self):
        for value in ('synthesis := some .fallback', 'comparatorRotations := some .mixedFallback',
                      'dataRotations := some .direct, workRotations := some .fallback',
                      'step1 := some .fallback, step2 := some .direct, step5 := some .mixedFallback',
                      'synthesis := some .direct, step2 := some .fallback, comparatorRotations := some .rossSelinger'):
            with self.subTest(value=value):
                source = src(HYBRID + DESIGN.format(value))
                ps.validate(source)
                self.assertTrue(ps.declared_full_run(source))
                self.assertTrue(ps.declared_coherent_design(source))

    def test_the_same_methods_beside_the_measured_readout_are_unchanged(self):
        source = src(MEASURED + HYBRID + DESIGN.format('synthesis := some .fallback, step5 := some .direct'))
        ps.validate(source)
        self.assertFalse(ps.declared_coherent_design(source))

    def test_everything_else_beside_the_coherent_hybrid_is_refused(self):
        for value, cause in (('step4 := some .fallback', 'synthesis method on Step 4'),
                             ('step4 := some .rossSelinger, synthesis := some .fallback', 'holds synthesis methods alone'),
                             ('data := some ⟨.catalytic, .exact⟩, synthesis := some .fallback', 'holds synthesis methods alone'),
                             ('step2 := some (.catalytic ⟨1, 3, by decide, by decide, by decide⟩)', 'catalytic phase-product step'),
                             ('exponent := some ⟨.catalytic, .exact⟩, synthesis := some .fallback', 'only the `exponent` QFT family'),
                             ('exponentRotations := some .fallback', 'per-family rotation backend'),
                             ('scratchRotations := some .fallback, synthesis := some .fallback', 'holds synthesis methods alone'),
                             ('synthesis := some .rossSelinger', 'accepted only beside the semiclassical readout')):
            with self.subTest(value=value), self.assertRaises(ValueError) as caught:
                ps.validate(src(HYBRID + DESIGN.format(value)))
            self.assertIn(cause, str(caught.exception))

    def test_the_coherent_reference_run_keeps_its_refusal(self):
        for value in ('synthesis := some .fallback', 'dataRotations := some .direct', 'step1 := some .fallback'):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, 'accepted only beside the semiclassical readout'):
                ps.validate(src(DESIGN.format(value)))


if __name__ == '__main__':
    unittest.main()
