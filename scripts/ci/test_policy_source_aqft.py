"""The source gate recognises `submittedAqftDriver` in one form, and imports the driver framework only beside it.

Lean decides validity (`PolicyCheck`'s `R:aqft-*` rules); the gate is lexical. These sources are the two templates the
ForShor-side end-to-end runs compiled, with the import list the gate admits."""
import unittest

import policy_source as ps

HEAD = ('import ForShor.ShorVerification.Framework.ToomCookTable\nimport ForShor.ShorVerification.Framework.Policy\n'
        'import ForShor.ShorVerification.Submission.Decide\n')
AQFT = 'import ForShor.ShorVerification.Framework.AqftDriver\n'
CMP = 'import ForShor.ShorVerification.Framework.ComparatorChoice\n'
MEASURED = 'def submittedDesign : Shor.SubmissionDesign := { readout := .semiclassical }\n'


def src(head, body):
    return f'{head}namespace PolicySubmission\n{body}\nend PolicySubmission\n'


class AqftGate(unittest.TestCase):
    def test_reference_driver_is_recognised(self):
        s = src(HEAD + AQFT, MEASURED + 'def submittedAqftDriver : Shor.AqftDriver := { work := .directCT 85, dataCarry := .classic 60 }')
        ps.validate(s)
        self.assertTrue(ps.declared_aqft(s))

    def test_hybrid_driver_is_recognised(self):
        s = src(HEAD + AQFT + CMP, MEASURED + 'def submittedComparator : Shor.ComparatorChoice := .hrsPPHybrid\n'
                'def submittedAqftDriver : Shor.AqftDriver := { work := .directCT 85, dataCarry := .arithmeticCT 85 }')
        ps.validate(s)
        self.assertTrue(ps.declared_aqft(s))
        self.assertTrue(ps.declared_comparator(s))

    def test_all_exact_driver_is_omission(self):
        for body in ('def submittedAqftDriver : Shor.AqftDriver := { }',
                     'def submittedAqftDriver : Shor.AqftDriver := { work := .exact, scratch := Shor.AqftChoice.exact }'):
            s = src(HEAD + AQFT, body)
            ps.validate(s)
            self.assertFalse(ps.declared_aqft(s))
        self.assertFalse(ps.declared_aqft(src(HEAD, '')))

    def test_the_import_needs_the_declaration(self):
        with self.assertRaisesRegex(ValueError, 'imports ForShor.ShorVerification.Framework.AqftDriver, which a submission'):
            ps.validate(src(HEAD + AQFT, ''))

    def test_other_forms_are_refused_by_name(self):
        for body in ('def submittedAqftDriver : Shor.AqftDriver := { work := .classic m }',
                     'def submittedAqftDriver : Shor.AqftDriver :=\n  { work := .classic 5 }',
                     'private def submittedAqftDriver : Shor.AqftDriver := { work := .classic 5 }',
                     'def submittedAqftDriver : Shor.AqftDriver := { exponent := .classic 5 }',
                     'def submittedAqftDriver : Shor.AqftDriver := { work := .classic 5 }\n'
                     'def submittedAqftDriver2 := submittedAqftDriver',
                     'def x := submittedAqftDriver'):
            with self.subTest(body=body), self.assertRaisesRegex(ValueError, ps.AQFT_REFUSAL):
                ps.validate(src(HEAD + AQFT, body))


FULL = 'import ForShor.ShorVerification.Framework.FullRunDesign\n'
DRIVER = 'def submittedAqftDriver : Shor.AqftDriver := { work := .classic 5 }\n'
DESIGN = 'def submittedFullRunDesign : Shor.FullRunDesign :=\n  {{ {} }}\n'


class AqftBesideTheOtherOptIns(unittest.TestCase):
    """The driver beside a catalytic phase-product step or a synthesis method is refused by name (Lean's
    `aqftCatalyticStep` / `aqftSynthesis`); beside a QFT design on another family, or an explicit Ross-Selinger
    rotation backend (the default, not a method), it is admitted."""

    def test_refused_pairs(self):
        step = 'R:aqft-catalytic-step, `Shor.OptIn.aqftCatalyticStep`'
        method = 'R:aqft-synthesis, `Shor.OptIn.aqftSynthesis`'
        for value, cause, rule in (('step2 := some (.catalytic ⟨1, 3, by decide, by decide, by decide⟩)', 'catalytic phase-product step', step),
                                   ('step5 := some (.catalytic ⟨1, 3, by decide, by decide, by decide⟩)', 'catalytic phase-product step', step),
                                   ('synthesis := some .fallback', 'synthesis method', method),
                                   ('dataRotations := some .direct', 'synthesis method', method),
                                   ('step5 := some .mixedFallback', 'synthesis method', method)):
            with self.subTest(value=value), self.assertRaises(ValueError) as caught:
                ps.validate(src(HEAD + AQFT + FULL, MEASURED + DRIVER + DESIGN.format(value)))
            self.assertIn(cause, str(caught.exception))
            self.assertIn('approximate-QFT driver', str(caught.exception))
            self.assertIn(rule, str(caught.exception))

    def test_admitted_pairs(self):
        for value in ('data := some ⟨.catalytic, .exact⟩', 'dataRotations := some .rossSelinger'):
            with self.subTest(value=value):
                ps.validate(src(HEAD + AQFT + FULL, MEASURED + DRIVER + DESIGN.format(value)))
        # without the driver, the same methods are admitted
        ps.validate(src(HEAD + FULL, MEASURED + DESIGN.format('synthesis := some .fallback')))

    def test_methods_beside_a_driver_on_the_hybrid(self):
        """On the hybrid the driver is its cuts, carved from the pool once: a synthesis method is admitted beside it
        (Steps 1, 2 and 5, the comparator, data and work families, the global method), a catalytic step is not, and a
        Step 4 method keeps the hybrid's own refusal."""
        hybrid = 'def submittedComparator : Shor.ComparatorChoice := .hrsPPHybrid\n'
        head = HEAD + AQFT + CMP + FULL
        for value in ('synthesis := some .fallback', 'comparatorRotations := some .mixedFallback',
                      'dataRotations := some .direct', 'step1 := some .fallback, step5 := some .direct',
                      'synthesis := some .direct, step2 := some .mixedFallback'):
            with self.subTest(value=value):
                ps.validate(src(head, MEASURED + hybrid + DRIVER + DESIGN.format(value)))
        with self.assertRaisesRegex(ValueError, 'catalytic phase-product step'):
            ps.validate(src(head, MEASURED + hybrid + DRIVER + DESIGN.format(
                'step2 := some (.catalytic ⟨1, 3, by decide, by decide, by decide⟩)')))
        with self.assertRaisesRegex(ValueError, 'synthesis method on Step 4'):
            ps.validate(src(head, MEASURED + hybrid + DRIVER + DESIGN.format('step4 := some .fallback')))

    def test_a_step4_method_beside_the_hybrid_is_refused_by_name(self):
        hybrid = 'def submittedComparator : Shor.ComparatorChoice := .hrsPPHybrid\n'
        for m in ('fallback', 'mixedFallback', 'direct'):
            with self.subTest(method=m), self.assertRaisesRegex(ValueError, 'synthesis method on Step 4'):
                ps.validate(src(HEAD + CMP + FULL, MEASURED + hybrid + DESIGN.format(f'step4 := some .{m}')))
        ps.validate(src(HEAD + CMP + FULL, MEASURED + hybrid + DESIGN.format('step2 := some .fallback, step5 := some .direct')))
        ps.validate(src(HEAD + FULL, MEASURED + DESIGN.format('step4 := some .fallback')))


if __name__ == '__main__':
    unittest.main()
