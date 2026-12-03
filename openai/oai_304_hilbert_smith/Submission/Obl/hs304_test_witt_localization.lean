import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_compact_source_germ_calculus
import Submission.Obl.hs304_test_witt_localization.FormOperations
import Submission.Obl.hs304_test_witt_localization.Surjectivity.Theorem
set_option linter.unusedVariables false

/-!
# Compact-source germ and integral Witt localization

Combine the accepted germ calculus with actual neutral-form lifting,
sublagrangian reduction, and quotient-form lifting. The point premise and
fixed-degree homotopy invariance give injectivity on contractible opens.
-/

theorem Submission.hs304_test_witt_localization : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), Subsingleton (Submission.Lib.HS304SphereWittInputs.testWittGroup T Submission.Lib.HS304SheafWitt.TestSpace.point) → Submission.Lib.HS304SphereWittInputs.GermLocalization T ∧ Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T := by
  intro j T hpoint
  have hgerm := Submission.hs304_compact_source_germ_calculus j T
  have hW : Submission.Obl.hs304_test_witt_localization.QuotientWittExactness T ∧
      Submission.Obl.hs304_test_witt_localization.QuotientWittSurjectivity T := by
    exact ⟨Submission.Obl.hs304_test_witt_localization.quotient_exactness T hgerm,
      Submission.Obl.hs304_test_witt_localization.Surjectivity.quotient_surjectivity T hgerm⟩
  exact ⟨hgerm, Submission.Obl.hs304_test_witt_localization.openWittLocalization_of_quotient_data
    T hpoint hW.1 hW.2⟩
