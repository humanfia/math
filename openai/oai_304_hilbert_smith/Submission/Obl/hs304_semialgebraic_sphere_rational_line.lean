import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_test_witt_localization
import Submission.Obl.hs304_semialgebraic_sphere_duality
import Submission.Obl.hs304_semialgebraic_finite_signature
import Submission.Obl.hs304_semialgebraic_sphere_comparison
import Submission.Obl.hs304_semialgebraic_continuous_local_evaluation
import Submission.Obl.hs304_semialgebraic_sphere_rational_line.ComparisonReduction
set_option linter.unusedVariables false

/-!
# `Submission.hs304_semialgebraic_sphere_rational_line`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_semialgebraic_sphere_rational_line`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_semialgebraic_sphere_rational_line/`
belong to this obligation.
-/

theorem Submission.hs304_semialgebraic_sphere_rational_line : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j) (h : Submission.Lib.HS304SphereWittInputs.SemialgebraicDuality T), Submission.Lib.HS304SphereWittInputs.GermLocalization T → Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T → Subsingleton (Submission.Lib.HS304SphereWittInputs.testWittGroup T Submission.Lib.HS304SheafWitt.TestSpace.point) → Submission.Lib.HS304SphereWittInputs.FiniteSignatureTests T h → Submission.Lib.HS304SphereWittInputs.SemialgebraicRationalLine T h := by
  intro j T h hgerm hlocal hpoint _htests
  exact Submission.Obl.hs304_semialgebraic_sphere_rational_line.semialgebraicRationalLine_of_comparison_bound T h
      (Submission.hs304_semialgebraic_sphere_comparison j T h hgerm hlocal hpoint)
      (Submission.hs304_semialgebraic_continuous_local_evaluation j T h
        hgerm hlocal hpoint)
