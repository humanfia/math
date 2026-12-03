import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_local_verdier_theory_exists.ActualGeometryCriterion
import Submission.Obl.hs304_local_verdier_theory_exists.GeometricBallReflexivity
import Submission.Obl.hs304_local_verdier_theory_exists.GeometricWholeEuclidean
set_option linter.unusedVariables false

/-!
# `Submission.hs304_local_verdier_theory_exists`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_local_verdier_theory_exists`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_local_verdier_theory_exists/`
belong to this obligation.
-/

theorem Submission.hs304_local_verdier_theory_exists : ∀ j : ℕ, (∀ (X : Submission.Lib.HS304SheafWitt.TestSpace) (A : Submission.Lib.HS304SheafWitt.TestCategory X.top), ∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r → CategoryTheory.Limits.IsZero (Submission.Lib.HS304SheafWitt.cohomologySheaf X.top A.obj r)) → ∃ L : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, Submission.Lib.HS304SheafWitt.LocalCategoryData X, Nonempty (Submission.Lib.HS304SheafWitt.LocalTheory j L) := by
  intro j hb
  exact Submission.Obl.hs304_local_verdier_theory_exists.actualLocalTheoryOfNativeGeometricModels
    j hb Submission.Obl.hs304_local_verdier_theory_exists.actualBallNativeDoubleModel
    (Submission.Obl.hs304_local_verdier_theory_exists.actualWholeEuclideanNativeShiftedModel j)
