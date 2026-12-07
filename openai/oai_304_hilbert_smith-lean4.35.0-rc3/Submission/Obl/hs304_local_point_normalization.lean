import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_local_point_normalization.OriginCohomology
import Submission.Obl.hs304_local_point_normalization.Reduction
set_option linter.unusedVariables false

/-!
# `Submission.hs304_local_point_normalization`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_local_point_normalization`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_local_point_normalization/`
belong to this obligation.
-/

theorem Submission.hs304_local_point_normalization : ∀ (j : ℕ) (l : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, Submission.Lib.HS304SheafWitt.LocalCategoryData X) [_U : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, (l X).objects.IsTriangulated] (m : Submission.Lib.HS304SheafWitt.LocalTheory j l) (x : Submission.Lib.HS304SheafWitt.TestCategory Submission.Lib.HS304SheafWitt.TestSpace.point.top) (ex : (Submission.Lib.HS304SheafWitt.testInclusion Submission.Lib.HS304SheafWitt.TestSpace.point.top).obj x ≅ Submission.Lib.HS304SheafWitt.realConstantComplex Submission.Lib.HS304SheafWitt.TestSpace.point.top), Nonempty ((m.duality Submission.Lib.HS304SheafWitt.TestSpace.point).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l Submission.Lib.HS304SheafWitt.TestSpace.point)).obj x) ≅ ((Submission.Lib.HS304SheafWitt.coreToLocal (l Submission.Lib.HS304SheafWitt.TestSpace.point)).obj x)⟦-(2 * (j : ℤ) + 3)⟧) := by
  intro j l _U m x ex
  exact Submission.Obl.hs304_local_point_normalization.pointNormalization_of_originLocalCohomology
    j l m x ex (Submission.Obl.hs304_local_point_normalization.originLocalCohomology_all (2 * j + 3))
