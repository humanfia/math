import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_local_dual_stalk_costalk_zero.StalkCostalk

set_option autoImplicit false

theorem Submission.hs304_local_dual_stalk_costalk_zero : ∀ (j : ℕ) (l : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, Submission.Lib.HS304SheafWitt.LocalCategoryData X) [_U : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, (l X).objects.IsTriangulated] (m : Submission.Lib.HS304SheafWitt.LocalTheory j l) (x : Submission.Lib.HS304SheafWitt.TestCategory Submission.Lib.HS304SheafWitt.TestSpace.point.top) (ex : (Submission.Lib.HS304SheafWitt.testInclusion Submission.Lib.HS304SheafWitt.TestSpace.point.top).obj x ≅ Submission.Lib.HS304SheafWitt.realConstantComplex Submission.Lib.HS304SheafWitt.TestSpace.point.top) (ep : (m.duality Submission.Lib.HS304SheafWitt.TestSpace.point).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l Submission.Lib.HS304SheafWitt.TestSpace.point)).obj x) ≅ ((Submission.Lib.HS304SheafWitt.coreToLocal (l Submission.Lib.HS304SheafWitt.TestSpace.point)).obj x)⟦-(2 * (j : ℤ) + 3)⟧) (X : Submission.Lib.HS304SheafWitt.TestSpace) (A : Submission.Lib.HS304SheafWitt.LocalCategory (l X)) (z : X.top) (r : ℤ), CategoryTheory.Limits.IsZero (Submission.Lib.HS304SheafWitt.sheafStalk X.top (Submission.Lib.HS304SheafWitt.cohomologySheaf X.top ((m.duality X).obj A).obj r) z) ↔ Subsingleton ((Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom (ContinuousMap.const Submission.Lib.HS304SheafWitt.TestSpace.point.top z))).obj (Submission.Lib.HS304SheafWitt.realConstantComplex Submission.Lib.HS304SheafWitt.TestSpace.point.top) ⟶ A.obj⟦(2 * (j : ℤ) + 3) - r⟧) := by
  intro j l _U m x ex ep X A z r
  exact Submission.Obl.hs304_local_dual_stalk_costalk_zero.local_dual_stalk_costalk_zero_aux
    m x ex ep X A r z
