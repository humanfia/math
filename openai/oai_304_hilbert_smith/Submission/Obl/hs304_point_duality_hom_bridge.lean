import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_point_duality_hom_bridge.Bridge
set_option linter.unusedVariables false

/-!
# `Submission.hs304_point_duality_hom_bridge`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_point_duality_hom_bridge`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_point_duality_hom_bridge/`
belong to this obligation.
-/

theorem Submission.hs304_point_duality_hom_bridge : ∀ (j : ℕ) (l : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, Submission.Lib.HS304SheafWitt.LocalCategoryData X) [_U : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, (l X).objects.IsTriangulated] (m : Submission.Lib.HS304SheafWitt.LocalTheory j l) (x : Submission.Lib.HS304SheafWitt.TestCategory Submission.Lib.HS304SheafWitt.TestSpace.point.top) (ex : (Submission.Lib.HS304SheafWitt.testInclusion Submission.Lib.HS304SheafWitt.TestSpace.point.top).obj x ≅ (Submission.Lib.HS304SheafWitt.realConstantComplex Submission.Lib.HS304SheafWitt.TestSpace.point.top)), (@id (_ → Prop) (fun [_L : ∀ X : TopCat.{0}, CategoryTheory.Linear ℝ (Submission.Lib.HS304SheafWitt.Ambient X)] => ∀ r : ℤ, Nonempty (((Submission.Lib.HS304SheafWitt.realConstantComplex Submission.Lib.HS304SheafWitt.TestSpace.point.top) ⟶ ((m.duality Submission.Lib.HS304SheafWitt.TestSpace.point).obj ((Submission.Lib.HS304SheafWitt.coreToLocal (l Submission.Lib.HS304SheafWitt.TestSpace.point)).obj x)).obj⟦r⟧) ≃ₗ[ℝ] ((Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom (ContinuousMap.const Submission.Lib.HS304SheafWitt.TestSpace.point.top (⟨0, Set.mem_univ _⟩ : (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) ⊤).top)))).obj (Submission.Lib.HS304SheafWitt.realConstantComplex Submission.Lib.HS304SheafWitt.TestSpace.point.top) ⟶ (Submission.Lib.HS304SheafWitt.realConstantComplex (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) ⊤).top)⟦r⟧))) Submission.Lib.HS304SheafWitt.ambientLinear) := by
  intro j l _U m x ex r
  exact ⟨Submission.Obl.hs304_point_duality_hom_bridge.pointDualityHomLinearEquiv m x ex r⟩
