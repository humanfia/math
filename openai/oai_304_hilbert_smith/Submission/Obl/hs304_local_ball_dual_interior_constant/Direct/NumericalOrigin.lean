-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk.lean.
import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.PositiveCostalk
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.Assembly
set_option linter.unusedVariables false

/-!
# `Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.hs304_euclidean_origin_costalk`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_euclidean_origin_costalk/`
belong to this obligation.
-/

theorem Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.hs304_euclidean_origin_costalk : ∀ (n : ℕ), (@id (_ → Prop) (fun [_L : ∀ X : TopCat.{0}, CategoryTheory.Linear ℝ (Submission.Lib.HS304SheafWitt.Ambient X)] => (∀ r : ℤ, r ≠ (n : ℤ) → Subsingleton ((Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom (ContinuousMap.const Submission.Lib.HS304SheafWitt.TestSpace.point.top (⟨0, Set.mem_univ _⟩ : (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen n ⊤).top)))).obj (Submission.Lib.HS304SheafWitt.realConstantComplex Submission.Lib.HS304SheafWitt.TestSpace.point.top) ⟶ (Submission.Lib.HS304SheafWitt.realConstantComplex (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen n ⊤).top)⟦r⟧)) ∧ Nonempty (((Submission.Lib.HS304SheafWitt.derivedPush (TopCat.ofHom (ContinuousMap.const Submission.Lib.HS304SheafWitt.TestSpace.point.top (⟨0, Set.mem_univ _⟩ : (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen n ⊤).top)))).obj (Submission.Lib.HS304SheafWitt.realConstantComplex Submission.Lib.HS304SheafWitt.TestSpace.point.top) ⟶ (Submission.Lib.HS304SheafWitt.realConstantComplex (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen n ⊤).top)⟦(n : ℤ)⟧) ≃ₗ[ℝ] ℝ)) Submission.Lib.HS304SheafWitt.ambientLinear) := by
  intro n
  exact Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.originCostalk_result_of_positive
    (fun m _ r hr hne =>
      Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.euclideanCostalk_positive_vanishing m r hr hne)
    (fun m hm =>
      ⟨Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.euclideanCostalk_positive_line m hm⟩) n
