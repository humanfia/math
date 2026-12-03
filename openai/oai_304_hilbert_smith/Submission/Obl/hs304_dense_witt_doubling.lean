import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_dense_witt_doubling.Density
import Submission.Obl.hs304_dense_witt_doubling.Presentation
import Submission.Obl.hs304_shift_dense_double_form_lift
import Submission.Obl.hs304_shift_dense_double_relation_reflection
set_option linter.unusedVariables false

/-!
# `Submission.hs304_dense_witt_doubling`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_dense_witt_doubling`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_dense_witt_doubling/`
belong to this obligation.
-/

theorem Submission.hs304_dense_witt_doubling : ∀ (A C : Type 1) [CategoryTheory.Category.{1} A] [CategoryTheory.Category.{1} C] [CategoryTheory.Preadditive A] [CategoryTheory.Preadditive C] [CategoryTheory.HasShift A ℤ] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Limits.HasZeroObject A] [CategoryTheory.Limits.HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor A n).Additive] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated A] [CategoryTheory.Pretriangulated C] [CategoryTheory.Limits.HasBinaryBiproducts A] [CategoryTheory.Limits.HasBinaryBiproducts C] (DA : Submission.Lib.HS304SheafWitt.Duality A) (DC : Submission.Lib.HS304SheafWitt.Duality C) (G : Submission.Lib.HS304SheafWitt.ExactDualityFunctor DA DC), G.functor.Full → G.functor.Faithful → (∀ Y : C, ∃ X : A, Nonempty (CategoryTheory.Retract Y (G.functor.obj X))) → ∀ q : Submission.Lib.HS304SheafWitt.WittGroup DA →+ Submission.Lib.HS304SheafWitt.WittGroup DC, (∀ a : DA.Form, q (Submission.Lib.HS304SheafWitt.wittClass DA a) = Submission.Lib.HS304SheafWitt.wittClass DC (G.toDualityFunctor.mapForm a)) → Submission.Lib.HS304FiniteAlgebra.HasExponentBound q 2 := by
  intro A C _ _ _ _ _ _ _ _ _ _ _ _ _ _ DA DC G hfull hfaithful hdense q hq
  letI := hfull
  have hshift : ∀ Y : C, G.functor.essImage
      (CategoryTheory.Limits.biprod Y ((CategoryTheory.shiftFunctor C (1 : ℤ)).obj Y)) :=
    Submission.Obl.hs304_dense_witt_doubling.essImage_sum_shift DA DC G hdense
  exact Submission.Obl.hs304_dense_witt_doubling.bound_of_double_lifts_and_relation_reflection
    G.toDualityFunctor q hq
    (Submission.hs304_shift_dense_double_form_lift A C DA DC G hfull hfaithful hshift)
    (Submission.hs304_shift_dense_double_relation_reflection A C DA DC G hfull hfaithful hshift)
