import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Complete
set_option linter.unusedVariables false

/-!
# `Submission.hs304_shift_dense_double_relation_reflection`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_shift_dense_double_relation_reflection`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_shift_dense_double_relation_reflection/`
belong to this obligation.
-/

theorem Submission.hs304_shift_dense_double_relation_reflection : ∀ (A C : Type 1) [CategoryTheory.Category.{1} A] [CategoryTheory.Category.{1} C] [CategoryTheory.Preadditive A] [CategoryTheory.Preadditive C] [CategoryTheory.HasShift A ℤ] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Limits.HasZeroObject A] [CategoryTheory.Limits.HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor A n).Additive] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated A] [CategoryTheory.Pretriangulated C] [CategoryTheory.Limits.HasBinaryBiproducts A] [CategoryTheory.Limits.HasBinaryBiproducts C] (DA : Submission.Lib.HS304SheafWitt.Duality A) (DC : Submission.Lib.HS304SheafWitt.Duality C) (G : Submission.Lib.HS304SheafWitt.ExactDualityFunctor DA DC), G.functor.Full → G.functor.Faithful → (∀ Y : C, G.functor.essImage (CategoryTheory.Limits.biprod Y ((CategoryTheory.shiftFunctor C (1 : ℤ)).obj Y))) → ∀ z : FreeAbelianGroup DA.Form, FreeAbelianGroup.map G.toDualityFunctor.mapForm z ∈ Submission.Lib.HS304SheafWitt.wittRelations DC → 2 • z ∈ Submission.Lib.HS304SheafWitt.wittRelations DA := by
  intro A C
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro DA DC G hfull hfaithful hdense z hz
  exact Submission.Obl.hs304_shift_dense_double_relation_reflection.double_relation_reflection
    G hfull hfaithful hdense z hz
