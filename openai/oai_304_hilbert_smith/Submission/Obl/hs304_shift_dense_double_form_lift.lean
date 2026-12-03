import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_shift_dense_double_form_lift.Hyperbolic
import Submission.Obl.hs304_shift_dense_double_form_lift.Image
import Submission.Obl.hs304_compact_form_lift.FormLift
import Submission.Obl.hs304_compactification_image_descent.FaithfulImage
set_option linter.unusedVariables false
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

/-!
# `Submission.hs304_shift_dense_double_form_lift`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_shift_dense_double_form_lift`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_shift_dense_double_form_lift/`
belong to this obligation.
-/

namespace Submission.Obl.hs304_shift_dense_double_form_lift

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge

noncomputable section

universe u₁ u₂ v₁ v₂
variable {A : Type u₁} {C : Type u₂} [Category.{v₁} A] [Category.{v₂} C]
  [Preadditive A] [Preadditive C] [HasShift A ℤ] [HasShift C ℤ]
  [HasZeroObject A] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor A n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated A] [Pretriangulated C]
  [HasBinaryBiproducts A] [HasBinaryBiproducts C]

/-- Add a split hyperbolic stabilization so that the doubled form's object
is in the essential image, then lift its pairing through full faithfulness. -/
theorem double_form_lift (DA : Duality A) (DC : Duality C)
    (G : ExactDualityFunctor DA DC) (hfull : G.functor.Full) (hfaith : G.functor.Faithful)
    (hdense : ∀ Y : C, G.functor.essImage (Y ⊞ (shiftFunctor C (1 : ℤ)).obj Y))
    (b : DC.Form) : ∃ a : DA.Form,
      wittClass DC (G.toDualityFunctor.mapForm a) = 2 • wittClass DC b := by
  letI := hfull
  letI := hfaith
  letI : G.functor.Additive := G.additive
  let p := parentForm DC b
  let S := (shiftFunctor C (1 : ℤ)).obj b.obj
  let H := hyperbolic (parentDuality DC) S
  let B := sharedForm DC ((p.orthogonalSum p).orthogonalSum H)
  have hY := hdense b.obj
  have hD := Submission.Obl.hs304_compactification_image_descent.essImage_dual
    G.toDualityFunctor hY
  have hsum := essImage_biprod G.functor hY hD
  have hB : G.functor.essImage B.obj :=
    Functor.essImage.ofIso (stabilizationObjectIso (parentDuality DC) p S).symm hsum
  obtain ⟨X, ⟨e⟩⟩ := hB
  obtain ⟨a, ⟨ea⟩⟩ := Submission.Obl.hs304_compact_form_lift.exists_form_lift
    G.toDualityFunctor B X e
  refine ⟨a, (shared_class_isometry DC ea).symm.trans ?_⟩
  have horth (x y : (parentDuality DC).Form) :
      wittClass DC (sharedForm DC (x.orthogonalSum y)) =
        wittClass DC (sharedForm DC x) + wittClass DC (sharedForm DC y) :=
    shared_class_orthogonal DC (sharedForm_isOrthogonal DC x y)
  have hH : wittClass DC (sharedForm DC H) = 0 :=
    shared_class_neutral DC ⟨sharedLagrangian DC (hyperbolicLagrangian (parentDuality DC) S)⟩
  change wittClass DC (sharedForm DC ((p.orthogonalSum p).orthogonalSum H)) = _
  rw [horth, horth, hH]
  simp only [p, sharedForm_parentForm, add_zero, two_nsmul]

end
end Submission.Obl.hs304_shift_dense_double_form_lift

theorem Submission.hs304_shift_dense_double_form_lift : ∀ (A C : Type 1) [CategoryTheory.Category.{1} A] [CategoryTheory.Category.{1} C] [CategoryTheory.Preadditive A] [CategoryTheory.Preadditive C] [CategoryTheory.HasShift A ℤ] [CategoryTheory.HasShift C ℤ] [CategoryTheory.Limits.HasZeroObject A] [CategoryTheory.Limits.HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor A n).Additive] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated A] [CategoryTheory.Pretriangulated C] [CategoryTheory.Limits.HasBinaryBiproducts A] [CategoryTheory.Limits.HasBinaryBiproducts C] (DA : Submission.Lib.HS304SheafWitt.Duality A) (DC : Submission.Lib.HS304SheafWitt.Duality C) (G : Submission.Lib.HS304SheafWitt.ExactDualityFunctor DA DC), G.functor.Full → G.functor.Faithful → (∀ Y : C, G.functor.essImage (CategoryTheory.Limits.biprod Y ((CategoryTheory.shiftFunctor C (1 : ℤ)).obj Y))) → ∀ b : DC.Form, ∃ a : DA.Form, Submission.Lib.HS304SheafWitt.wittClass DC (G.toDualityFunctor.mapForm a) = 2 • Submission.Lib.HS304SheafWitt.wittClass DC b := by
  intro A C _ _ _ _ _ _ _ _ _ _ _ _ _ _ DA DC G hfull hfaith hdense b
  exact Submission.Obl.hs304_shift_dense_double_form_lift.double_form_lift DA DC G hfull hfaith hdense b
