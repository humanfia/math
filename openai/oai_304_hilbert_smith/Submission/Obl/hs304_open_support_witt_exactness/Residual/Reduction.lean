-- Adapted from this LOT tree, o238, sessions x0851/x0928, commit 9a2549d286d6, Submission/Obl/hs304_localization_sublagrangian_reduction/Reduction.lean.
-- Original attribution comments are retained below.
import Submission.Obl.hs304_open_support_witt_exactness.Residual.SplitReduction
import Submission.Obl.hs304_open_support_witt_exactness.Residual.GraphStabilization

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_open_support_witt_exactness.Residual

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C] [Linear ℚ C]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] [HasBinaryBiproducts B]
  {D : Duality C} {E : Duality B}

/-- Neutral lifting and split symmetric surgery give an actual killed
representative, while all class identities remain in the native integral
Witt group. -/
theorem killed_representative_of_neutral_image
    (F : ExactDualityFunctor D E)
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    [F.functor.IsLocalization W] (hD : D.IsExact)
    (hLift : ∀ N : E.Form, N.IsNeutral → ∃ M : D.Form,
      M.IsNeutral ∧ Nonempty ((F.toDualityFunctor.mapForm M).Isometry N))
    (A : D.Form) (hA : (F.toDualityFunctor.mapForm A).IsNeutral) :
    ∃ K : D.Form, IsZero (F.functor.obj K.obj) ∧ wittClass D K = wittClass D A := by
  letI := F.additive
  obtain ⟨M, hM, ⟨e⟩⟩ := hLift _ hA
  let S := Form.orthSum A (Form.neg M)
  let Q := imageDifferenceLagrangian F.toDualityFunctor (Form.Isometry.symm e)
  obtain ⟨K, hK, hclass⟩ := killed_representative_of_split_lagrangian F W hD S A.obj Q
    (Iso.refl _) rfl
  exact ⟨K, hK, hclass.trans (neutral_difference_class A M hM)⟩

end Submission.Obl.hs304_open_support_witt_exactness.Residual
