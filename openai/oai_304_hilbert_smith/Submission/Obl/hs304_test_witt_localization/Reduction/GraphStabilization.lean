-- Adapted from LOT tree oai_304_hilbert_smith, obligation o238, session x0851,
-- commit d8a80319012a12eaf8b3472bda8bc7309a5ba842, file Submission/Obl/hs304_localization_sublagrangian_reduction/GraphStabilization.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Lib.HS304WittBridge
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Functor

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_test_witt_localization.Reduction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304WittBridge.Witt.SharedBridge
open scoped Submission.Lib.HS304WittBridge.Witt.SharedBridge
open Submission.Obl.hs304_shift_dense_double_relation_reflection

universe u v u' v'

noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C] {D : Duality C}

/-- The graph of an isometry is a split lagrangian in the difference form. -/
def graphLagrangian {A M : D.Form} (e : A.Isometry M) :
    (Form.orthSum A (Form.neg M)).Lagrangian := by
  let L : (Form.orthSum A (Form.neg A)).Lagrangian :=
    sharedLagrangian D (parentForm D A).diagonalLagrangian
  exact Form.Lagrangian.ofIsometry L
    (Form.Isometry.sum (Form.Isometry.refl A) (Form.Isometry.neg e))

theorem graphLagrangian_connecting {A M : D.Form} (e : A.Isometry M) :
    (graphLagrangian e).connecting = 0 := rfl

theorem graphLagrangian_obj {A M : D.Form} (e : A.Isometry M) :
    (graphLagrangian e).obj = A.obj := rfl

/-- Subtracting a neutral source form preserves the native integral class. -/
theorem neutral_difference_class (A M : D.Form) (hM : M.IsNeutral) :
    wittClass D (Form.orthSum A (Form.neg M)) = wittClass D A := by
  rw [wittClass_orthSum, wittClass_neg, wittClass_eq_zero_of_isNeutral hM,
    neg_zero, add_zero]

variable {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] [HasBinaryBiproducts B] {E : Duality B}

/-- An isometry to an image form gives a split lagrangian in the image of
the source difference form. Its lagrangian object is itself in the image. -/
def imageDifferenceLagrangian (F : DualityFunctor D E) [F.functor.Additive]
    {A M : D.Form} (e : (F.mapForm A).Isometry (F.mapForm M)) :
    (F.mapForm (Form.orthSum A (Form.neg M))).Lagrangian := by
  let n : (F.mapForm (Form.neg M)).Isometry (Form.neg (F.mapForm M)) :=
    sharedIsometry E ((parentFunctor F).mapNegativeIsometry (parentForm D M))
  let s := Form.Isometry.trans (mapOrthSumIsometry F A (Form.neg M))
    (Form.Isometry.sum (Form.Isometry.refl (F.mapForm A)) n)
  exact Form.Lagrangian.ofIsometry (graphLagrangian e) (Form.Isometry.symm s)

theorem imageDifferenceLagrangian_connecting
    (F : DualityFunctor D E) [F.functor.Additive]
    {A M : D.Form} (e : (F.mapForm A).Isometry (F.mapForm M)) :
    (imageDifferenceLagrangian F e).connecting = 0 := rfl

theorem imageDifferenceLagrangian_obj
    (F : DualityFunctor D E) [F.functor.Additive]
    {A M : D.Form} (e : (F.mapForm A).Isometry (F.mapForm M)) :
    (imageDifferenceLagrangian F e).obj = F.functor.obj A.obj := rfl

end
end Submission.Obl.hs304_test_witt_localization.Reduction
