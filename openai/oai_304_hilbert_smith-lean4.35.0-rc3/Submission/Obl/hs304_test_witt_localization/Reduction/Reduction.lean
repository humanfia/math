-- Adapted from LOT tree oai_304_hilbert_smith, obligation o238, session x0851,
-- commit d8a80319012a12eaf8b3472bda8bc7309a5ba842, file Submission/Obl/hs304_localization_sublagrangian_reduction/Reduction.lean.
-- Original same-tree source credits below are retained unchanged.
import Submission.Obl.hs304_test_witt_localization.Reduction.Surgery
import Submission.Obl.hs304_test_witt_localization.Reduction.IsotropicLift
import Submission.Obl.hs304_test_witt_localization.Reduction.IsotropicPreparation
import Submission.Obl.hs304_test_witt_localization.Reduction.GraphStabilization

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_test_witt_localization.Reduction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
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

/-- Clear a split localized lagrangian, complete its actual isotropic lift,
and perform the symmetric triangle surgery. -/
theorem split_lagrangian_reduction (F : ExactDualityFunctor D E) (hD : D.IsExact)
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    [F.functor.IsLocalization W] (A : D.Form) (L : C)
    (Q : (F.toDualityFunctor.mapForm A).Lagrangian) (e : F.functor.obj L ≅ Q.obj)
    (hQ : Q.connecting = 0) :
    ∃ K : D.Form, IsZero (F.functor.obj K.obj) ∧ wittClass D K = wittClass D A := by
  let : F.functor.Additive := F.additive
  obtain ⟨L', i, hi, hL⟩ := exists_split_isotropic_lift F.toDualityFunctor W A L Q e hQ
  obtain ⟨M, j, k, hT⟩ := distinguished_cocone_triangle i
  let T := Triangle.mk i j k
  obtain ⟨s, hs₂, hs₁, hs₃⟩ :=
    symmetric_isotropic_triangle D hD T hT A.pairing.hom A.symmetric hi
  exact killed_form_of_symmetric_triangle F hD A i j k hT s hs₂ hs₃ hL

/-- Neutral lifting reduces arbitrary neutral images to the split graph
case while preserving the original integral source Witt class. -/
theorem localization_reduction_of_neutral_lifting
    (F : ExactDualityFunctor D E) (hD : D.IsExact)
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    [F.functor.IsLocalization W]
    (liftNeutral : ∀ N : E.Form, N.IsNeutral →
      ∃ M : D.Form, M.IsNeutral ∧ Nonempty ((F.toDualityFunctor.mapForm M).Isometry N))
    (A : D.Form) (hA : (F.toDualityFunctor.mapForm A).IsNeutral) :
    ∃ K : D.Form, IsZero (F.functor.obj K.obj) ∧ wittClass D K = wittClass D A := by
  let : F.functor.Additive := F.additive
  obtain ⟨M, hM, ⟨e⟩⟩ := liftNeutral (F.toDualityFunctor.mapForm A) hA
  let S := Form.orthSum A (Form.neg M)
  let Q := imageDifferenceLagrangian F.toDualityFunctor (Form.Isometry.symm e)
  obtain ⟨K, hK, hclass⟩ := split_lagrangian_reduction F hD W S A.obj Q
    (Iso.refl _) rfl
  exact ⟨K, hK, hclass.trans (neutral_difference_class A M hM)⟩

end Submission.Obl.hs304_test_witt_localization.Reduction
