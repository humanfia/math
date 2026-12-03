-- Adapted from this LOT tree, o238, sessions x0851/x0928, commit 9a2549d286d6, Submission/Obl/hs304_localization_sublagrangian_reduction/SplitReduction.lean.
-- Original attribution comments are retained below.
import Submission.Obl.hs304_open_support_witt_exactness.Residual.Surgery
import Submission.Obl.hs304_open_support_witt_exactness.Residual.IsotropicPreparation
import Submission.Obl.hs304_open_support_witt_exactness.Residual.IsotropicLift

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_open_support_witt_exactness.Residual

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Submission.Lib.HS304SheafWitt

universe u v u' v'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C] [Linear ℚ C]
  {B : Type u'} [Category.{v'} B] [Preadditive B] [HasShift B ℤ]
  [HasZeroObject B] [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated B] [HasBinaryBiproducts B]
  {D : Duality C} {E : Duality B}

/-- A split localized lagrangian whose object lifts gives an actual killed
representative of the original native integral Witt class. -/
theorem killed_representative_of_split_lagrangian
    (F : ExactDualityFunctor D E)
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    [F.functor.IsLocalization W] (hD : D.IsExact) (A : D.Form) (L : C)
    (Q : (F.toDualityFunctor.mapForm A).Lagrangian)
    (e : F.functor.obj L ≅ Q.obj) (hQ : Q.connecting = 0) :
    ∃ K : D.Form, IsZero (F.functor.obj K.obj) ∧ wittClass D K = wittClass D A := by
  letI := F.additive
  obtain ⟨L', t, ht, hFt⟩ := exists_split_isotropic_lift F.toDualityFunctor W A L Q e hQ
  obtain ⟨M, p, k, hT⟩ := distinguished_cocone_triangle t
  obtain ⟨s, hs₂, _hs₁, hs₃⟩ := symmetric_isotropic_triangle D hD
    (Triangle.mk t p k) hT A.pairing.hom A.symmetric ht
  exact killed_form_of_symmetric_triangle F hD A t p k hT s hs₂ hs₃ hFt

end Submission.Obl.hs304_open_support_witt_exactness.Residual
