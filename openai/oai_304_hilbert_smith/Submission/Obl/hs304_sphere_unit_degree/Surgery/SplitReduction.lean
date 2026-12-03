import Submission.Obl.hs304_sphere_unit_degree.Surgery.IsotropicLift
import Submission.Obl.hs304_sphere_unit_degree.Surgery.GraphStabilization
import Submission.Obl.hs304_sphere_unit_degree.Surgery.SelfdualTriangles
import Submission.Obl.hs304_sphere_unit_degree.Surgery.Surgery

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_sphere_unit_degree.Surgery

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

/-- A split localized lagrangian on an image object gives an actual killed
representative. This uses only the concrete isotropic-lift and surgery
constructions, without an arbitrary Witt-kernel theorem. -/
theorem killed_form_of_split_lagrangian (F : ExactDualityFunctor D E)
    (hD : D.IsExact) (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    [F.functor.IsLocalization W] (A : D.Form) (L : C)
    (Q : (F.toDualityFunctor.mapForm A).Lagrangian)
    (e : F.functor.obj L ≅ Q.obj) (hQ : Q.connecting = 0) :
    ∃ K : D.Form, IsZero (F.functor.obj K.obj) ∧ wittClass D K = wittClass D A := by
  letI : F.functor.Additive := F.additive
  obtain ⟨L', i, hi, hL⟩ :=
    exists_split_isotropic_lift F.toDualityFunctor W A L Q e hQ
  obtain ⟨M, j, k, hT⟩ := distinguished_cocone_triangle i
  obtain ⟨s, hs₂, _hs₁, hs₃⟩ := symmetric_isotropic_triangle D hD
    (Triangle.mk i j k) hT A.pairing.hom A.symmetric hi
  exact killed_form_of_symmetric_triangle F hD A i j k hT s hs₂ hs₃ hL

/-- Actual isometries after localization are detected once actual forms
with killed object vanish. The localized difference has a split graph
lagrangian whose object is already in the image. -/
theorem wittClass_eq_of_map_isometry_of_killed_vanishing
    (F : ExactDualityFunctor D E) (hD : D.IsExact)
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    [F.functor.IsLocalization W]
    (hK : ∀ K : D.Form, IsZero (F.functor.obj K.obj) → wittClass D K = 0)
    (A A' : D.Form)
    (e : (F.toDualityFunctor.mapForm A).Isometry (F.toDualityFunctor.mapForm A')) :
    wittClass D A = wittClass D A' := by
  letI : F.functor.Additive := F.additive
  let S := Form.orthSum A (Form.neg A')
  let Q := imageDifferenceLagrangian F.toDualityFunctor e
  obtain ⟨K, hK₀, hKS⟩ := killed_form_of_split_lagrangian F hD W S A.obj Q
    (Iso.refl _) (imageDifferenceLagrangian_connecting F.toDualityFunctor e)
  have hS : wittClass D S = 0 := hKS.symm.trans (hK K hK₀)
  change wittClass D (Form.orthSum A (Form.neg A')) = 0 at hS
  rw [wittClass_orthSum, wittClass_neg, ← sub_eq_add_neg] at hS
  exact sub_eq_zero.mp hS

end Submission.Obl.hs304_sphere_unit_degree.Surgery
