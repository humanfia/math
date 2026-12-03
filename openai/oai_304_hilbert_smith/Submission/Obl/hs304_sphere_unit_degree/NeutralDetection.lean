import Submission.Obl.hs304_sphere_unit_degree.FormSums
import Submission.Obl.hs304_sphere_unit_degree.FormPullback
import Submission.Lib.HS304CategoricalForms.NeutralForms
import Submission.Obl.hs304_shift_dense_double_relation_reflection.Lagrangian

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated.Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SemialgebraicWitt
open Submission.Obl.hs304_shift_dense_double_relation_reflection
open FormPullback

noncomputable section

variable {C B : Type*} [Category* C] [Category* B]
  [Preadditive C] [Preadditive B] [HasShift C ℤ] [HasShift B ℤ]
  [HasZeroObject C] [HasZeroObject B]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor B n).Additive]
  [Pretriangulated C] [Pretriangulated B]
  [HasBinaryBiproducts C] [HasBinaryBiproducts B]
  {D : Duality C} {E : Duality B}

local instance neutralDetectionSourceAdditive : (categoricalDuality D).functor.Additive :=
  D.additive
local instance neutralDetectionTargetAdditive : (categoricalDuality E).functor.Additive :=
  E.additive
local instance neutralDetectionSourceShift : (categoricalDuality D).functor.CommShift ℤ :=
  D.commShift
local instance neutralDetectionTargetShift : (categoricalDuality E).functor.CommShift ℤ :=
  E.commShift

theorem orthogonalSumForm_negative_neutral (A : D.Form) :
    (orthogonalSumForm A (Form.neg A)).IsNeutral :=
  ⟨nativeLagrangian _ (categoricalForm A).diagonalLagrangian⟩

/-- A common roof with equal pulled-back pairings gives an actual
isotropic graph in the difference form, before localization. -/
theorem graph_isotropic_of_equal_pullback (A A' : D.Form) {Y : C}
    (s : Y ⟶ A.obj) (t : Y ⟶ A'.obj) (h : pb A' t = pb A s) :
    pb (orthogonalSumForm A (Form.neg A')) (biprod.lift s t) = 0 := by
  have heq : pb (orthogonalSumForm A (Form.neg A')) (biprod.lift s t) =
      pb A s - pb A' t := by
    change (biprod.lift s t : Y ⟶ A.obj ⊞ A'.obj) ≫
      ((biprod.fst : A.obj ⊞ A'.obj ⟶ A.obj) ≫ A.pairing.hom ≫
          D.map (biprod.fst : A.obj ⊞ A'.obj ⟶ A.obj) +
        (biprod.snd : A.obj ⊞ A'.obj ⟶ A'.obj) ≫ (-A'.pairing.hom) ≫
          D.map (biprod.snd : A.obj ⊞ A'.obj ⟶ A'.obj)) ≫
      D.map (biprod.lift s t : Y ⟶ A.obj ⊞ A'.obj) = _
    simp only [pb, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      ← D.map_comp, biprod.lift_fst, biprod.lift_snd,
      biprod.lift_fst_assoc, biprod.lift_snd_assoc,
      Preadditive.comp_neg, Preadditive.neg_comp, sub_eq_add_neg]
  rw [heq, h, sub_self]

/-- An actual isometry after applying a duality functor makes the localized
difference form neutral, with its genuine diagonal lagrangian. -/
theorem differenceForm_map_neutral (F : ExactDualityFunctor D E)
    (A A' : D.Form)
    (e : (F.toDualityFunctor.mapForm A).Isometry (F.toDualityFunctor.mapForm A')) :
    (F.toDualityFunctor.mapForm (orthogonalSumForm A (Form.neg A'))).IsNeutral := by
  let FF := F.toDualityFunctor
  letI : (categoricalFunctor FF).functor.Additive := F.additive
  let k := (categoricalFunctor FF).mapNegativeIsometry (categoricalForm A')
  let kn : (FF.mapForm (Form.neg A')).Isometry (Form.neg (FF.mapForm A')) :=
    { iso := k.iso, preserves := k.preserves }
  let s := orthogonalSumFormIsometry
    (nativeMapOrthogonal FF F.additive (orthogonalSumForm_isSum A (Form.neg A')))
  let t := orthogonalSumMapIsometry e kn
  exact Form.isNeutral_of_isometry (formIsometrySymm (formIsometryTrans s t))
    (orthogonalSumForm_negative_neutral (FF.mapForm A'))

/-- To detect equal classes from an actual localized isometry, one only
needs to kill forms with neutral localized image. No assertion about
arbitrary zero Witt classes in the target is required. -/
theorem wittClass_eq_of_map_isometry_of_neutral_detection (F : ExactDualityFunctor D E)
    (hN : ∀ A : D.Form, (F.toDualityFunctor.mapForm A).IsNeutral → wittClass D A = 0)
    (A A' : D.Form)
    (e : (F.toDualityFunctor.mapForm A).Isometry (F.toDualityFunctor.mapForm A')) :
    wittClass D A = wittClass D A' := by
  have hz := hN _ (differenceForm_map_neutral F A A' e)
  have hsum := nativeWittClass_orthogonal D (orthogonalSumForm_isSum A (Form.neg A'))
  have hneg := nativeWittClass_opposite D (Form.isOpposite_neg A')
  rw [hsum] at hz
  have hn : wittClass D (Form.neg A') = -wittClass D A' :=
    eq_neg_of_add_eq_zero_right hneg
  rw [hn, ← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

end

end Submission.Obl.hs304_sphere_unit_degree
