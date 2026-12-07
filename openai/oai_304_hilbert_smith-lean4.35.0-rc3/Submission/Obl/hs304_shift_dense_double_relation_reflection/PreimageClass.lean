import Submission.Obl.hs304_shift_dense_double_relation_reflection.Functor

/-!
# Source Witt classes of lifted target forms

Let `G` be a full faithful duality functor. A target form whose underlying
object lies in the essential image of `G` has a lift (`liftForm`, from
x0640's DenseDoubling development on o173), unique up to isometry by
`reflectIsometry`. Its source Witt class `preimageClass`

* equals `wittClass DA a` whenever the target form is isometric to `G a`;
* respects isometries, orthogonal sums and negatives;
* vanishes when the target form has a lagrangian whose object lies in the
  essential image (for exact `G`, by `reflectLagrangian`).

We also record that the essential image of `G` is closed under duality.
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_shift_dense_double_relation_reflection

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open Submission.Lib.HS304SheafWitt

noncomputable section

universe v₁ u₁ v₂ u₂

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A] [HasShift A ℤ]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [HasShift C ℤ]
  {DA : Duality A} {DC : Duality C}

/-- The essential image of a duality functor is closed under the duality. -/
theorem essImage_dual (G : DualityFunctor DA DC) {Y : C} (hY : G.functor.essImage Y) :
    G.functor.essImage (DC.obj Y) :=
  ⟨DA.obj hY.witness, ⟨G.compare hY.witness ≪≫ Dual.mapIso DC hY.getIso.symm⟩⟩

/-- An additive duality functor carries negative forms to negative forms. -/
def mapNegIsometry (G : DualityFunctor DA DC) [G.functor.Additive] (a : DA.Form) :
    (G.mapForm (Form.neg a)).Isometry (Form.neg (G.mapForm a)) where
  iso := Iso.refl _
  preserves := by
    change 𝟙 _ ≫ (-(G.functor.map a.pairing.hom ≫ (G.compare a.obj).hom)) ≫ DC.map (𝟙 _) =
      G.functor.map (-a.pairing.hom) ≫ (G.compare a.obj).hom
    rw [Duality.map_id, Category.id_comp, Category.comp_id, G.functor.map_neg,
      Preadditive.neg_comp]

section Preimage

variable (G : DualityFunctor DA DC) [G.functor.Full] [G.functor.Faithful]

/-- The chosen lift of a target form whose object lies in the essential image. -/
def preimageForm (y : DC.Form) (hy : G.functor.essImage y.obj) : DA.Form :=
  liftForm G y hy.witness hy.getIso

/-- The image of the chosen lift is isometric to the given target form. -/
def preimageFormIsometry (y : DC.Form) (hy : G.functor.essImage y.obj) :
    (G.mapForm (preimageForm G y hy)).Isometry y :=
  liftFormIsometry G y hy.witness hy.getIso

/-- The chosen lift is isometric to every source form with an isometric image. -/
def preimageFormReflect {a : DA.Form} {y : DC.Form} (hy : G.functor.essImage y.obj)
    (f : (G.mapForm a).Isometry y) : (preimageForm G y hy).Isometry a :=
  reflectIsometry G (Form.Isometry.trans (preimageFormIsometry G y hy) (Form.Isometry.symm f))

/-- Lifts of isometric target forms are isometric. -/
def preimageFormIsometryOfIsometry {y y' : DC.Form} (hy : G.functor.essImage y.obj)
    (hy' : G.functor.essImage y'.obj) (f : y.Isometry y') :
    (preimageForm G y hy).Isometry (preimageForm G y' hy') :=
  preimageFormReflect G hy
    (Form.Isometry.trans (preimageFormIsometry G y' hy') (Form.Isometry.symm f))

section Witt

variable [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [HasBinaryBiproducts A]

/-- The source Witt class of a target form whose object lies in the essential image. -/
def preimageClass (y : DC.Form) (hy : G.functor.essImage y.obj) : WittGroup DA :=
  wittClass DA (preimageForm G y hy)

theorem preimageClass_eq_of_isometry {a : DA.Form} {y : DC.Form}
    (hy : G.functor.essImage y.obj) (f : (G.mapForm a).Isometry y) :
    preimageClass G y hy = wittClass DA a :=
  wittClass_eq_of_isometry (preimageFormReflect G hy f)

theorem preimageClass_mapForm (a : DA.Form) (h : G.functor.essImage (G.mapForm a).obj) :
    preimageClass G (G.mapForm a) h = wittClass DA a :=
  preimageClass_eq_of_isometry G h (Form.Isometry.refl _)

theorem preimageClass_isometry {y y' : DC.Form} (hy : G.functor.essImage y.obj)
    (hy' : G.functor.essImage y'.obj) (f : y.Isometry y') :
    preimageClass G y hy = preimageClass G y' hy' :=
  preimageClass_eq_of_isometry G hy
    (Form.Isometry.trans (preimageFormIsometry G y' hy') (Form.Isometry.symm f))

theorem preimageClass_orthSum [HasBinaryBiproducts C] [G.functor.Additive] {y y' : DC.Form}
    (hy : G.functor.essImage y.obj) (hy' : G.functor.essImage y'.obj)
    (h : G.functor.essImage (Form.orthSum y y').obj) :
    preimageClass G (Form.orthSum y y') h = preimageClass G y hy + preimageClass G y' hy' := by
  rw [preimageClass_eq_of_isometry G h (Form.Isometry.trans (mapOrthSumIsometry G _ _)
    (Form.Isometry.sum (preimageFormIsometry G y hy) (preimageFormIsometry G y' hy')))]
  exact wittClass_orthSum _ _

theorem preimageClass_neg [G.functor.Additive] {y : DC.Form} (hy : G.functor.essImage y.obj)
    (h : G.functor.essImage (Form.neg y).obj) :
    preimageClass G (Form.neg y) h = -preimageClass G y hy := by
  rw [preimageClass_eq_of_isometry G h (Form.Isometry.trans (mapNegIsometry G _)
    (Form.Isometry.neg (preimageFormIsometry G y hy)))]
  exact wittClass_neg _

end Witt

end Preimage

section Lagrangian

variable [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A]
  [HasBinaryBiproducts A]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (G : ExactDualityFunctor DA DC) [G.functor.Full] [G.functor.Faithful]

omit [HasBinaryBiproducts A] in
/-- The chosen lift of a target form with a lagrangian in the essential image is neutral. -/
theorem preimageForm_isNeutral {y : DC.Form} (hy : G.functor.essImage y.obj)
    (L : y.Lagrangian) (hL : G.functor.essImage L.obj) :
    (preimageForm G.toDualityFunctor y hy).IsNeutral :=
  ⟨reflectLagrangian G
    (Form.Lagrangian.ofIsometry L (Form.Isometry.symm (preimageFormIsometry G.toDualityFunctor y hy)))
    hL.witness hL.getIso⟩

/-- A target form with a lagrangian in the essential image has zero source class. -/
theorem preimageClass_lagrangian {y : DC.Form} (hy : G.functor.essImage y.obj)
    (L : y.Lagrangian) (hL : G.functor.essImage L.obj) :
    preimageClass G.toDualityFunctor y hy = 0 :=
  wittClass_eq_zero_of_isNeutral (preimageForm_isNeutral G hy L hL)

end Lagrangian

end
end Submission.Obl.hs304_shift_dense_double_relation_reflection
