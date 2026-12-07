-- Adapted from this LOT tree, obligation o215, session x0775, commit 9ea454d.
-- Original source: Submission/Obl/hs304_canonical_orbit_spectral_forms/ComplexPlane.lean.
-- Earlier source attributions are retained below.
-- Adapted from this LOT tree, o166/x0611, commit b60178b,
-- Submission/Obl/hs304_concrete_character_measures/ComplexPlane.lean.
import Mathlib
import Submission.Lib.HS304CategoricalForms.ScalarForms
import Submission.Lib.HS304CategoricalForms.ProjectorSum

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_native_character_projectors_of_generator

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304CategoricalForms

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  [Linear ℝ C] {D : Duality C} [D.functor.Additive] [D.IsLinear ℝ]
  (A : D.Form)

/-- Multiplication by the imaginary unit on the orthogonal coefficient plane. -/
noncomputable def planeJ : A.obj ⊞ A.obj ⟶ A.obj ⊞ A.obj :=
  biprod.lift (-biprod.snd) biprod.fst

omit [Linear ℝ C] [D.functor.Additive] [D.IsLinear ℝ] in
theorem planeJ_squared : planeJ A ≫ planeJ A = -𝟙 (A.obj ⊞ A.obj) := by
  apply biprod.hom_ext <;> simp [planeJ, Preadditive.comp_neg]

omit [Linear ℝ C] [D.IsLinear ℝ] in
theorem planeJ_preserves :
    planeJ A ≫ (A.orthogonalSum A).pairing.hom ≫ D.map (planeJ A) =
      (A.orthogonalSum A).pairing.hom := by
  rw [A.orthogonal_pairing_eval A]
  simp only [planeJ, biprod.lift_fst, biprod.lift_snd,
    Preadditive.neg_comp, Duality.Form.map_neg, Preadditive.comp_neg, neg_neg]
  exact add_comm _ _

/-- The scalar matrix for multiplication by a complex number, with its
real and imaginary coefficients kept visible. -/
noncomputable def planeScalar (a b : ℝ) : A.obj ⊞ A.obj ⟶ A.obj ⊞ A.obj :=
  a • 𝟙 _ + b • planeJ A

omit [D.functor.Additive] [D.IsLinear ℝ] in
theorem planeScalar_inverse (a b : ℝ) (hab : a * a + b * b = 1) :
    planeScalar A a b ≫ planeScalar A a (-b) = 𝟙 (A.obj ⊞ A.obj) := by
  simp only [planeScalar, Preadditive.add_comp, Preadditive.comp_add,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
    planeJ_squared, smul_neg]
  match_scalars <;> nlinarith [hab]

noncomputable def planeScalarIso (a b : ℝ) (hab : a * a + b * b = 1) :
    A.obj ⊞ A.obj ≅ A.obj ⊞ A.obj where
  hom := planeScalar A a b
  inv := planeScalar A a (-b)
  hom_inv_id := planeScalar_inverse A a b hab
  inv_hom_id := by
    have hab' : a * a + (-b) * (-b) = 1 := by nlinarith [hab]
    simpa only [neg_neg] using planeScalar_inverse A a (-b) hab'

theorem planeScalar_preserves (a b : ℝ) (hab : a * a + b * b = 1) :
    planeScalar A a b ≫ (A.orthogonalSum A).pairing.hom ≫ D.map (planeScalar A a b) =
      (A.orthogonalSum A).pairing.hom := by
  rw [A.orthogonal_pairing_eval A]
  change _ = biprod.fst ≫ A.pairing.hom ≫ D.map biprod.fst +
    biprod.snd ≫ A.pairing.hom ≫ D.map biprod.snd
  simp only [planeScalar, planeJ, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.neg_comp, Preadditive.comp_neg, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, biprod.lift_fst, biprod.lift_snd,
    Duality.Form.map_add, Duality.Form.map_neg, Duality.IsLinear.map_smul]
  match_scalars <;> nlinarith [hab]

/-- Unit complex coefficient matrices preserve the orthogonal double of
every real symmetric form, including a negative orientation form. -/
noncomputable def planeScalarIsometry (a b : ℝ) (hab : a * a + b * b = 1) :
    (A.orthogonalSum A).Isometry (A.orthogonalSum A) where
  iso := planeScalarIso A a b hab
  preserves := planeScalar_preserves A a b hab

noncomputable def planeCircleIsometry (z : Circle) :
    (A.orthogonalSum A).Isometry (A.orthogonalSum A) :=
  planeScalarIsometry A (z : ℂ).re (z : ℂ).im (by
    simpa only [Complex.normSq_apply] using Circle.normSq_coe z)

end Submission.Obl.hs304_native_character_projectors_of_generator
