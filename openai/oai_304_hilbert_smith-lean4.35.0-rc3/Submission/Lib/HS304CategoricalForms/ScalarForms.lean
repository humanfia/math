-- Adapted from: here:o004 (same-obligation session x0605, commit 92dcec4).
-- Adapted from same-obligation session x0605, commit 92dcec4.
import Submission.Lib.HS304CategoricalForms.NeutralForms
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-! Rescaling symmetric forms and cancelling a common nonzero endpoint scalar. -/

namespace Submission.Lib.HS304CategoricalForms

open scoped Submission.Lib.HS304CategoricalForms.Duality

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated.Opposite

universe v u w

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace Duality

/-- Linearity of the contravariant map, stated on the original hom groups. -/
class IsLinear (D : Duality C) (R : Type w) [Semiring R] [CategoryTheory.Linear R C] : Prop where
  map_smul : ∀ {X Y : C} (r : R) (f : X ⟶ Y), D.map (r • f) = r • D.map f

variable {R : Type w} [Field R] [CategoryTheory.Linear R C]

/-- Scalar multiplication by a nonzero field element as a categorical isomorphism. -/
def scalarIso (r : R) (hr : r ≠ 0) (X : C) : X ≅ X where
  hom := r • 𝟙 X
  inv := r⁻¹ • 𝟙 X
  hom_inv_id := by simp [smul_smul, hr]
  inv_hom_id := by simp [smul_smul, hr]

namespace Form

variable {D : Duality C} [D.IsLinear R] (A : D.Form)

theorem scalar_selfAdjoint (r : R) : A.SelfAdjoint (r • 𝟙 A.obj) := by
  change (r • 𝟙 A.obj) ≫ A.pairing.hom = A.pairing.hom ≫ D.map (r • 𝟙 A.obj)
  rw [IsLinear.map_smul]
  simp

/-- Multiplication of the pairing by a nonzero scalar. -/
def scale (r : R) (hr : r ≠ 0) : D.Form :=
  A.twist (scalarIso r hr A.obj) (A.scalar_selfAdjoint r)

@[simp] theorem scale_obj (r : R) (hr : r ≠ 0) : (A.scale r hr).obj = A.obj := rfl

@[simp] theorem scale_pairing_hom (r : R) (hr : r ≠ 0) :
    (A.scale r hr).pairing.hom = r • A.pairing.hom := by
  simp [scale, twist, scalarIso]

@[simp] theorem scale_pairing_inv (r : R) (hr : r ≠ 0) :
    (A.scale r hr).pairing.inv = r⁻¹ • A.pairing.inv := by
  simp [scale, twist, scalarIso]

/-- A square scalar is removed by multiplying the underlying object by its root. -/
def scale_square_isometry (r : R) (hr : r ≠ 0) :
    (A.scale (r * r) (mul_ne_zero hr hr)).Isometry A where
  iso := scalarIso r hr A.obj
  preserves := by
    rw [scale_pairing_hom]
    change (r • 𝟙 A.obj) ≫ A.pairing.hom ≫ D.map (r • 𝟙 A.obj) = (r * r) • A.pairing.hom
    rw [IsLinear.map_smul]
    simp [smul_smul]

/-- Any positive real rescaling is an isometry of symmetric forms. -/
noncomputable def scale_positive_isometry [CategoryTheory.Linear ℝ C] [D.IsLinear ℝ]
    (r : ℝ) (hr : 0 < r) : (A.scale r hr.ne').Isometry A := by
  let s := Real.sqrt r
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hsq : s * s = r := Real.mul_self_sqrt hr.le
  simpa only [hsq] using A.scale_square_isometry s hs

/-- A negative scalar gives the negative form. -/
noncomputable def scale_negative_isometry [D.functor.Additive]
    [CategoryTheory.Linear ℝ C] [D.IsLinear ℝ]
    (r : ℝ) (hr : r < 0) : (A.scale r hr.ne).Isometry A.neg where
  iso := scalarIso (Real.sqrt (-r)) (Real.sqrt_pos.mpr (neg_pos.mpr hr)).ne' A.obj
  preserves := by
    rw [scale_pairing_hom]
    change (Real.sqrt (-r) • 𝟙 A.obj) ≫ (-A.pairing.hom) ≫
      D.map (Real.sqrt (-r) • 𝟙 A.obj) = r • A.pairing.hom
    rw [IsLinear.map_smul]
    simp only [D.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      Category.comp_id, smul_smul, Real.mul_self_sqrt (neg_nonneg.mpr hr.le)]
    simp

end Form
end Duality

section RealClasses

variable [HasBinaryBiproducts C] [CategoryTheory.Linear ℝ C]
  {D : Duality C} [D.functor.Additive] [D.IsLinear ℝ]

namespace Duality.Form

variable (A : D.Form)

theorem formClass_scale_positive (r : ℝ) (hr : 0 < r) :
    formClass D (A.scale r hr.ne') = formClass D A :=
  formClass_isometry D (A.scale_positive_isometry r hr)

theorem formClass_scale_negative (r : ℝ) (hr : r < 0) :
    formClass D (A.scale r hr.ne) = -formClass D A := by
  rw [formClass_isometry D (A.scale_negative_isometry r hr), formClass_negative]

variable [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [D.functor.CommShift ℤ] [D.Exact]

theorem wittClass_scale_positive (r : ℝ) (hr : 0 < r) :
    wittClass D (A.scale r hr.ne') = wittClass D A :=
  wittClass_isometry D (A.scale_positive_isometry r hr)

theorem wittClass_scale_negative (r : ℝ) (hr : r < 0) :
    wittClass D (A.scale r hr.ne) = -wittClass D A := by
  rw [wittClass_isometry D (A.scale_negative_isometry r hr), wittClass_negative]

/-- Opposite endpoint forms with a common nonzero real coefficient give
the same integral Witt class. No rationalization is needed. -/
theorem wittClass_eq_of_neutral_scaled_sum (B : D.Form) (r : ℝ) (hr : r ≠ 0)
    (hN : ((A.scale r hr).orthogonalSum (B.scale (-r) (neg_ne_zero.mpr hr))).IsNeutral) :
    wittClass D A = wittClass D B := by
  have hz := wittClass_neutral D _ hN
  rw [wittClass_orthogonal] at hz
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · rw [A.wittClass_scale_negative r hneg,
      B.wittClass_scale_positive (-r) (neg_pos.mpr hneg)] at hz
    exact neg_add_eq_zero.mp hz
  · rw [A.wittClass_scale_positive r hpos,
      B.wittClass_scale_negative (-r) (neg_neg_of_pos hpos)] at hz
    exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hz)

end Duality.Form
end RealClasses

end Submission.Lib.HS304CategoricalForms
