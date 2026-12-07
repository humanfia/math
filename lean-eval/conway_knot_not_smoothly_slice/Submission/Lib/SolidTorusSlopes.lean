import Submission.Lib.PolyhedralTorus

/-! Angular coordinates and winding matrices on the boundary of the square solid torus. -/

noncomputable section

namespace Submission.Lib.SolidTorusSlopes

open Metric LeanEval.KnotTheory Submission.Lib.PolyhedralTorus

abbrev Angle := AddCircle (1 : ℝ)
abbrev Torus := Angle × Angle
abbrev Square := sphere (0 : ℝ × ℝ) 1

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem image_ne_zero (e : E ≃L[ℝ] F) (x : sphere (0 : E) 1) : e x.val ≠ 0 := by
  simpa using e.injective.ne (ne_of_mem_sphere x.property one_ne_zero)

private def normalize (e : E ≃L[ℝ] F) (x : sphere (0 : E) 1) : sphere (0 : F) 1 :=
  ⟨‖e x.val‖⁻¹ • e x.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (image_ne_zero e x))])⟩

private theorem normalize_continuous (e : E ≃L[ℝ] F) : Continuous (normalize e) := by
  have h := e.continuous.comp (continuous_subtype_val (p := (· ∈ sphere (0 : E) 1)))
  exact ((h.norm.inv₀ fun x => norm_ne_zero_iff.mpr (image_ne_zero e x)).smul h).subtype_mk _

private theorem normalize_inverse (e : E ≃L[ℝ] F) (x : sphere (0 : E) 1) :
    normalize e.symm (normalize e x) = x := by
  apply Subtype.ext
  change ‖e.symm (‖e x.val‖⁻¹ • e x.val)‖⁻¹ • e.symm (‖e x.val‖⁻¹ • e x.val) = x.val
  rw [map_smul, e.symm_apply_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mem_sphere_zero_iff_norm.mp x.property,
    mul_one, inv_inv, smul_inv_smul₀ (norm_ne_zero_iff.mpr (image_ne_zero e x))]

/-- Turn an angle into its direction on the horizontal or transverse square. -/
def squareParam : Angle ≃ₜ Square :=
  let e := Complex.equivRealProdCLM
  (AddCircle.homeomorphCircle one_ne_zero).trans
    { toFun := normalize e
      invFun := normalize e.symm
      left_inv := normalize_inverse e
      right_inv := normalize_inverse e.symm
      continuous_toFun := normalize_continuous e
      continuous_invFun := normalize_continuous e.symm }

/-- The first angle runs along the square core and the second around its square fiber. -/
def boundaryPoint (z : Torus) : tube :=
  let a := squareParam z.1
  let b := squareParam z.2
  let r := 2 + b.val.1
  ⟨WithLp.toLp 2 ![r * a.val.1, r * a.val.2, b.val.2], by
    have hb := mem_sphere_zero_iff_norm.mp b.property
    have hb₁ : |b.val.1| ≤ 1 := (le_max_left _ _).trans hb.le
    have hr : 0 ≤ r := by dsimp [r]; linarith [(abs_le.mp hb₁).1]
    change max |‖r • a.val‖ - 2| |b.val.2| ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mem_sphere_zero_iff_norm.mp a.property,
      mul_one, show r - 2 = b.val.1 by dsimp [r]; ring]
    exact hb.le⟩

/-- Agreement of a map of the tube with a map in the two boundary angles. -/
def IsBoundaryAction (u : tube ≃ₜ tube) (b : Torus ≃ₜ Torus) : Prop :=
  ∀ z, u (boundaryPoint z) = boundaryPoint (b z)

/-- A meridian-preserving winding matrix in longitude, meridian order. -/
def slope (e d : ℤˣ) (k : ℤ) : C(Torus, Torus) :=
  ⟨fun z => ((e : ℤ) • z.1, k • z.1 + (d : ℤ) • z.2), by fun_prop⟩

end Submission.Lib.SolidTorusSlopes
