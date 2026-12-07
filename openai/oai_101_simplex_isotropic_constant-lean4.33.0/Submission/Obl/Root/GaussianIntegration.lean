import Mathlib

/-!
# Gaussian integration by parts for compactly supported tests

The kernel version is independent of any choice of normalization for Lebesgue measure.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace Submission.Obl.Root

noncomputable def gaussianKernel {E : Type*} [SeminormedAddCommGroup E] (x : E) : ℝ :=
  Real.exp (-‖x‖ ^ 2 / 2)

lemma gaussianKernel_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    HasFDerivAt (gaussianKernel : E → ℝ) (-gaussianKernel x • innerSL ℝ x) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.neg.mul_const ((2 : ℝ)⁻¹)).exp
  convert h using 1
  · ext y
    simp [gaussianKernel, div_eq_mul_inv]
  · ext y
    simp [gaussianKernel, smul_eq_mul, innerSL_apply_apply,
      div_eq_mul_inv]

lemma gaussianKernel_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x v : E) :
    fderiv ℝ (gaussianKernel : E → ℝ) x v = -gaussianKernel x * ⟪x, v⟫ := by
  rw [(gaussianKernel_hasFDerivAt x).fderiv]
  rfl

/-- Directional Gaussian integration by parts against an unnormalized density. -/
theorem gaussianKernel_integration_by_parts {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (g : E → ℝ)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (v : E) :
    (∫ x, gaussianKernel x * fderiv ℝ g x v ∂μ) =
      ∫ x, ⟪x, v⟫ * gaussianKernel x * g x ∂μ := by
  have hkc : Continuous (gaussianKernel : E → ℝ) := by unfold gaussianKernel; fun_prop
  have hkd : Continuous (fun x => fderiv ℝ (gaussianKernel : E → ℝ) x v) := by
    simp only [gaussianKernel_fderiv]
    exact hkc.neg.mul (by fun_prop)
  have hgd : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h1 : Integrable (fun x => fderiv ℝ (gaussianKernel : E → ℝ) x v * g x) μ :=
    (hkd.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have h2 : Integrable (fun x => gaussianKernel x * fderiv ℝ g x v) μ :=
    (hkc.mul hgd).integrable_of_hasCompactSupport (hgc.fderiv_apply ℝ v).mul_left
  have h3 : Integrable (fun x => gaussianKernel x * g x) μ :=
    (hkc.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x _ => (gaussianKernel_hasFDerivAt x).differentiableAt)
    (fun x _ => (hg.differentiable (by norm_num)).differentiableAt)
  rw [h]
  simp only [gaussianKernel_fderiv, neg_mul, integral_neg, neg_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

/-- The normalization constant does not affect Gaussian integration by parts. -/
theorem gaussianKernel_scaled_integration_by_parts {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (c : ℝ) (g : E → ℝ)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (v : E) :
    (∫ x, (c * gaussianKernel x) * fderiv ℝ g x v ∂μ) =
      ∫ x, (c * gaussianKernel x) * (⟪x, v⟫ * g x) ∂μ := by
  simp_rw [mul_assoc]
  rw [integral_const_mul, integral_const_mul, gaussianKernel_integration_by_parts μ g hg hgc v]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  ring

end Submission.Obl.Root
