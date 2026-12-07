/-
Adapted from: here:o012
Original proofs by session x0041.
-/

import Submission.Lib.GaussianStein.GaussianIntegration
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Submission.Lib.GaussianStein

open MeasureTheory ProbabilityTheory Set

/-- A primitive representation of the standard Gaussian distribution function. -/
theorem standardGaussian_cdf_integral (x : ℝ) :
    cdf (gaussianReal 0 1) x = ∫ y in Iic x, gaussianPDFReal 0 1 y := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal]
  exact integral_nonneg (fun y => gaussianPDFReal_nonneg 0 1 y)

set_option backward.isDefEq.respectTransparency false in
/-- The standard Gaussian distribution function has its density as derivative. -/
theorem hasDerivAt_standardGaussian_cdf (x : ℝ) :
    HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 x) x := by
  have hcont : Continuous (gaussianPDFReal 0 1) :=
    continuous_iff_continuousAt.mpr (fun y => (hasDerivAt_standardGaussianPDF y).continuousAt)
  have heq : cdf (gaussianReal 0 1) = fun y =>
      cdf (gaussianReal 0 1) 0 + ∫ z in (0 : ℝ)..y, gaussianPDFReal 0 1 z := by
    funext y
    rw [standardGaussian_cdf_integral, standardGaussian_cdf_integral]
    have h := intervalIntegral.integral_Iic_sub_Iic
      ((integrable_gaussianPDFReal 0 1).integrableOn (s := Iic (0 : ℝ)))
      ((integrable_gaussianPDFReal 0 1).integrableOn (s := Iic y))
    linarith
  rw [heq]
  convert! (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_add
    (cdf (gaussianReal 0 1) 0) using 1

/-- A bounded Gaussian Stein antiderivative of the centered Gaussian CDF. -/
noncomputable def cdfSteinKernel (x : ℝ) : ℝ :=
  (cdf (gaussianReal 0 1) x * (1 - cdf (gaussianReal 0 1) x)) /
    (2 * gaussianPDFReal 0 1 x)

/-- The Stein differential equation for the centered CDF. -/
theorem hasDerivAt_cdfSteinKernel (x : ℝ) :
    HasDerivAt cdfSteinKernel
      (x * cdfSteinKernel x - (cdf (gaussianReal 0 1) x - 1 / 2)) x := by
  have hp : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  have hF := hasDerivAt_standardGaussian_cdf x
  have hd := (hF.mul ((hasDerivAt_const x 1).sub hF)).div
    ((hasDerivAt_standardGaussianPDF x).const_mul 2) (mul_ne_zero (by norm_num) hp)
  change HasDerivAt cdfSteinKernel _ x at hd
  convert hd using 1
  dsimp [cdfSteinKernel]
  field_simp
  <;> ring

/-- A Chernoff bound on the lower standard Gaussian tail. -/
theorem standardGaussian_cdf_le_exp {x : ℝ} (hx : x ≤ 0) :
    cdf (gaussianReal 0 1) x ≤ Real.exp (-x ^ 2 / 2) := by
  have h := measure_le_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 1)
    (t := x) x hx (integrable_exp_mul_gaussianReal x)
  rw [mgf_id_gaussianReal] at h
  simp only [id_eq, zero_mul, NNReal.coe_one, one_mul, zero_add] at h
  rw [← Real.exp_add] at h
  rw [cdf_eq_real]
  convert h using 1 <;> congr 1 <;> ring

/-- A Chernoff bound on the upper standard Gaussian tail. -/
theorem standardGaussian_one_sub_cdf_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 - cdf (gaussianReal 0 1) x ≤ Real.exp (-x ^ 2 / 2) := by
  have h := measure_ge_le_exp_mul_mgf (X := id) (μ := gaussianReal 0 1)
    (t := x) x hx (integrable_exp_mul_gaussianReal x)
  rw [mgf_id_gaussianReal] at h
  simp only [id_eq, zero_mul, NNReal.coe_one, one_mul, zero_add] at h
  rw [← Real.exp_add] at h
  have h' : (gaussianReal 0 1).real (Ici x) ≤ Real.exp (-x ^ 2 / 2) := by
    convert h using 1 <;> congr 1 <;> ring
  have hc : 1 - cdf (gaussianReal 0 1) x = (gaussianReal 0 1).real (Ioi x) := by
    rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
  rw [hc]
  exact (measureReal_mono Ioi_subset_Ici_self).trans h'

/-- The CDF Stein antiderivative is nonnegative and uniformly bounded. -/
theorem cdfSteinKernel_mem_Icc (x : ℝ) :
    cdfSteinKernel x ∈ Icc 0 (Real.sqrt (2 * Real.pi) / 2) := by
  have hF₀ := cdf_nonneg (gaussianReal 0 1) x
  have hF₁ := cdf_le_one (gaussianReal 0 1) x
  have hp := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hQ : cdf (gaussianReal 0 1) x * (1 - cdf (gaussianReal 0 1) x) ≤
      Real.exp (-x ^ 2 / 2) := by
    rcases le_total 0 x with hx | hx
    · exact (mul_le_of_le_one_left (sub_nonneg.mpr hF₁) hF₁).trans
        (standardGaussian_one_sub_cdf_le_exp hx)
    · exact (mul_le_of_le_one_right hF₀ (by linarith)).trans
        (standardGaussian_cdf_le_exp hx)
  constructor
  · exact div_nonneg (mul_nonneg hF₀ (sub_nonneg.mpr hF₁)) (by positivity)
  · apply (div_le_iff₀ (by positivity : 0 < 2 * gaussianPDFReal 0 1 x)).mpr
    calc
      _ ≤ Real.exp (-x ^ 2 / 2) := hQ
      _ = Real.sqrt (2 * Real.pi) / 2 * (2 * gaussianPDFReal 0 1 x) := by
        have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
        field_simp

/-- A uniform bound on the standard Gaussian density. -/
theorem standardGaussianPDF_le (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  have he : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  simpa only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero] using
    mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))

/-- Every link coefficient in the path expansion is at most one half. -/
theorem cdfSteinKernel_mul_standardGaussianPDF_le (x y : ℝ) :
    |cdfSteinKernel x * gaussianPDFReal 0 1 y| ≤ 1 / 2 := by
  have hq := cdfSteinKernel_mem_Icc x
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_of_nonneg (mul_nonneg hq.1 (gaussianPDFReal_nonneg 0 1 y))]
  calc
    _ ≤ (Real.sqrt (2 * Real.pi) / 2) * (Real.sqrt (2 * Real.pi))⁻¹ :=
      mul_le_mul hq.2 (standardGaussianPDF_le y) (gaussianPDFReal_nonneg 0 1 y) (by positivity)
    _ = 1 / 2 := by field_simp

end Submission.Lib.GaussianStein
