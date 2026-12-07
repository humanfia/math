/-
Adapted from: here:o012
Original proofs by session x0041.
-/

import Submission.Lib.GaussianStein.GaussianCDFIntegration

namespace Submission.Lib.GaussianStein

open MeasureTheory ProbabilityTheory

/-- Multiplying a bounded measurable function by one Gaussian coordinate is integrable. -/
theorem integrable_gaussian_coordinate_mul {I : Type*} [Fintype I]
    (i : I) {f : (I → ℝ) → ℝ} {B : ℝ}
    (hm : AEStronglyMeasurable f (Measure.pi (fun _ : I => gaussianReal 0 1)))
    (hb : ∀ x, |f x| ≤ B) :
    Integrable (fun x => x i * f x) (Measure.pi (fun _ : I => gaussianReal 0 1)) := by
  have hx : Integrable (fun x : I → ℝ => x i)
      (Measure.pi (fun _ : I => gaussianReal 0 1)) := by
    have hId : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num)
    exact integrable_eval (μ := fun _ : I => gaussianReal 0 1) (i := i) hId
  exact hx.mul_bdd hm (Filter.Eventually.of_forall (fun x => by simpa using hb x))

/-- The nonlinear Stein identity for bounded measurable tests and bounded derivatives. -/
theorem gaussian_cdf_product_stein_of_bounded {I : Type*} [Fintype I] [DecidableEq I] (i : I)
    {f df : (I → ℝ) → ℝ} {B D : ℝ}
    (hf : ∀ x, HasDerivAt (fun y => f (Function.update x i y)) (df x) (x i))
    (hm : AEStronglyMeasurable f (Measure.pi (fun _ : I => gaussianReal 0 1)))
    (hdm : AEStronglyMeasurable df (Measure.pi (fun _ : I => gaussianReal 0 1)))
    (hb : ∀ x, |f x| ≤ B) (hdb : ∀ x, |df x| ≤ D) :
    (∫ x, (cdf (gaussianReal 0 1) (x i) - 1 / 2) * f x
      ∂Measure.pi (fun _ : I => gaussianReal 0 1)) =
    ∫ x, cdfSteinKernel (x i) * df x
      ∂Measure.pi (fun _ : I => gaussianReal 0 1) := by
  have hqcont : Continuous cdfSteinKernel := continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_cdfSteinKernel x).continuousAt)
  have hqmeas : AEStronglyMeasurable (fun x : I → ℝ => cdfSteinKernel (x i))
      (Measure.pi (fun _ : I => gaussianReal 0 1)) :=
    (hqcont.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable
  have hgcont : Continuous (fun y : ℝ => cdf (gaussianReal 0 1) y - 1 / 2) :=
    continuous_iff_continuousAt.mpr (fun x =>
      (hasDerivAt_standardGaussian_cdf x).continuousAt.sub continuousAt_const)
  have hgmeas : AEStronglyMeasurable
      (fun x : I → ℝ => cdf (gaussianReal 0 1) (x i) - 1 / 2)
      (Measure.pi (fun _ : I => gaussianReal 0 1)) :=
    (hgcont.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable
  have hqbound (x : I → ℝ) : |cdfSteinKernel (x i)| ≤ Real.sqrt (2 * Real.pi) / 2 := by
    rw [abs_of_nonneg (cdfSteinKernel_mem_Icc (x i)).1]
    exact (cdfSteinKernel_mem_Icc (x i)).2
  have hgbound (x : I → ℝ) : |cdf (gaussianReal 0 1) (x i) - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]
    have h₀ := cdf_nonneg (gaussianReal 0 1) (x i)
    have h₁ := cdf_le_one (gaussianReal 0 1) (x i)
    constructor <;> linarith
  have hqfbound (x : I → ℝ) : |cdfSteinKernel (x i) * f x| ≤
      (Real.sqrt (2 * Real.pi) / 2) * B := by
    rw [abs_mul]
    exact mul_le_mul (hqbound x) (hb x) (abs_nonneg _) (by positivity)
  apply gaussian_cdf_product_stein i hf
  · apply Integrable.of_bound (hqmeas.mul hm) ((Real.sqrt (2 * Real.pi) / 2) * B)
    exact Filter.Eventually.of_forall (fun x => by simpa using hqfbound x)
  · exact integrable_gaussian_coordinate_mul i (hqmeas.mul hm) hqfbound
  · apply Integrable.of_bound (hgmeas.mul hm) ((1 / 2 : ℝ) * B)
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul (hgbound x) (hb x) (abs_nonneg _) (by norm_num)
  · apply Integrable.of_bound (hqmeas.mul hdm) ((Real.sqrt (2 * Real.pi) / 2) * D)
    apply Filter.Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul (hqbound x) (hdb x) (abs_nonneg _) (by positivity)

end Submission.Lib.GaussianStein
