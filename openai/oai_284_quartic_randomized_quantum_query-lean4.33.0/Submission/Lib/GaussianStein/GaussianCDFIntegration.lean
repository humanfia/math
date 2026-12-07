/-
Adapted from: here:o012
Original proofs by session x0041.
-/

import Submission.Lib.GaussianStein.GaussianCDFStein
import Submission.Lib.GaussianStein.GaussianProductIntegration

namespace Submission.Lib.GaussianStein

open MeasureTheory ProbabilityTheory

/-- The nonlinear Stein identity for a centered Gaussian CDF coordinate. -/
theorem gaussian_cdf_product_stein {I : Type*} [Fintype I] [DecidableEq I] (i : I)
    {f df : (I → ℝ) → ℝ}
    (hf : ∀ x, HasDerivAt (fun y => f (Function.update x i y)) (df x) (x i))
    (h₀ : Integrable (fun x => cdfSteinKernel (x i) * f x)
      (Measure.pi (fun _ : I => gaussianReal 0 1)))
    (hx : Integrable (fun x => x i * (cdfSteinKernel (x i) * f x))
      (Measure.pi (fun _ : I => gaussianReal 0 1)))
    (hg : Integrable (fun x => (cdf (gaussianReal 0 1) (x i) - 1 / 2) * f x)
      (Measure.pi (fun _ : I => gaussianReal 0 1)))
    (hd : Integrable (fun x => cdfSteinKernel (x i) * df x)
      (Measure.pi (fun _ : I => gaussianReal 0 1))) :
    (∫ x, (cdf (gaussianReal 0 1) (x i) - 1 / 2) * f x
      ∂Measure.pi (fun _ : I => gaussianReal 0 1)) =
    ∫ x, cdfSteinKernel (x i) * df x
      ∂Measure.pi (fun _ : I => gaussianReal 0 1) := by
  have hh : ∀ x, HasDerivAt
      (fun y => cdfSteinKernel ((Function.update x i y) i) * f (Function.update x i y))
      (x i * (cdfSteinKernel (x i) * f x) -
        (cdf (gaussianReal 0 1) (x i) - 1 / 2) * f x + cdfSteinKernel (x i) * df x)
      (x i) := by
    intro x
    have h := (hasDerivAt_cdfSteinKernel (x i)).mul (hf x)
    simp only [Function.update_eq_self] at h
    convert! h using 1
    · funext y
      simp
    · ring
  have H := gaussian_product_stein i hh h₀ ((hx.sub hg).add hd) hx
  simp only [Pi.add_apply, Pi.sub_apply] at H
  have hsub : Integrable
      (fun x => x i * (cdfSteinKernel (x i) * f x) -
        (cdf (gaussianReal 0 1) (x i) - 1 / 2) * f x)
      (Measure.pi (fun _ : I => gaussianReal 0 1)) := hx.sub hg
  rw [integral_add hsub hd, integral_sub hx hg] at H
  linarith

end Submission.Lib.GaussianStein
