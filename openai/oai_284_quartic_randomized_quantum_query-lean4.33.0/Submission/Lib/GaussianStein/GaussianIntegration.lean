/-
Adapted from: here:o012
Original proofs by session x0041.
-/

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
Gaussian integration by parts for the interpolation calculation.
The integrability assumptions are explicit so the identity applies to every
term in the finite expansion, including polynomial factors.
-/

namespace Submission.Lib.GaussianStein

open MeasureTheory ProbabilityTheory

/-- The derivative of the standard real Gaussian density. -/
theorem hasDerivAt_standardGaussianPDF (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hq : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-(2 * x) / 2) x := by
    simpa using (((hasDerivAt_id x).pow 2).neg.div_const 2)
  have hd := hq.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have heq : (Real.sqrt (2 * Real.pi))⁻¹ *
      (Real.exp (-x ^ 2 / 2) * (-(2 * x) / 2)) =
      -x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) := by ring
  rw [heq] at hd
  exact hd

/-- Stein's identity, with explicit Lebesgue integrability hypotheses. -/
theorem gaussian_integration_by_parts
    {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h₀ : Integrable (fun x => gaussianPDFReal 0 1 x * f x))
    (h₁ : Integrable (fun x => gaussianPDFReal 0 1 x * f' x))
    (hx : Integrable (fun x => gaussianPDFReal 0 1 x * (x * f x))) :
    (∫ x, f' x ∂gaussianReal 0 1) =
      ∫ x, x * f x ∂gaussianReal 0 1 := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (u' := f') (v := gaussianPDFReal 0 1)
    (v' := fun x => -x * gaussianPDFReal 0 1 x)
    (fun x _ => hf x) (fun x _ => hasDerivAt_standardGaussianPDF x)
    (by convert hx.neg using 1 <;> ext x <;> simp <;> ring)
    (by simpa only [Pi.mul_def, mul_comm] using h₁)
    (by simpa only [Pi.mul_def, mul_comm] using h₀)
  change (∫ x, f x * (-x * gaussianPDFReal 0 1 x)) =
    -(∫ x, f' x * gaussianPDFReal 0 1 x) at h
  simp only [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (v := 1) one_ne_zero,
    smul_eq_mul]
  have heq : (fun x => f x * (-x * gaussianPDFReal 0 1 x)) =
      fun x => -(gaussianPDFReal 0 1 x * (x * f x)) := by
    funext x
    ring
  rw [heq, integral_neg] at h
  have heq' : (fun x => f' x * gaussianPDFReal 0 1 x) =
      fun x => gaussianPDFReal 0 1 x * f' x := by
    funext x
    ring
  rw [heq'] at h
  linarith

/-- Gaussian integrability expressed using its positive density. -/
theorem integrable_standardGaussian_iff {f : ℝ → ℝ} :
    Integrable f (gaussianReal 0 1) ↔
      Integrable (fun x => gaussianPDFReal 0 1 x * f x) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  simpa only [toReal_gaussianPDF, smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall (fun _ => gaussianPDF_lt_top)) (g := f))

/-- Stein's identity with all assumptions stated for Gaussian measure. -/
theorem gaussian_stein {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (h₀ : Integrable f (gaussianReal 0 1))
    (h₁ : Integrable f' (gaussianReal 0 1))
    (hx : Integrable (fun x => x * f x) (gaussianReal 0 1)) :
    (∫ x, f' x ∂gaussianReal 0 1) =
      ∫ x, x * f x ∂gaussianReal 0 1 :=
  gaussian_integration_by_parts hf (integrable_standardGaussian_iff.mp h₀)
    (integrable_standardGaussian_iff.mp h₁) (integrable_standardGaussian_iff.mp hx)

end Submission.Lib.GaussianStein
