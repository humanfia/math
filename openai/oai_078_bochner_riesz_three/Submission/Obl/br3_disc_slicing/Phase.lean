import Submission.Seed.BR3.Basic

open MeasureTheory

namespace Submission.Obl.br3_disc_slicing

/-- The Fourier phase has modulus one. -/
theorem norm_phase (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- The compactly supported multiplier stays integrable after multiplication by a continuous
Fourier phase. This supplies the integrability needed for Fubini after rotation. -/
theorem integrable_multiplier_phase {δ : ℝ} (hδ : 0 < δ)
    {q : EuclideanSpace ℝ (Fin 3) → ℝ} (hq : Continuous q) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) =>
      ((max (1 - ‖ξ‖ ^ 2) 0 ^ δ : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (q ξ : ℂ))) := by
  have hc : Continuous (fun ξ : EuclideanSpace ℝ (Fin 3) =>
      Complex.exp (2 * Real.pi * Complex.I * (q ξ : ℂ))) := by fun_prop
  apply (Submission.Seed.BR3.integrable_brMult hδ).mul_bdd hc.aestronglyMeasurable
    (c := 1)
  exact Filter.Eventually.of_forall (fun ξ => (norm_phase (q ξ)).le)

end Submission.Obl.br3_disc_slicing
