import Submission.Obl.Root.GaussianMeasure
import Submission.Obl.Root.DensityLone
import Submission.Obl.Root.GaussianNormalizationEndpoint

open MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator

namespace Submission.Obl.Root

open HomotopyPotential DensityLone
open Submission.Obl.Entropy__smooth_approximation
open Submission.Obl.Entropy__affine_exponential_moments

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

lemma gaussianKernel_mass :
    ((Real.sqrt (2 * Real.pi))⁻¹) ^ m * (∫ x : E, gaussianKernel x) = 1 := by
  let c : ℝ := ((Real.sqrt (2 * Real.pi))⁻¹) ^ m
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hm : Measurable (fun x : E => ENNReal.ofReal (c * gaussianKernel x)) := by
    unfold gaussianKernel
    fun_prop
  have h : (∫ _ : E, (1 : ℝ) ∂stdGaussian E) = 1 := by simp
  rw [stdGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  have hn (x : E) : 0 ≤ c * gaussianKernel x := mul_nonneg hc (Real.exp_pos _).le
  simp_rw [ENNReal.toReal_ofReal (hn _), smul_eq_mul, mul_one] at h
  rwa [integral_const_mul] at h

lemma density_normalizedPotential_zero (V : E → ℝ) (x : E) :
    density (normalizedPotential V 0) x =
      ((Real.sqrt (2 * Real.pi))⁻¹) ^ m * gaussianKernel x := by
  have hc : 0 < ((Real.sqrt (2 * Real.pi))⁻¹) ^ m := by positivity
  have hmass := gaussianKernel_mass (m := m)
  have hpos : 0 < ∫ x : E, gaussianKernel x := by
    exact (mul_pos_iff_of_pos_left hc).mp (hmass ▸ zero_lt_one)
  have hi : (∫ x : E, gaussianKernel x)⁻¹ = ((Real.sqrt (2 * Real.pi))⁻¹) ^ m := by
    field_simp [hpos.ne']
    simpa only [one_div, mul_comm] using hmass.symm
  have he (y : E) : Real.exp (-potential V 0 y) = gaussianKernel y := by
    simp [potential, gaussianKernel, neg_div]
  change Real.exp (-(potential V 0 x + Real.log (∫ y : E, Real.exp (-potential V 0 y)))) = _
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _)]
  simp_rw [he]
  rw [Real.exp_log hpos, hi, mul_comm]

lemma gaussian_normalizedPotential_law (V : E → ℝ) :
    stdGaussian E = volume.withDensity
      (fun x => ENNReal.ofReal (density (normalizedPotential V 0) x)) := by
  simp only [density_normalizedPotential_zero]
  exact stdGaussian_eq_withDensity

lemma gaussian_affine_homotopy_law (V : E → ℝ) (L : E ≃L[ℝ] E) :
    Measure.map L (stdGaussian E) = volume.withDensity
      (fun x => ENNReal.ofReal (affineDensity L 0 (density (normalizedPotential V 0)) x)) := by
  rw [gaussian_normalizedPotential_law V]
  convert! Submission.Obl.Entropy__centered_slack_transports.map_linear_density L.toLinearEquiv
      (density (normalizedPotential V 0)) using 1
  simp only [affineDensity, sub_zero]
  rfl

end Submission.Obl.Root
