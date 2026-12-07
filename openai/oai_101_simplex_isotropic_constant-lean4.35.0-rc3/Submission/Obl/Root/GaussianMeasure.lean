import Submission.Obl.Root.GaussianIntegration
import Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.GaussianDensity

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ENNReal

namespace Submission.Obl.Root

/-- Standard Gaussian density with the Lebesgue normalization fixed by Mathlib. -/
theorem stdGaussian_eq_withDensity {m : ℕ} :
    stdGaussian (EuclideanSpace ℝ (Fin m)) = volume.withDensity
      (fun x : EuclideanSpace ℝ (Fin m) => ENNReal.ofReal
        (((Real.sqrt (2 * Real.pi))⁻¹) ^ m * gaussianKernel x)) := by
  classical
  rw [Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.stdGaussian_eq_withDensity]
  congr 1
  ext x
  congr 1
  simp only [Submission.Obl.Entropy__continuous_jacobian_of_l2_limit.gaussianDensity,
    gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, gaussianKernel,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- Compact-test integration by parts for Mathlib's standard Gaussian measure. -/
theorem stdGaussian_integration_by_parts {m : ℕ}
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (v : EuclideanSpace ℝ (Fin m)) :
    (∫ x, fderiv ℝ g x v ∂stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ∫ x, ⟪x, v⟫ * g x ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  let c : ℝ := ((Real.sqrt (2 * Real.pi))⁻¹) ^ m
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hi (f : EuclideanSpace ℝ (Fin m) → ℝ) :
      (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin m))) =
        ∫ x, (c * gaussianKernel x) * f x := by
    rw [stdGaussian_eq_withDensity]
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin m) => ENNReal.ofReal (c * gaussianKernel x)) := by
      unfold gaussianKernel
      fun_prop
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
    apply integral_congr_ae
    filter_upwards [] with x
    have hk : 0 ≤ gaussianKernel x := by unfold gaussianKernel; positivity
    rw [ENNReal.toReal_ofReal (mul_nonneg hc hk), smul_eq_mul]
  rw [hi, hi]
  exact gaussianKernel_scaled_integration_by_parts volume c g hg hgc v

end Submission.Obl.Root
