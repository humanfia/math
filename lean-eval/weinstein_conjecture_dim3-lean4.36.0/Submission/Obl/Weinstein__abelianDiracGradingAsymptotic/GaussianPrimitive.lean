import Submission.Obl.Weinstein__abelianDiracGradingAsymptotic.GaussianCut

namespace Submission.Obl.Weinstein__abelianDiracGradingAsymptotic

open Real Set MeasureTheory Filter

/-- The cumulative Gaussian supplies a normalized smoothing of the positive
step, with the same scale in the derivative and in the endpoint estimate. -/
theorem gaussian_primitive :
    ∃ (G : ℝ → ℝ) (D : ℝ), 0 ≤ D ∧
      (∀ x, HasDerivAt G ((√π)⁻¹ * exp (-(x^2))) x) ∧
      ∀ x, |G x - stepAt 0 x| ≤ D * gaussianWeight x := by
  let f (x : ℝ) := exp (-(x^2))
  let g (x : ℝ) := exp (-(1/2 : ℝ) * x^2)
  let c := (√π)⁻¹
  have hc : 0 < c := inv_pos.mpr (sqrt_pos.2 pi_pos)
  have hf : Integrable f := by simpa [f] using integrable_exp_neg_mul_sq zero_lt_one
  have hg : Integrable g := integrable_exp_neg_mul_sq (by norm_num)
  have hgc : 0 ≤ ∫ x, g x := integral_nonneg fun _ => (exp_pos _).le
  let G (x : ℝ) := c * ∫ z in Iic x, f z
  refine ⟨G, c * ∫ z, g z, mul_nonneg hc.le hgc, ?_, ?_⟩
  · intro x
    have he : G = fun y => c * ((∫ z in (0:ℝ)..y, f z) + ∫ z in Iic (0:ℝ), f z) := by
      funext y
      rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn, sub_add_cancel]
    have hcont : Continuous f := by dsimp [f]; fun_prop
    rw [he]
    exact ((intervalIntegral.integral_hasDerivAt_right hf.intervalIntegrable
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).add_const _).const_mul _
  · intro x
    have htail (S : Set ℝ) (hS : MeasurableSet S) (h : ∀ y ∈ S, x^2 ≤ y^2) :
        (∫ y in S, f y) ≤ gaussianWeight x * ∫ y, g y := by
      calc
        _ ≤ ∫ y in S, gaussianWeight x * g y := by
          apply setIntegral_mono_on hf.integrableOn (hg.const_mul _).integrableOn hS
          intro y hy
          change exp _ ≤ exp _ * exp _
          rw [← exp_add, exp_le_exp]
          nlinarith [h y hy, sq_nonneg y]
        _ = _ := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hg (ae_of_all _ fun _ => (exp_pos _).le)) (exp_pos _).le
    by_cases hx : 0 ≤ x
    · have htot : (∫ z in Iic x, f z) + ∫ z in Ioi x, f z = √π := by
        rw [← compl_Iic, integral_add_compl measurableSet_Iic hf]
        simpa [f] using integral_gaussian 1
      have h1 : c * √π = 1 := inv_mul_cancel₀ (sqrt_pos.mpr pi_pos).ne'
      have he : G x - stepAt 0 x = -(c * ∫ z in Ioi x, f z) := by
        simp only [G, stepAt, hx, ite_true]
        linear_combination c * htot + h1
      rw [he, abs_neg, abs_of_nonneg (mul_nonneg hc.le (integral_nonneg fun _ => (exp_pos _).le))]
      have hh := htail (Ioi x) measurableSet_Ioi fun y hy => pow_le_pow_left₀ hx (le_of_lt hy) 2
      exact (mul_le_mul_of_nonneg_left hh hc.le).trans_eq (by ring)
    · simp only [G, stepAt, hx, ite_false, sub_zero]
      rw [abs_of_nonneg (show 0 ≤ c * ∫ z in Iic x, f z from
        mul_nonneg hc.le (integral_nonneg fun z => (exp_pos (-(z^2))).le))]
      have hh := htail (Iic x) measurableSet_Iic fun y hy => by
        have h : -x ≤ -y := neg_le_neg hy
        simpa only [neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr (le_of_not_ge hx)) h 2
      exact (mul_le_mul_of_nonneg_left hh hc.le).trans_eq (by ring)

end Submission.Obl.Weinstein__abelianDiracGradingAsymptotic
