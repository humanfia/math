import Submission.SieveMoebiusTauberianCircle
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace Submission.SieveMoebiusTauberianEntire

open Complex Filter MeasureTheory Metric Set
open Submission.SieveMoebiusTauberianKernel

lemma hasDerivAt_newmanLaplaceIntegrand
    (profile : ℝ → ℂ) (u : ℝ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => profile u * exp (-w * u))
      (profile u * (exp (-z * u) * (-(u : ℂ)))) z := by
  simpa only [Pi.neg_apply, one_mul, neg_mul] using
    (((hasDerivAt_id' z).mul_const (u : ℂ)).neg.cexp).const_mul (profile u)

theorem differentiable_newmanTruncatedLaplace
    {profile : ℝ → ℂ} {time : ℝ}
    (hProfile : IntegrableOn profile (Ioc 0 time)) :
    Differentiable ℂ (newmanTruncatedLaplace profile time) := by
  by_cases hTime : 0 < time
  · intro z₀
    let exponentialBound : ℝ := Real.exp ((‖z₀‖ + 1) * time)
    let derivativeBound : ℝ → ℝ := fun u =>
      (time * exponentialBound) * ‖profile u‖
    have hNormLe {z : ℂ} (hz : z ∈ closedBall z₀ 1) :
        ‖z‖ ≤ ‖z₀‖ + 1 := by
      calc
        ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
          simpa only [sub_add_cancel] using norm_add_le (z - z₀) z₀
        _ ≤ 1 + ‖z₀‖ := by
          gcongr
          simpa [dist_eq_norm] using (mem_closedBall.mp hz)
        _ = ‖z₀‖ + 1 := by ring
    have hExpLe {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) time) {z : ℂ}
        (hz : z ∈ closedBall z₀ 1) :
        ‖exp (-z * u)‖ ≤ exponentialBound := by
      change ‖exp (-z * u)‖ ≤ Real.exp ((‖z₀‖ + 1) * time)
      rw [norm_exp]
      apply Real.exp_le_exp.mpr
      simp only [mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      have hNegRe : -z.re ≤ ‖z₀‖ + 1 := by
        calc
          -z.re ≤ |z.re| := by simpa using (le_abs_self (-z.re))
          _ ≤ ‖z‖ := abs_re_le_norm z
          _ ≤ ‖z₀‖ + 1 := hNormLe hz
      exact mul_le_mul hNegRe hu.2 hu.1.le (by positivity)
    have hIntegrandMeasurable : ∀ z : ℂ,
        AEStronglyMeasurable (fun u : ℝ => profile u * exp (-z * u))
          (volume.restrict (Ioc 0 time)) := by
      intro z
      exact hProfile.aestronglyMeasurable.mul (by fun_prop)
    have hIntegrand : Integrable (fun u : ℝ => profile u * exp (-z₀ * u))
        (volume.restrict (Ioc 0 time)) := by
      apply hProfile.mul_bdd (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact hExpLe hu (mem_closedBall_self zero_le_one)
    have hDerivativeMeasurable :
        AEStronglyMeasurable
          (fun u : ℝ => profile u * (exp (-z₀ * u) * (-(u : ℂ))))
          (volume.restrict (Ioc 0 time)) :=
      hProfile.aestronglyMeasurable.mul (by fun_prop)
    have hDerivativeBound : ∀ᵐ u ∂volume.restrict (Ioc 0 time),
        ∀ z ∈ closedBall z₀ 1,
          ‖profile u * (exp (-z * u) * (-(u : ℂ)))‖ ≤ derivativeBound u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu z hz
      rw [norm_mul, norm_mul, norm_neg, norm_real, Real.norm_eq_abs,
        abs_of_nonneg hu.1.le]
      have hProduct : ‖exp (-z * ↑u)‖ * u ≤ exponentialBound * time :=
        mul_le_mul (hExpLe hu hz) hu.2 hu.1.le (by positivity)
      calc
        ‖profile u‖ * (‖exp (-z * ↑u)‖ * u) ≤
            ‖profile u‖ * (exponentialBound * time) :=
          mul_le_mul_of_nonneg_left hProduct (norm_nonneg _)
        _ = derivativeBound u := by
          dsimp [derivativeBound]
          ring
    have hDerivativeBoundIntegrable : Integrable derivativeBound
        (volume.restrict (Ioc 0 time)) := by
      dsimp [derivativeBound]
      exact hProfile.norm.const_mul (time * exponentialBound)
    have hDerivative : ∀ᵐ u ∂volume.restrict (Ioc 0 time),
        ∀ z ∈ closedBall z₀ 1,
          HasDerivAt (fun w : ℂ => profile u * exp (-w * u))
            (profile u * (exp (-z * u) * (-(u : ℂ)))) z := by
      filter_upwards with u z hz
      exact hasDerivAt_newmanLaplaceIntegrand profile u z
    have hDifferentiable :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (closedBall_mem_nhds z₀ zero_lt_one)
        (Eventually.of_forall hIntegrandMeasurable) hIntegrand
        hDerivativeMeasurable hDerivativeBound hDerivativeBoundIntegrable
        hDerivative).2.differentiableAt
    change DifferentiableAt ℂ
      (fun z : ℂ => ∫ u in Ioc (0 : ℝ) time, profile u * exp (-z * u)) z₀
    exact hDifferentiable
  · have hEmpty : Ioc (0 : ℝ) time = ∅ := Ioc_eq_empty hTime
    have hZero : newmanTruncatedLaplace profile time = fun _ => 0 := by
      funext z
      simp [newmanTruncatedLaplace, hEmpty]
    rw [hZero]
    fun_prop

end Submission.SieveMoebiusTauberianEntire
