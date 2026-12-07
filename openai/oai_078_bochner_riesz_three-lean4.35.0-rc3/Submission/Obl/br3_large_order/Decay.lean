import Mathlib
import ChallengeDeps

open MeasureTheory

namespace Submission.Obl.br3_large_order

/-- A continuous kernel with decay faster than the ambient dimension is integrable. -/
theorem integrable_of_decay {K : EuclideanSpace ℝ (Fin 3) → ℂ} (hK : Continuous K)
    {r C : ℝ} (hr : 3 < r) (hC : 0 ≤ C)
    (hdecay : ∀ x, 1 ≤ ‖x‖ → ‖K x‖ ≤ C * ‖x‖ ^ (-r)) : Integrable K := by
  have hlocal : IntegrableOn K (Metric.closedBall 0 1) :=
    hK.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hweight : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (1 + ‖x‖) ^ (-r)) := integrable_one_add_norm (by simpa using hr)
  have htail : IntegrableOn K (Metric.closedBall 0 1)ᶜ := by
    refine ((hweight.const_mul (C * (2 : ℝ) ^ r)).integrableOn).mono'
      hK.aestronglyMeasurable.restrict ?_
    filter_upwards [self_mem_ae_restrict Metric.isClosed_closedBall.measurableSet.compl] with x hx
    have hxnorm : 1 ≤ ‖x‖ := by
      have : 1 < ‖x‖ := by
        simpa only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      exact this.le
    have hpow : ‖x‖ ^ (-r) ≤ (2 : ℝ) ^ r * (1 + ‖x‖) ^ (-r) := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖x‖)
        (by linarith : 1 + ‖x‖ ≤ 2 * ‖x‖) (by linarith : -r ≤ 0)
      rw [Real.mul_rpow (by norm_num) (norm_nonneg x)] at h
      have hcancel : (2 : ℝ) ^ r * 2 ^ (-r) = 1 := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      simpa only [← mul_assoc, hcancel, one_mul] using
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) r)
    calc
      ‖K x‖ ≤ C * ‖x‖ ^ (-r) := hdecay x hxnorm
      _ ≤ C * ((2 : ℝ) ^ r * (1 + ‖x‖) ^ (-r)) := mul_le_mul_of_nonneg_left hpow hC
      _ = C * (2 : ℝ) ^ r * (1 + ‖x‖) ^ (-r) := (mul_assoc _ _ _).symm
  simpa using hlocal.union htail

end Submission.Obl.br3_large_order
