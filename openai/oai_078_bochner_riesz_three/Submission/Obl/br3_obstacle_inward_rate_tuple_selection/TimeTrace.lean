import Mathlib
import Submission.Obl.br3_inward_smooth_realization_of_averaged_trace.SmoothingDerivative

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open Filter MeasureTheory Set Metric
open scoped Topology

/-- The one-dimensional time-rate error needed in every shrinking plane strip. -/
def HasTimeMeanTrace (g : ℝ → ℝ) (u : ℝ) : Prop :=
  Tendsto (fun h : ℝ => h⁻¹ * ∫ v in Icc (u - h) (u + h), |g v - g u|)
    (𝓝[>] 0) (𝓝 0)

theorem ae_hasTimeMeanTrace {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) :
    ∀ᵐ u ∂volume, HasTimeMeanTrace g u := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hg 0] with u hu
  have ha : Tendsto
      (fun h : ℝ => ⨍ v in closedBall u h, ‖g v - g u‖)
      (𝓝[>] 0) (𝓝 0) :=
    hu (fun _ : ℝ => u) (fun h => h) tendsto_id
      (Eventually.of_forall fun _ => by simp)
  have htwo : Tendsto
      (fun h : ℝ => 2 * ⨍ v in closedBall u h, ‖g v - g u‖)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul ha : Tendsto _ _ (𝓝 ((2 : ℝ) * 0)))
  apply htwo.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hpos : 0 < h := hh
  rw [setAverage_eq, Real.volume_real_closedBall hpos.le, smul_eq_mul, Real.closedBall_eq_Icc]
  simp only [Real.norm_eq_abs]
  field_simp

theorem locallyIntegrable_deriv_of_lipschitz {S : ℝ → ℝ} {K : NNReal}
    (hS : LipschitzWith K S) : LocallyIntegrable (deriv S) volume := by
  simpa only [fderiv_apply_one_eq_deriv] using
    Submission.Obl.br3_inward_smooth_realization_of_averaged_trace.locallyIntegrable_fderiv_apply hS (1 : ℝ)

theorem ae_deriv_hasTimeMeanTrace {S : ℝ → ℝ} {K : NNReal}
    (hS : LipschitzWith K S) : ∀ᵐ u ∂volume, HasTimeMeanTrace (deriv S) u :=
  ae_hasTimeMeanTrace (locallyIntegrable_deriv_of_lipschitz hS)

theorem HasTimeMeanTrace.rescaled_interval {g : ℝ → ℝ} {u : ℝ}
    (hg : HasTimeMeanTrace g u) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun h : ℝ => ∫ v in Icc (-R) R, |g (u + h * v) - g u|)
      (𝓝[>] 0) (𝓝 0) := by
  have hscale : Tendsto (fun h : ℝ => h * R) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [id_eq, zero_mul] using
        (((continuous_id.mul_const R).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds),
       by filter_upwards [self_mem_nhdsWithin] with h hh; exact mul_pos hh hR⟩
  have hlim : Tendsto
      (fun h : ℝ => R * ((h * R)⁻¹ *
        ∫ v in Icc (u - h * R) (u + h * R), |g v - g u|))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (tendsto_const_nhds.mul (hg.comp hscale) :
      Tendsto _ _ (𝓝 (R * 0)))
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh : 0 < h := hh
  have hends : u + h * (-R) ≤ u + h * R := by nlinarith
  rw [integral_Icc_eq_integral_Ioc (f := fun v => |g (u + h * v) - g u|),
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_comp_add_mul (fun v => |g v - g u|) hh.ne' u,
    intervalIntegral.integral_of_le hends]
  simp only [smul_eq_mul]
  have hlo : u + h * (-R) = u - h * R := by ring
  rw [hlo, ← integral_Icc_eq_integral_Ioc]
  field_simp [hR.ne', hh.ne']

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
