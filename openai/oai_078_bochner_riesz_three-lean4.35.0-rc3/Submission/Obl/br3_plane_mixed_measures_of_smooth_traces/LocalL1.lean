import Mathlib

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

namespace Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

open Filter MeasureTheory Set Topology
open scoped CompactlySupported

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

lemma integrable_mul_test {a : X → ℝ} {φ : X → ℝ}
    (ha : IntegrableOn a (tsupport φ) μ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => a x * φ x) μ := by
  exact (ha.mul_continuousOn hφ.continuousOn hc).integrable_of_forall_notMem_eq_zero
    (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])

/-- Strong local L1 convergence passes to every continuous compactly supported test. -/
lemma tendsto_integral_mul_test {a : ℕ → X → ℝ} {b φ : X → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (ha : ∀ l, IntegrableOn (a l) (tsupport φ) μ)
    (hb : IntegrableOn b (tsupport φ) μ)
    (hlim : Tendsto (fun l => ∫ x in tsupport φ, |a l x - b x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun l => ∫ x, a l x * φ x ∂μ) atTop (𝓝 (∫ x, b x * φ x ∂μ)) := by
  let ψ : C_c(X, ℝ) := ⟨⟨φ, hφ⟩, hc⟩
  let B : ℝ := ‖ψ.toBoundedContinuousFunction‖
  have hB (x : X) : |φ x| ≤ B := by
    simpa only [B, ψ, CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply,
      CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, Real.norm_eq_abs] using
      ψ.toBoundedContinuousFunction.norm_coe_le_norm x
  have hbound (l : ℕ) :
      ‖(∫ x, a l x * φ x ∂μ) - ∫ x, b x * φ x ∂μ‖ ≤
        B * ∫ x in tsupport φ, |a l x - b x| ∂μ := by
    rw [← integral_sub (integrable_mul_test (ha l) hφ hc) (integrable_mul_test hb hφ hc)]
    simp_rw [← sub_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := tsupport φ) (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])]
    calc
      _ ≤ ∫ x in tsupport φ, ‖(a l x - b x) * φ x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in tsupport φ, B * |a l x - b x| ∂μ := by
        apply integral_mono
        · exact ((ha l).sub hb).mul_continuousOn hφ.continuousOn hc |>.norm
        · exact (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((ha l).sub hb).norm.const_mul B)
        · intro x
          change ‖(a l x - b x) * φ x‖ ≤ B * |a l x - b x|
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm B]
          exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
      _ = _ := integral_const_mul _ _
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun l => norm_nonneg _) hbound
  simpa using hlim.const_mul B

lemma integrableOn_bounded_measurable {a : X → ℝ} (ha : Measurable a) {M : ℝ}
    (hM : ∀ x, |a x| ≤ M) {K : Set X} (hK : IsCompact K) : IntegrableOn a K μ := by
  have hconst : IntegrableOn (fun _ : X => M) K μ := integrableOn_const hK.measure_ne_top
  apply hconst.mono' ha.aestronglyMeasurable
  exact Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hM x)

end Submission.Obl.br3_plane_mixed_measures_of_smooth_traces
