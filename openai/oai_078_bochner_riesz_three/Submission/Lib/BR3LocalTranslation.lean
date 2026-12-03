import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Local integral continuity under translation.

Adapted from: here:o094
-/

open MeasureTheory Filter Topology
open scoped ENNReal
namespace Submission.Lib.BR3LocalTranslation
/-- Translation is continuous in the integral norm on the plane. -/
theorem tendsto_integral_abs_translation {f : (ℝ × ℝ) → ℝ} (hf : Integrable f) :
    Tendsto (fun h => ∫ q, |f (q+h)-f q|) (𝓝 0) (𝓝 0) := by
  let : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let F := hf.toL1 f
  have hcont : Continuous (fun h : ℝ × ℝ => DomAddAct.mk h +ᵥ F) :=
    DomAddAct.continuous_mk.vadd continuous_const
  have ht := ((hcont.sub (continuous_const (y := F))).norm.tendsto (0 : ℝ × ℝ))
  dsimp only [Pi.sub_apply] at ht
  simp only [DomAddAct.mk_zero, zero_vadd, sub_self, norm_zero] at ht
  convert ht using 1
  funext h
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (DomAddAct.mk h +ᵥ F) F,
    DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk h) F,
    hf.coeFn_toL1,
    (measurePreserving_add_left volume h).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toL1] with q hsub htrans heq heq'
  rw [hsub]
  change |f (q+h)-f q| = ‖(DomAddAct.mk h +ᵥ F) q - F q‖
  rw [htrans, heq]
  change |f (q+h)-f q| = ‖F (h+q) - f q‖
  change F (h+q) = f (h+q) at heq'
  rw [heq']
  simp only [add_comm, Real.norm_eq_abs]
/-- Bounded measurable plane fields are locally continuous under translation in L1. -/
theorem tendsto_setIntegral_abs_translation {A : (ℝ × ℝ) → ℝ} (hA : Measurable A) {M : ℝ}
    (hbound : ∀ q, ‖A q‖ ≤ M) {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) :
    Tendsto (fun h => ∫ q in Q, |A (q+h)-A q|) (𝓝 0) (𝓝 0) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hQ.isBounded
  let S : Set (ℝ × ℝ) := Metric.closedBall 0 (R+1)
  let F := S.indicator A
  have hFi : Integrable F :=
    (IntegrableOn.of_bound ((isCompact_closedBall (0 : ℝ × ℝ) (R+1)).measure_lt_top)
      hA.aestronglyMeasurable M (Eventually.of_forall hbound)).integrable_indicator
      measurableSet_closedBall
  have ht := tendsto_integral_abs_translation hFi
  have hevent : ∀ᶠ h : ℝ × ℝ in 𝓝 0, ‖h‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) (by norm_num : (0:ℝ)<1)] with h hh
    simpa only [Metric.mem_ball, dist_zero_right] using hh
  apply squeeze_zero'
  · exact Eventually.of_forall fun h => integral_nonneg fun q => abs_nonneg _
  · filter_upwards [hevent] with h hh
    have hqeq : ∀ q ∈ Q, F (q+h) = A (q+h) ∧ F q = A q := by
      intro q hq
      have hqn : ‖q‖ ≤ R := by simpa using hR hq
      constructor
      · apply Set.indicator_of_mem
        change dist (q+h) 0 ≤ R+1
        simpa only [dist_zero_right] using
          (norm_add_le q h).trans (add_le_add hqn hh.le)
      · apply Set.indicator_of_mem
        change dist q 0 ≤ R+1
        simpa only [dist_zero_right] using hqn.trans (by linarith)
    calc
      (∫ q in Q, |A (q+h)-A q|) = ∫ q in Q, |F (q+h)-F q| := by
        apply setIntegral_congr_fun hQ.measurableSet
        intro q hq
        dsimp only
        rw [(hqeq q hq).1, (hqeq q hq).2]
      _ ≤ ∫ q, |F (q+h)-F q| :=
        setIntegral_le_integral ((hFi.comp_add_right h).sub hFi).abs
          (Eventually.of_forall fun _ => abs_nonneg _)
  · exact ht
end Submission.Lib.BR3LocalTranslation
