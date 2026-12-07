-- Adapted from this LOT tree, o058/x0145 at aa993edc, LocalDifferences.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.LocalCauchy

/-! # Local uniform convergence of physical time differences -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Set Filter Function Metric Real MeasureTheory
open scoped Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def timeStep (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem timeStep_pos (n : ℕ) : 0 < timeStep n := by dsimp [timeStep]; positivity

theorem timeStep_le (n : ℕ) : |timeStep n| ≤ 1 := by
  rw [abs_of_pos (timeStep_pos n),timeStep,div_le_one (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) n]

theorem timeStep_zero : Tendsto timeStep atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

private theorem add_mem {r t h : ℝ} (ht : t ∈ Icc (-r) r) (hh : |h| ≤ 1) :
    t+h ∈ Icc (-(r+1)) (r+1) := abs_le.mp ((abs_add_le ..).trans (add_le_add (abs_le.mpr ht) hh))

omit [NormedSpace ℝ X] in
private theorem uniform_shift {v : ℝ → X} (cv : Continuous v) (r : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (-r) r, ∀ h, |h| ≤ |timeStep n| → ‖v (t+h)-v t‖ < ε := by
  let S := Icc (-(r+1)) (r+1)
  obtain ⟨d,hd,mod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := S) cv.continuousOn) ε he
  have small := timeStep_zero.abs.eventually_lt_const (by simpa only [abs_zero] using hd)
  filter_upwards [small] with n hn t ht h hh
  have inS : t ∈ S := (Icc_subset_Icc (by linarith : -(r+1) ≤ -r) (by linarith : r ≤ r+1)) ht
  have out := mod (t+h) (add_mem ht (hh.trans (timeStep_le n))) t inS
  simpa only [dist_eq_norm] using out (by simpa only [Real.dist_eq,add_sub_cancel_left] using hh.trans_lt hn)

omit [NormedSpace ℝ X] in
theorem shift_cauchy {v : ℝ → X} (cv : Continuous v) :
    LocalCauchy (fun n t => v (t+timeStep n)) := by
  intro r _
  apply TendstoUniformlyOn.uniformCauchySeqOn (f := v)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [uniform_shift cv r he] with n hn t ht
  rw [dist_comm,dist_eq_norm]
  exact hn t ht _ le_rfl

private theorem unit_mul_step {s : ℝ} (hs : s ∈ uIoc (0:ℝ) 1) (n : ℕ) : |s*timeStep n| ≤ |timeStep n| := by
  rw [uIoc_of_le zero_le_one] at hs
  rw [abs_mul,abs_of_pos hs.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hs.2

theorem difference_local [CompleteSpace X] {u v : ℝ → X} (cv : Continuous v) (d : ∀ t, HasDerivAt u (v t) t) :
    LocalBounds (fun n => difference (timeStep n) u) ∧
    ∀ r : ℝ, TendstoUniformlyOn (fun n => difference (timeStep n) u) v atTop (Icc (-r) r) := by
  have avg (n : ℕ) (t : ℝ) := difference_average d cv (timeStep_pos n).ne' t
  constructor
  · intro r hr
    obtain ⟨a,ha,bd⟩ := bounds_of_continuous (ι := Unit) cv (r+1) (by linarith)
    refine ⟨a,ha,fun n t ht => ?_⟩
    change ‖difference (timeStep n) u t‖ ≤ a
    rw [avg]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := a) ?_).trans_eq (by simp)
    exact fun s hs => bd () _ (abs_le.mpr (add_mem (abs_le.mp ht) ((unit_mul_step hs n).trans (timeStep_le n))))
  · intro r
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [uniform_shift cv r (half_pos he)] with n hn t ht
    rw [dist_comm,dist_eq_norm,avg,show v t = ∫ _ in (0:ℝ)..1, v t by simp]
    have ca : Continuous (fun s : ℝ => v (t+s*timeStep n)) := cv.comp (continuous_const.add (continuous_id.mul continuous_const))
    rw [← intervalIntegral.integral_sub (ca.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)]
    apply lt_of_le_of_lt _ (half_lt_self he)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s hs => (hn t ht _ (unit_mul_step hs n)).le)).trans_eq (by simp)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
