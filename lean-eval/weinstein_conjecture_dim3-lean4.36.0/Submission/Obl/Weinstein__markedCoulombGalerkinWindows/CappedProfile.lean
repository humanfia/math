-- Adapted from this LOT tree, o070/x0171 at deb4397, CappedProfile.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, CappedProfile.lean.
-- Adapted from this LOT tree, o060/x0156 at 32caa15, CappedProfile.lean.
-- Adapted from this LOT tree, o060/x0156 at 4daffe9, CappedProfile.lean.
import Submission.Lib.FloerContinuationData
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A monotone smooth capped profile for every pair of parameters -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CappedProfile

open Metric Set MeasureTheory
open scoped ContDiff Interval
open Submission.Lib.FloerContinuationData

private def bump : ContDiffBump (1/2 : ℝ) where
  rIn := 1/4
  rOut := 1/2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def mass := ∫ x in (0:ℝ)..1, bump x

private theorem half_le_mass : 1/2 ≤ mass := by
  have eqn : EqOn (fun x => bump x) (fun _ => (1:ℝ)) (uIcc (1/4:ℝ) (3/4)) := by
    intro x hx
    apply bump.one_of_mem_closedBall
    rw [uIcc_of_le (by norm_num)] at hx
    change dist x (1/2) ≤ 1/4
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  have mono := intervalIntegral.integral_mono_interval (f := fun x => bump x) (μ := volume)
    (a := (1/4:ℝ)) (b := 3/4) (c := 0) (d := 1) (by norm_num) (by norm_num) (by norm_num)
    (ae_of_all _ fun _ => bump.nonneg) (bump.continuous.intervalIntegrable ..)
  rw [intervalIntegral.integral_congr eqn,intervalIntegral.integral_const] at mono
  change _ ≤ ∫ x in (0:ℝ)..1, bump x
  norm_num at mono ⊢
  exact mono

private theorem mass_pos : 0 < mass := lt_of_lt_of_le (by norm_num) half_le_mass

def step (t : ℝ) := (∫ x in (0:ℝ)..t, bump x)/mass

theorem derivative (t : ℝ) : HasDerivAt step (bump t / mass) t :=
  (intervalIntegral.integral_hasDerivAt_right (bump.continuous.intervalIntegrable ..)
    bump.continuous.stronglyMeasurable.stronglyMeasurableAtFilter bump.continuous.continuousAt).div_const mass

theorem smooth : ContDiff ℝ ∞ step := by
  have ds : Differentiable ℝ step := fun t => (derivative t).differentiableAt
  have de : deriv step = fun t => bump t/mass := funext fun t => (derivative t).deriv
  apply contDiff_infty.mpr
  intro n
  cases n with
  | zero => exact contDiff_zero.mpr ds.continuous
  | succ n =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,de]
    exact ⟨ds,fun h => by simp at h,bump.contDiff.div_const _⟩

theorem monotone_step : Monotone step :=
  monotone_of_hasDerivAt_nonneg derivative fun _ => div_nonneg bump.nonneg mass_pos.le

theorem left {t : ℝ} (ht : t ≤ 0) : step t = 0 := by
  have eqn : EqOn (fun x => bump x) (fun _ => (0:ℝ)) (uIcc 0 t) := by
    intro x hx
    apply bump.zero_of_le_dist
    rw [uIcc_of_ge ht] at hx
    change 1/2 ≤ dist x (1/2)
    rw [Real.dist_eq,abs_of_nonpos (by linarith only [hx.2])]
    linarith only [hx.2]
  simp [step,intervalIntegral.integral_congr eqn]

theorem right {t : ℝ} (ht : 1 ≤ t) : step t = 1 := by
  have eqn : EqOn (fun x => bump x) (fun _ => (0:ℝ)) (uIcc 1 t) := by
    intro x hx
    apply bump.zero_of_le_dist
    rw [uIcc_of_le ht] at hx
    change 1/2 ≤ dist x (1/2)
    rw [Real.dist_eq,abs_of_nonneg (by linarith only [hx.1])]
    linarith only [hx.1]
  have add := intervalIntegral.integral_add_adjacent_intervals (f := fun x => bump x) (μ := volume)
    (a := 0) (b := 1) (c := t) (bump.continuous.intervalIntegrable ..) (bump.continuous.intervalIntegrable ..)
  rw [intervalIntegral.integral_congr eqn] at add
  simp only [intervalIntegral.integral_zero,add_zero] at add
  rw [step,← add]
  exact div_self mass_pos.ne'

theorem range_step (t : ℝ) : step t ∈ Icc 0 1 := by
  rcases le_total t 0 with ht|ht
  · rw [left ht]; exact left_mem_Icc.mpr zero_le_one
  rcases le_total 1 t with h|h
  · rw [right h]; exact right_mem_Icc.mpr zero_le_one
  exact ⟨left le_rfl ▸ monotone_step ht,right le_rfl ▸ monotone_step h⟩

theorem speed (t : ℝ) : 0 ≤ deriv step t ∧ deriv step t ≤ 2 := by
  rw [(derivative t).deriv]
  exact ⟨div_nonneg bump.nonneg mass_pos.le,(div_le_iff₀ mass_pos).mpr (by linarith [bump.le_one (x := t),half_le_mass])⟩

def blend {V : Type*} [AddCommGroup V] [Module ℝ V] (p q : V) (t : ℝ) := (1-step t) • p+step t • q

theorem unit_ramp (p q : ℝ) : UnitRamp p q (blend p q) := by
  have eqn : blend p q = fun t => p+step t*(q-p) := by funext t; unfold blend; simp only [smul_eq_mul]; ring
  refine ⟨eqn ▸ (contDiff_const.add (smooth.mul contDiff_const)),fun t ht => ?_,fun t ht => ?_,fun t => ?_⟩
  · simp [blend,left ht]
  · simp [blend,right ht]
  · refine ⟨?_,?_⟩
    · simpa only [AffineMap.lineMap_apply_module,blend] using
        (segment_subset_uIcc p q (lineMap_mem_segment ℝ p q (range_step t)))
    · rw [eqn,((derivative t).mul_const (q-p) |>.const_add p).deriv,abs_mul,abs_sub_comm q p,
        abs_of_nonneg (div_nonneg bump.nonneg mass_pos.le)]
      exact mul_le_mul_of_nonneg_right ((derivative t).deriv ▸ (speed t).2) (abs_nonneg _)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CappedProfile
