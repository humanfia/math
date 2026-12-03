module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/MeasureTheory/Integral/IntervalIntegral/RiemannSum.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter _root_.MeasureTheory
open Filter MeasureTheory Set
open scoped Topology

namespace intervalIntegral

open _root_.intervalIntegral

theorem norm_tsum_mul_sub_integral_le {weight : ℕ → ℝ} (hweight : ∀ index, 0 ≤ weight index)
    (hsum : Summable weight) (hmass : ∑' index, weight index ≤ 1)
    (test : BoundedContinuousFunction ℝ ℝ) {error mesh : ℝ}
    (hmesh : ∀ index, weight index < mesh)
    (htest : ∀ left ∈ Icc (0 : ℝ) 1, ∀ right ∈ Icc (0 : ℝ) 1,
      dist left right < mesh → dist (test left) (test right) < error) :
    ‖(∑' index, weight index * test (∑ earlier ∈ Finset.range index, weight earlier)) -
      ∫ point in (0 : ℝ)..(∑' index, weight index), test point‖ ≤ error := by
  let rank (index : ℕ) := ∑ earlier ∈ Finset.range index, weight earlier
  have hstep (index : ℕ) : rank (index + 1) = rank index + weight index :=
    Finset.sum_range_succ _ _
  have hrank (index : ℕ) : rank index ∈ Icc (0 : ℝ) 1 :=
    ⟨Finset.sum_nonneg fun _ _ ↦ hweight _,
      (hsum.sum_le_tsum _ (fun _ _ ↦ hweight _)).trans hmass⟩
  have herr : 0 ≤ error := by
    have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have h := htest 0 hzero 0 hzero (by simpa using (hweight 0).trans_lt (hmesh 0))
    simpa using h.le
  have hinterval (left right : ℝ) : IntervalIntegrable test volume left right :=
    test.continuous.intervalIntegrable _ _
  have hcell (index : ℕ) :
      ‖weight index * test (rank index) - ∫ point in rank index..rank (index + 1), test point‖ ≤
        error * weight index := by
    have hle : rank index ≤ rank (index + 1) := by
      rw [hstep]
      exact le_add_of_nonneg_right (hweight _)
    have hdifference : rank (index + 1) - rank index = weight index := by rw [hstep]; ring
    have hbound : ∀ point ∈ uIoc (rank index) (rank (index + 1)),
        ‖test (rank index) - test point‖ ≤ error := by
      intro point hpoint
      rw [uIoc_of_le hle] at hpoint
      have hmem : point ∈ Icc (0 : ℝ) 1 :=
        ⟨(hrank index).1.trans hpoint.1.le, hpoint.2.trans (hrank (index + 1)).2⟩
      apply (htest (rank index) (hrank index) point hmem ?_).le.trans_eq' (dist_eq_norm _ _)
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpoint.1.le)]
      exact (sub_le_sub_right hpoint.2 _).trans_lt (hdifference ▸ hmesh index)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hinterval _ _),
      intervalIntegral.integral_const, smul_eq_mul, hdifference,
      abs_of_nonneg (hweight _)] at hnorm
    exact hnorm
  have hprefix (index : ℕ) :
      ‖(∑ earlier ∈ Finset.range index, weight earlier * test (rank earlier)) -
        ∫ point in (0 : ℝ)..rank index, test point‖ ≤ error * rank index := by
    induction index with
    | zero => simp [rank]
    | succ index ih =>
      rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (hinterval 0 (rank index)) (hinterval (rank index) (rank (index + 1))),
        add_sub_add_comm, show error * rank (index + 1) = error * rank index + error * weight index
          by rw [hstep, mul_add]]
      exact (norm_add_le _ _).trans (add_le_add ih (hcell index))
  have hsumTest : Summable (fun index ↦ weight index * test (rank index)) := by
    apply Summable.of_norm_bounded (g := fun index ↦ weight index * ‖test‖) (hsum.mul_right _)
    intro index
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hweight index)]
    exact mul_le_mul_of_nonneg_left (test.norm_coe_le_norm _) (hweight _)
  have hrankLimit : Tendsto rank atTop (𝓝 (∑' index, weight index)) := hsum.tendsto_sum_tsum_nat
  have hintLimit : Tendsto (fun index ↦ ∫ point in (0 : ℝ)..rank index, test point) atTop
      (𝓝 (∫ point in (0 : ℝ)..(∑' index, weight index), test point)) :=
    (intervalIntegral.continuous_primitive hinterval 0).continuousAt.tendsto.comp hrankLimit
  exact (le_of_tendsto_of_tendsto (hsumTest.tendsto_sum_tsum_nat.sub hintLimit).norm
    (hrankLimit.const_mul error) (Eventually.of_forall hprefix)).trans
      (mul_le_of_le_one_right herr hmass)

end intervalIntegral

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
