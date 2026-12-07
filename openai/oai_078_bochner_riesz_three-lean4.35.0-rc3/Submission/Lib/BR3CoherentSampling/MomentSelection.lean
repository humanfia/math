/-
Adapted from: here:o191
Own finite coherent sampling proof, session x0712, commits c9b2f43 through
3691e05. Original file: Submission/Obl/br3_rw_lower_edge_fine_collision/MomentSelection.lean.
Only module and namespace paths changed for this shared library.
-/
import Mathlib

namespace Submission.Lib.BR3CoherentSampling.MomentSelection

open Finset

/-- A finite second-moment bound gives a quantitative mass of outcomes
where at least half the first moment is retained. -/
theorem half_mean_event {Ω : Type*} (S : Finset Ω) (w Z : Ω → ℝ)
    (hw : ∀ ω ∈ S, 0 ≤ w ω) (_hZ : ∀ ω ∈ S, 0 ≤ Z ω)
    (hprob : ∑ ω ∈ S, w ω = 1) {M K : ℝ} (hM : 0 < M)
    (hmean : M ≤ ∑ ω ∈ S, w ω * Z ω)
    (hsecond : (∑ ω ∈ S, w ω * (Z ω) ^ 2) ≤ K) :
    M ^ 2 ≤ 4 * K * ∑ ω ∈ S.filter (fun ω => M / 2 ≤ Z ω), w ω := by
  classical
  let H := S.filter (fun ω => M / 2 ≤ Z ω)
  let L := S.filter (fun ω => ¬ M / 2 ≤ Z ω)
  have hHsub : H ⊆ S := filter_subset _ _
  have hLsub : L ⊆ S := filter_subset _ _
  have hlow : (∑ ω ∈ L, w ω * Z ω) ≤ M / 2 := by
    calc
      _ ≤ ∑ ω ∈ L, w ω * (M / 2) := by
        apply sum_le_sum
        intro ω hω
        exact mul_le_mul_of_nonneg_left
          (le_of_not_ge (mem_filter.mp hω).2) (hw ω (hLsub hω))
      _ = (∑ ω ∈ L, w ω) * (M / 2) := (sum_mul _ _ _).symm
      _ ≤ 1 * (M / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [← hprob]
        exact sum_le_sum_of_subset_of_nonneg hLsub (fun ω hω _ => hw ω hω)
      _ = _ := one_mul _
  have hsplit : (∑ ω ∈ H, w ω * Z ω) + (∑ ω ∈ L, w ω * Z ω) =
      ∑ ω ∈ S, w ω * Z ω :=
    sum_filter_add_sum_filter_not S _ _
  have hhigh : M / 2 ≤ ∑ ω ∈ H, w ω * Z ω := by linarith
  have hcs : (∑ ω ∈ H, w ω * Z ω) ^ 2 ≤
      (∑ ω ∈ H, w ω) * ∑ ω ∈ H, w ω * (Z ω) ^ 2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul H
      (fun ω hω => hw ω (hHsub hω))
      (fun ω hω => mul_nonneg (hw ω (hHsub hω)) (sq_nonneg _))
    intro ω _
    exact le_of_eq (by ring)
  have hHweight : 0 ≤ ∑ ω ∈ H, w ω := sum_nonneg (fun ω hω => hw ω (hHsub hω))
  have hsecondH : (∑ ω ∈ H, w ω * (Z ω) ^ 2) ≤ K :=
    (sum_le_sum_of_subset_of_nonneg hHsub
      (fun ω hω _ => mul_nonneg (hw ω hω) (sq_nonneg _))).trans hsecond
  have hcsK := hcs.trans (mul_le_mul_of_nonneg_left hsecondH hHweight)
  have hhighsq : (M / 2) ^ 2 ≤ (∑ ω ∈ H, w ω * Z ω) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hhigh 2
  change M ^ 2 ≤ 4 * K * ∑ ω ∈ H, w ω
  nlinarith

/-- A first/second-moment argument can impose any one nonnegative penalty
with a sufficiently small expectation. A sum of normalized covering counts,
union sizes and energy costs can be used as that penalty. -/
theorem exists_half_mean_small_penalty {Ω : Type*} (S : Finset Ω) (w Z B : Ω → ℝ)
    (hw : ∀ ω ∈ S, 0 ≤ w ω) (hZ : ∀ ω ∈ S, 0 ≤ Z ω)
    (hB : ∀ ω ∈ S, 0 ≤ B ω)
    (hprob : ∑ ω ∈ S, w ω = 1) {M K : ℝ}
    (hM : 0 < M) (hK : 0 ≤ K)
    (hmean : M ≤ ∑ ω ∈ S, w ω * Z ω)
    (hsecond : (∑ ω ∈ S, w ω * (Z ω) ^ 2) ≤ K)
    (hbudget : 4 * K * (∑ ω ∈ S, w ω * B ω) < M ^ 2) :
    ∃ ω ∈ S, M / 2 ≤ Z ω ∧ B ω < 1 := by
  classical
  by_contra hn
  push Not at hn
  have hevent := half_mean_event S w Z hw hZ hprob hM hmean hsecond
  have hmass : (∑ ω ∈ S.filter (fun ω => M / 2 ≤ Z ω), w ω) ≤
      ∑ ω ∈ S, w ω * B ω := by
    calc
      _ ≤ ∑ ω ∈ S.filter (fun ω => M / 2 ≤ Z ω), w ω * B ω := by
        apply sum_le_sum
        intro ω hω
        obtain ⟨hωS, hωZ⟩ := mem_filter.mp hω
        exact le_mul_of_one_le_right (hw ω hωS) (hn ω hωS hωZ)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun ω hω _ => mul_nonneg (hw ω hω) (hB ω hω))
  have hh := mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ 4 * K from mul_nonneg (by norm_num) hK)
  exact (not_lt_of_ge (hevent.trans hh)) hbudget

end Submission.Lib.BR3CoherentSampling.MomentSelection
