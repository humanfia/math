import Mathlib

namespace Submission.Obl.br3_rw_multiscale_of_expansion

open Finset
open scoped BigOperators

/-- A supporting minimum extracts a superlinear suffix of a finite profile.
The last inequality quantifies its length using the total excess above `t`. -/
theorem exists_superlinear_suffix (g : ℕ → ℝ) (n : ℕ) (M t : ℝ)
    (hupper : ∀ k, k < n → g k ≤ M) :
    ∃ a : ℕ, a ≤ n ∧
      (∀ j, a ≤ j → j ≤ n → t * (j - a : ℕ) ≤ ∑ i ∈ Ico a j, g i) ∧
      (∑ i ∈ range n, g i) - t * n ≤ (M - t) * (n - a : ℕ) := by
  let F : ℕ → ℝ := fun k => ∑ i ∈ range k, (g i - t)
  obtain ⟨a, ha, hmin⟩ := (range (n + 1)).exists_min_image F (by simp)
  have han : a ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using ha
  have hsplit j (haj : a ≤ j) : F a + (∑ i ∈ Ico a j, (g i - t)) = F j :=
    sum_range_add_sum_Ico (fun i => g i - t) haj
  refine ⟨a, han, ?_, ?_⟩
  · intro j haj hjn
    have hminj : F a ≤ F j := hmin j (mem_range.mpr (by omega))
    have hsum : 0 ≤ ∑ i ∈ Ico a j, (g i - t) := by linarith [hsplit j haj]
    simpa only [sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm,
      sub_nonneg] using hsum
  · have hmin0 : F a ≤ 0 := by
      simpa only [F, sum_range_zero] using hmin 0 (by simp)
    have hsum : (∑ i ∈ Ico a n, (g i - t)) ≤ (M - t) * (n - a : ℕ) := by
      calc
        _ ≤ ∑ _i ∈ Ico a n, (M - t) := by
          apply sum_le_sum
          intro i hi
          exact sub_le_sub_right (hupper i (mem_Ico.mp hi).2) t
        _ = _ := by simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    have hF : F n ≤ (M - t) * (n - a : ℕ) := by linarith [hsplit n han]
    simpa only [F, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm]
      using hF

/-- If the total slope exceeds `t`, the superlinear suffix has positive,
quantitatively large length. -/
theorem exists_long_superlinear_suffix (g : ℕ → ℝ) (n : ℕ) (M d t L : ℝ)
    (hupper : ∀ k, k < n → g k ≤ M)
    (hlower : d * n - L ≤ ∑ i ∈ range n, g i) :
    ∃ a : ℕ, a ≤ n ∧
      (∀ j, a ≤ j → j ≤ n → t * (j - a : ℕ) ≤ ∑ i ∈ Ico a j, g i) ∧
      (d - t) * n - L ≤ (M - t) * (n - a : ℕ) := by
  obtain ⟨a, han, hsuper, hlength⟩ := exists_superlinear_suffix g n M t hupper
  refine ⟨a, han, hsuper, ?_⟩
  linarith

end Submission.Obl.br3_rw_multiscale_of_expansion
