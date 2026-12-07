import Mathlib

namespace Submission.Obl.br3_weighted_abc_projection

open Finset

/-- An average lower bound leaves a positive amount of weight on vertices
whose degree exceeds half the average threshold. -/
theorem weighted_good_mass {ι : Type*} (C : Finset ι) (μ d : ι → ℝ)
    {t M : ℝ} (ht : 0 ≤ t) (hM : 0 < M)
    (hμ : ∀ k ∈ C, 0 ≤ μ k) (hmass : ∑ k ∈ C, μ k ≤ 1)
    (hd : ∀ k ∈ C, d k ≤ M) (havg : t * M ≤ ∑ k ∈ C, μ k * d k) :
    t / 2 ≤ ∑ k ∈ C.filter (fun k => t / 2 * M ≤ d k), μ k := by
  classical
  have hpoint (k : ι) (hk : k ∈ C) :
      d k ≤ t / 2 * M + if t / 2 * M ≤ d k then M else 0 := by
    split_ifs with hk'
    · linarith [hd k hk, mul_nonneg (div_nonneg ht (by norm_num : (0 : ℝ) ≤ 2)) hM.le]
    · linarith [lt_of_not_ge hk']
  have hsum : (∑ k ∈ C, μ k * d k) ≤
      t / 2 * M * (∑ k ∈ C, μ k) +
        M * ∑ k ∈ C.filter (fun k => t / 2 * M ≤ d k), μ k := by
    calc
      _ ≤ ∑ k ∈ C, μ k * (t / 2 * M + if t / 2 * M ≤ d k then M else 0) :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hpoint k hk) (hμ k hk)
      _ = _ := by
        simp_rw [mul_add, mul_ite, mul_zero]
        rw [sum_add_distrib, ← sum_filter]
        simp only [mul_comm (t / 2 * M), mul_comm M]
        rw [sum_mul, sum_mul]
  have hnorm := mul_le_mul_of_nonneg_left hmass
    (mul_nonneg (div_nonneg ht (by norm_num : (0 : ℝ) ≤ 2)) hM.le)
  nlinarith

end Submission.Obl.br3_weighted_abc_projection
