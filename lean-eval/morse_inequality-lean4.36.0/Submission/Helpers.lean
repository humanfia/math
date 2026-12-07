import ChallengeDeps

open LeanEval.Geometry.MorseInequalities

namespace Submission.Helpers

theorem alternatingPartialSum_succ (a : ℕ → ℕ) (n : ℕ) :
    alternatingPartialSum a (n + 1) =
      (a (n + 1) : ℤ) - alternatingPartialSum a n := by
  have sign_flip :
      (∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + 1 - j) * (a j : ℤ)) =
        -(∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (a j : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ n := by
      simpa only [Finset.mem_range, Nat.lt_add_one_iff] using hj
    rw [show n + 1 - j = n - j + 1 by omega, pow_succ]
    ring
  calc
    alternatingPartialSum a (n + 1) =
        (∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + 1 - j) * (a j : ℤ)) +
          (a (n + 1) : ℤ) := by
      rw [alternatingPartialSum, Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, one_mul]
    _ = (a (n + 1) : ℤ) +
        (∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + 1 - j) * (a j : ℤ)) :=
      add_comm _ _
    _ = (a (n + 1) : ℤ) +
        -(∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - j) * (a j : ℤ)) := by
      rw [sign_flip]
    _ = (a (n + 1) : ℤ) - alternatingPartialSum a n := by
      rw [alternatingPartialSum, sub_eq_add_neg]

theorem alternatingPartialSum_eq_add_boundaryRank
    (bettiCount morseCount boundaryRank : ℕ → ℕ)
    (boundaryRank_zero : boundaryRank 0 = 0)
    (rank_relation : ∀ j, bettiCount j + boundaryRank j + boundaryRank (j + 1) =
      morseCount j) (n : ℕ) :
    alternatingPartialSum morseCount n =
      alternatingPartialSum bettiCount n + (boundaryRank (n + 1) : ℤ) := by
  have rank_relation_int (j : ℕ) :
      (bettiCount j : ℤ) + boundaryRank j + boundaryRank (j + 1) = morseCount j := by
    exact_mod_cast rank_relation j
  induction n with
  | zero =>
      have h := rank_relation_int 0
      simp only [boundaryRank_zero, Nat.cast_zero, add_zero] at h
      simpa [alternatingPartialSum] using h.symm
  | succ n ih =>
      rw [alternatingPartialSum_succ, alternatingPartialSum_succ, ih]
      have h := rank_relation_int (n + 1)
      omega

theorem alternatingPartialSum_le_of_boundaryRank
    (bettiCount morseCount boundaryRank : ℕ → ℕ)
    (boundaryRank_zero : boundaryRank 0 = 0)
    (rank_relation : ∀ j, bettiCount j + boundaryRank j + boundaryRank (j + 1) =
      morseCount j) (n : ℕ) :
    alternatingPartialSum bettiCount n ≤ alternatingPartialSum morseCount n := by
  rw [alternatingPartialSum_eq_add_boundaryRank bettiCount morseCount boundaryRank
    boundaryRank_zero rank_relation]
  exact le_add_of_nonneg_right (Int.natCast_nonneg _)

end Submission.Helpers
