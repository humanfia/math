import ChallengeDeps
import Submission.Helpers

open BigOperators Finset Matrix

namespace Submission

theorem putnam_2025_b4
    (m : ℕ)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (ha : ∀ (i j : Fin (m + 2)), (i : ℕ) + (j : ℕ) ≤ m → A i j = 0)
    (hb : ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
      A (Fin.succ i) j = A (Fin.castSucc i) j ∨
      A (Fin.succ i) j = A (Fin.castSucc i) j + 1)
    (hc : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
      A i (Fin.succ j) = A i (Fin.castSucc j) ∨
      A i (Fin.succ j) = A i (Fin.castSucc j) + 1)
    (S : ℕ)
    (hS : S = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), A i j)
    (N : ℕ)
    (hN : N = #{p : Fin (m + 2) × Fin (m + 2) | A p.1 p.2 ≠ 0}) :
    3 * S ≤ (m + 4) * N := by
  set RB1 := ∑ t ∈ Finset.range (m + 2), (m + 2 - t) * Submission.Helpers.rowExt A t with hRB1
  set RB2 := ∑ t ∈ Finset.range (m + 2),
    Submission.Helpers.rowExt A t * (Submission.Helpers.rowExt A t + 1) with hRB2
  set NN := ∑ t ∈ Finset.range (m + 2), Submission.Helpers.rowExt A t with hNN
  have hS' : S ≤ Submission.Helpers.wsum A := by
    rw [hS]
    exact Submission.Helpers.sum_le_wsum A ha hb hc
  have hw1 : Submission.Helpers.wsum A ≤ RB1 := Submission.Helpers.wsum_le_rb1 A hb
  have hw2 : 2 * Submission.Helpers.wsum A ≤ RB2 := Submission.Helpers.two_mul_wsum_le A hc
  have hN1 : NN = N := by
    rw [hNN, Submission.Helpers.sum_rowExt_eq A, Submission.Helpers.sum_rsize_eq_card A]
    exact hN.symm
  have harith : 6 * RB1 + 3 * RB2 ≤ 4 * (m + 4) * NN := by
    have h := Submission.Helpers.arith (m + 2) (Submission.Helpers.rowExt A)
      (Submission.Helpers.rowExt_le A ha hc) (Submission.Helpers.rowExt_mono A hb hc)
    rw [hRB1, hRB2, hNN]
    exact h
  have hmin : min (6 * RB1) (3 * RB2) ≤ 2 * (m + 4) * NN := by
    have h4 : 4 * (m + 4) * NN = 2 * (2 * (m + 4) * NN) := by ring
    have h2min : 2 * min (6 * RB1) (3 * RB2) ≤ 6 * RB1 + 3 * RB2 := by omega
    omega
  have h6 : 6 * Submission.Helpers.wsum A ≤ min (6 * RB1) (3 * RB2) := by
    apply le_min
    · omega
    · omega
  have h2 : 6 * S ≤ 2 * ((m + 4) * N) := by
    calc 6 * S ≤ 6 * Submission.Helpers.wsum A := by omega
      _ ≤ min (6 * RB1) (3 * RB2) := h6
      _ ≤ 2 * (m + 4) * NN := hmin
      _ = 2 * ((m + 4) * N) := by rw [hN1]; ring
  omega

end Submission
