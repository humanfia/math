import Submission.Obl.RankMinimalGraph.Core

namespace Submission.Obl.RankMarkedCut

open Submission.Obl.RankMinimalGraph

variable {α G : Type} [Group G]

/-- A cyclic permutation of a null word remains null. -/
theorem value_one_of_rotated (x : α → G) {R S : List (α × Bool)}
    (h : R ~r S) (hR : wordValue x R = 1) : wordValue x S = 1 := by
  obtain ⟨j, rfl⟩ := h
  simpa [wordValue, ← List.map_rotate] using
    List.prod_rotate_eq_one_of_prod_eq_one hR j

/-- The inverse of the complement of a long row interval has the same value.
If the complement is empty, a cancelling two-letter word supplies a nonempty
spelling. -/
theorem short_complement (x : α → G) {R T : List (α × Bool)}
    (hR : wordValue x R = 1) (hlen : R.length ≤ 100) (hT : 88 ≤ T.length)
    (hc : ∃ j, T <:+: R.rotate j) :
    ∃ z : List (α × Bool), 1 ≤ z.length ∧ z.length ≤ 12 ∧
      wordValue x z = wordValue x T := by
  obtain ⟨j, L, U, hrot⟩ := hc
  have hval : wordValue x (L ++ T ++ U) = 1 := by
    rw [hrot]
    exact value_one_of_rotated x ⟨j, rfl⟩ hR
  have hnull : wordValue x (T ++ (U ++ L)) = 1 := by
    have hr : (L ++ T ++ U) ~r (T ++ (U ++ L)) := by
      simpa only [List.append_assoc] using
        (List.isRotated_append (l := L) (l' := T ++ U))
    exact value_one_of_rotated x hr hval
  have hcomp : wordValue x (inverseWord (U ++ L)) = wordValue x T := by
    rw [wordValue_inverseWord]
    have hh : wordValue x T * wordValue x (U ++ L) = 1 := by
      simpa only [wordValue_append] using hnull
    exact (eq_inv_of_mul_eq_one_left hh).symm
  have hb : (U ++ L).length ≤ 12 := by
    have hh := congrArg List.length hrot
    simp only [List.length_append, List.length_rotate] at hh
    simp only [List.length_append]
    omega
  by_cases he : U ++ L = []
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil T (by intro hn; simp [hn] at hT)
    refine ⟨[(a.1, true), (a.1, false)], by simp, by simp, ?_⟩
    have hv : wordValue x T = 1 := by simpa [he] using hcomp.symm
    rw [hv]
    simp [wordValue]
  · refine ⟨inverseWord (U ++ L), ?_, by simpa using hb, hcomp⟩
    simpa only [length_inverseWord] using (Nat.succ_le_of_lt (List.length_pos_iff.mpr he))

end Submission.Obl.RankMarkedCut
