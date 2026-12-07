/-
Helpers for `Submission.pairing_core`: the elementary facts about
`LiuBangXiangYu.pieceLengths` (the telescoping sum, the length count, and
positivity), plus the arithmetic fact that `2^(n+1) - 1 > 0`.

These are proved here, not left to a child: they are the "easy holes" of the
parent problem, and the glue needs them to feed the children.
-/
import Mathlib
import ChallengeDeps

set_option autoImplicit false
set_option linter.unusedVariables false

open LiuBangXiangYu

namespace Submission.Obl.pairing_core

/-- The piece lengths of `S` number `S.card + 1`. -/
lemma pieceLengths_length (S : Finset ℝ) : (pieceLengths S).length = S.card + 1 := by
  unfold LiuBangXiangYu.pieceLengths
  simp

/-- Telescoping: `Σ (l[i+1] - l[i]) = l.last - l.first`. -/
lemma sum_zipWith_sub_tail : ∀ (l : List ℝ),
    (List.zipWith (fun a b => b - a) l l.tail).sum = l.getLastD 0 - l.headD 0
  | [] => by simp
  | [a] => by simp
  | a :: b :: t => by
      rw [List.tail_cons, List.zipWith_cons_cons, List.sum_cons]
      have ih := sum_zipWith_sub_tail (b :: t)
      rw [List.tail_cons] at ih
      rw [ih]
      simp only [List.getLastD_cons, List.headD_cons]
      ring

/-- The piece lengths of `S` sum to `1`. -/
lemma pieceLengths_sum (S : Finset ℝ) : (pieceLengths S).sum = 1 := by
  unfold LiuBangXiangYu.pieceLengths
  rw [sum_zipWith_sub_tail]
  change (0 :: ((S.sort (· ≤ ·)) ++ [1])).getLastD 0 -
    (0 :: ((S.sort (· ≤ ·)) ++ [1])).headD 0 = 1
  rw [List.getLastD_cons, List.getLastD_concat]
  norm_num

/-- A weakly increasing list with no repetitions is strictly increasing. -/
lemma pairwise_lt_of_pairwise_le_of_nodup : ∀ {l : List ℝ},
    l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => by simp
  | a :: t, h, hn => by
      rw [List.pairwise_cons] at h ⊢
      refine ⟨fun b hb => ?_, pairwise_lt_of_pairwise_le_of_nodup h.2 (List.nodup_cons.mp hn).2⟩
      exact lt_of_le_of_ne (h.1 b hb) (fun he => (List.nodup_cons.mp hn).1 (he ▸ hb))

/-- `0 :: S.sort (· ≤ ·) ++ [1]` is strictly increasing for `S ⊆ (0,1)`. -/
lemma strictMono_cuts (S : Finset ℝ) (hS : ↑S ⊆ Set.Ioo (0 : ℝ) 1) :
    (0 :: (S.sort (· ≤ ·) ++ [1])).Pairwise (· < ·) := by
  apply pairwise_lt_of_pairwise_le_of_nodup
  · rw [List.pairwise_cons]
    constructor
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact le_of_lt (hS ((Finset.mem_sort (s := S) (r := (· ≤ ·))).mp hx)).1
      · norm_num
    · rw [List.pairwise_append]
      exact ⟨Finset.pairwise_sort S (· ≤ ·), by simp,
        fun a ha b hb => by
          rw [List.mem_singleton] at hb
          subst hb
          exact le_of_lt (hS ((Finset.mem_sort (s := S) (r := (· ≤ ·))).mp ha)).2⟩
  · rw [List.nodup_cons]
    constructor
    · intro h0
      rw [List.mem_append, List.mem_singleton] at h0
      rcases h0 with h0 | h0
      · have h := hS ((Finset.mem_sort (s := S) (r := (· ≤ ·))).mp h0)
        linarith [h.1]
      · linarith
    · refine List.Nodup.append (Finset.sort_nodup S (· ≤ ·)) (by simp) ?_
      intro a ha h1
      simp only [List.mem_singleton] at h1
      subst h1
      have h := hS ((Finset.mem_sort (s := S) (r := (· ≤ ·))).mp ha)
      linarith [h.2]

/-- Consecutive differences of a strictly increasing list are positive. -/
lemma zipWith_sub_tail_pos : ∀ (l : List ℝ), l.Pairwise (· < ·) →
    ∀ x ∈ List.zipWith (fun a b => b - a) l l.tail, 0 < x
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, hl => by
      rw [List.tail_cons, List.zipWith_cons_cons]
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have hab : a < b := (List.pairwise_cons.mp hl).1 b (by simp)
        linarith
      · exact zipWith_sub_tail_pos (b :: t) (List.pairwise_cons.mp hl).2 x hx

/-- Every piece length of `S ⊆ (0,1)` is positive. -/
lemma pieceLengths_pos (S : Finset ℝ) (hS : ↑S ⊆ Set.Ioo (0 : ℝ) 1) :
    ∀ x ∈ pieceLengths S, 0 < x := by
  unfold LiuBangXiangYu.pieceLengths
  dsimp only
  exact zipWith_sub_tail_pos _ (strictMono_cuts S hS)

/-- `2^(n+1) - 1` is positive. -/
lemma pow_two_sub_one_pos (n : ℕ) : (0 : ℝ) < 2 ^ (n + 1) - 1 := by
  have h2 : (2 : ℝ) ^ 1 ≤ 2 ^ (n + 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  norm_num at h2
  linarith

end Submission.Obl.pairing_core
