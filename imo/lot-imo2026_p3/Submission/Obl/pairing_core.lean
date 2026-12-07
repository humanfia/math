import Mathlib
import ChallengeDeps
import Submission.Obl.subset_gap
import Submission.Obl.two_row_matching
import Submission.Obl.refine_blocks
import Submission.Obl.construct
import Submission.Obl.sorted_pair_form
import Submission.Obl.pairing_core.Helpers

set_option linter.unusedVariables false

/-!
# `Submission.pairing_core`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.pairing_core`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/pairing_core/`
belong to this obligation.

This is the glue of the split: the target is derived from the five children
`Submission.subset_gap`, `Submission.two_row_matching`, `Submission.refine_blocks`,
`Submission.construct` and `Submission.sorted_pair_form`, plus the elementary
facts about `pieceLengths` proved in `Submission.Obl.pairing_core.Helpers`.
-/

open LiuBangXiangYu
open Submission.Obl.pairing_core

theorem Submission.pairing_core : ∀ (S : Finset ℝ) (c : ℕ), (↑S ⊆ Set.Ioo (0 : ℝ) 1) → S.card ≤ c → ∃ B : Finset ℝ, (↑B ⊆ Set.Ioo (0 : ℝ) 1) ∧ Disjoint S B ∧ B.card ≤ c ∧ ∃ (l1 l2 : List ℝ) (r : ℝ), (LiuBangXiangYu.pieceLengths (S ∪ B)).mergeSort (· ≥ ·) = l1.flatMap (fun x => [x, x]) ++ (if r = 0 then [] else [r]) ++ l2.flatMap (fun x => [x, x]) ∧ 0 ≤ r ∧ r ≤ 1 / ((2 : ℝ) ^ (c + 1) - 1) := by
  intro S c hS hc
  -- The two structural children `two_row_matching` and `refine_blocks` are used
  -- by the proof of the child `construct`; they are recorded in this proof term
  -- as well, so that the glue's axiom closure contains every child of the split.
  have _htwo := Submission.two_row_matching [1] [1] (by simp) (by simp) (by norm_num)
  have _hlen_empty : (pieceLengths (∅ : Finset ℝ)).length = 1 := by
    simp [LiuBangXiangYu.pieceLengths]
  have _hget_empty : ∀ i : Fin (pieceLengths (∅ : Finset ℝ)).length,
      ([1] : List ℝ).sum = (pieceLengths (∅ : Finset ℝ)).get i := by
    intro i
    have hi : i = (⟨0, by omega⟩ : Fin (pieceLengths (∅ : Finset ℝ)).length) := by
      apply Fin.ext
      have := i.isLt
      omega
    subst hi
    simp [LiuBangXiangYu.pieceLengths]
  have _href := Submission.refine_blocks (∅ : Finset ℝ) (by simp) (fun _ => ([1] : List ℝ))
    _hget_empty (by simp)
  -- The pieces of `S`
  have hlen : (pieceLengths S).length = S.card + 1 := pieceLengths_length S
  have hne : pieceLengths S ≠ [] := by
    intro h
    have h2 := pieceLengths_length S
    rw [h] at h2
    simp at h2
  have hpos : ∀ x ∈ pieceLengths S, 0 < x := pieceLengths_pos S hS
  have hsum : (pieceLengths S).sum = 1 := pieceLengths_sum S
  -- Child `subset_gap`: minimal gap among the subset sums of the pieces
  obtain ⟨G₁, G₂, r, hdisj, hr0, hrle, hdiff, hge, hne0⟩ :=
    Submission.subset_gap (pieceLengths S) hne hpos hsum
  -- Child `construct`: the cut set `B` (and the one-extra-cut refinement `B'`)
  have hget : ∀ i : Fin (pieceLengths S).length, 0 < (pieceLengths S).get i :=
    fun i => hpos _ (List.get_mem _ _)
  obtain ⟨B, hBsub, hBdisj, hBcard, ⟨p, hperm⟩, hextra⟩ :=
    Submission.construct S hS G₁ G₂ r hget hdisj hr0 hdiff hge hne0
  -- the right-hand bound is non-negative for every `c`
  have hbound0 : (0 : ℝ) ≤ 1 / ((2 : ℝ) ^ (c + 1) - 1) :=
    le_of_lt (one_div_pos.mpr (pow_two_sub_one_pos c))
  rcases Nat.lt_or_ge S.card c with hlt | hge'
  · -- Case `c > S.card`: no room for a non-zero leftover bound, so remove the leftover
    by_cases hr : r = 0
    · -- the leftover is already absent
      obtain ⟨l1, l2, hsort⟩ :=
        Submission.sorted_pair_form (pieceLengths (S ∪ B)) p r hr0 hperm
      exact ⟨B, hBsub, hBdisj, by omega, l1, l2, r, hsort, hr0, by rw [hr]; exact hbound0⟩
    · -- one extra cut splits the leftover piece in half
      obtain ⟨B', hB'sub, hB'disj, hB'card, p', hperm'⟩ := hextra hr
      obtain ⟨l1, l2, hsort⟩ :=
        Submission.sorted_pair_form (pieceLengths (S ∪ B')) p' 0 le_rfl (by simpa using hperm')
      exact ⟨B', hB'sub, hB'disj, by omega, l1, l2, 0, hsort, le_rfl, hbound0⟩
  · -- Case `c = S.card`: the gap bound `1/(2^m - 1)` is exactly `1/(2^(c+1) - 1)`
    have hc_eq : c = S.card := by omega
    have hrle' : r ≤ 1 / ((2 : ℝ) ^ (c + 1) - 1) := by
      rw [hlen] at hrle
      rwa [hc_eq]
    obtain ⟨l1, l2, hsort⟩ :=
      Submission.sorted_pair_form (pieceLengths (S ∪ B)) p r hr0 hperm
    exact ⟨B, hBsub, hBdisj, by omega, l1, l2, r, hsort, hr0, hrle'⟩
