import Mathlib
import ChallengeDeps
import Submission.Obl.fooling_cells_slack_one
import Submission.Obl.FoolingSlackMany__two
import Submission.Obl.FoolingSlackMany__meet
import Submission.Obl.FoolingSlackMany__disjoint
set_option linter.unusedVariables false

/-!
# `Submission.fooling_cells_slack_many`

The frozen statement is the case split of the three children:
`FoolingSlackMany.two` (slack `s = 2`), `FoolingSlackMany.meet` and
`FoolingSlackMany.disjoint` (slack `s >= 3`, by whether the two given chains share a cell).
-/

theorem Submission.fooling_cells_slack_many : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2 := by
  intro n hnz hn all_black hcard hrow hcol L D row col row2 col2
    hinc hincr hincc hdecd hdecr hdecc hLmax hDmax hLD
  by_cases hmeet : ∃ (i : Fin L) (j : Fin D), (row i, col i) = (row2 j, col2 j)
  · rcases lt_or_eq_of_le hLD with hlt | heq
    · exact Submission.FoolingSlackMany.meet n hn all_black hcard hrow hcol L D row col row2 col2
        hinc hincr hincc hdecd hdecr hdecc hLmax hDmax hLD ⟨hlt, hmeet⟩
    · exact Submission.FoolingSlackMany.two n hn all_black hcard hrow hcol L D row col row2 col2
        hinc hincr hincc hdecd hdecr hdecc hLmax hDmax hLD heq
  · rcases lt_or_eq_of_le hLD with hlt | heq
    · exact Submission.FoolingSlackMany.disjoint n hn all_black hcard hrow hcol L D row col row2 col2
        hinc hincr hincc hdecd hdecr hdecc hLmax hDmax hLD ⟨hlt, fun i j h => hmeet ⟨i, j, h⟩⟩
    · exact Submission.FoolingSlackMany.two n hn all_black hcard hrow hcol L D row col row2 col2
        hinc hincr hincc hdecd hdecr hdecc hLmax hDmax hLD heq
