import Mathlib
import ChallengeDeps
import Submission.Obl.SlackTwo__meet
import Submission.Obl.SlackTwo__disjoint
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackMany.two`

Split of o090 into the two cases of the two given maximum chains: they meet
(`Submission.SlackTwo.meet`) or are disjoint (`Submission.SlackTwo.disjoint`).
The glue is the case split.
-/

theorem Submission.FoolingSlackMany.two : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 1 → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2 := by
  intro n _ hn all_black hcard hrow hcol L D row col row2 col2 hmemI hincR hincC hmemD hdecR hdecC hmaxI hmaxD hle heq
  by_cases h : ∃ (i : Fin L) (j : Fin D), (row i, col i) = (row2 j, col2 j)
  · exact Submission.SlackTwo.meet n hn all_black hcard hrow hcol L D row col row2 col2 hmemI hincR hincC hmemD hdecR hdecC hmaxI hmaxD hle heq h
  · exact Submission.SlackTwo.disjoint n hn all_black hcard hrow hcol L D row col row2 col2 hmemI hincR hincC hmemD hdecR hdecC hmaxI hmaxD hle heq (fun i j hij => h ⟨i, j, hij⟩)
