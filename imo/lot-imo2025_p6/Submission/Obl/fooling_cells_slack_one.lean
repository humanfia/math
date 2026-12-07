import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__free_case
import Submission.Obl.FoolingSlackOne__rigid_case
set_option linter.unusedVariables false

/-!
# `Submission.fooling_cells_slack_one`

Edge slack case (`L + D = n`) of the separated-cell lemma, proved from the two children:

* `Submission.FoolingSlackOne.free_case`: the case in which some black cell is avoided both by a
  maximum increasing chain and by a maximum decreasing chain (equivalently: the board is a tight
  board of size `n - 1` plus one inserted black cell);
* `Submission.FoolingSlackOne.rigid_case`: the case in which every black cell is essential for
  one of the two chain types (equivalently: the board is the disjoint union of a maximum
  increasing chain and a maximum decreasing chain).

The glue is the exhaustive case split on the existence of a free black cell.
-/

theorem Submission.fooling_cells_slack_one : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2 := by
  intro n hn h2 all_black hcard hrow hcol L D row col row2 col2
    hmem hmr hmc hmem2 hmr2 hmc2 hmaxL hmaxD hLD
  by_cases hfree : ∃ x : Imo2025P6.Point n, x ∈ all_black ∧
    (∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x))
  · exact Submission.FoolingSlackOne.free_case n h2 all_black hcard hrow hcol L D row col
      row2 col2 hmem hmr hmc hmem2 hmr2 hmc2 hmaxL hmaxD hLD hfree
  · exact Submission.FoolingSlackOne.rigid_case n h2 all_black hcard hrow hcol L D row col
      row2 col2 hmem hmr hmc hmem2 hmr2 hmc2 hmaxL hmaxD hLD
      (fun x hx hf => hfree ⟨x, hx, hf⟩)
