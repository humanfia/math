import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackLD5__flags.Count
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackLD5.flags`

The set of inward flags of the black cells has exactly `2n - 4` cells and consists of white
cells.

The proof is in `Submission.Obl.FoolingSlackLD5__flags.Count`: the frozen hypotheses give the
board context `Ctx` of the boxes development (via `Submission.FoolingSlackLD5.partition`), the
non-vanishing of the two level functions (`Submission.FoolingSlackLD5.level_seg`) and the four
cross inequalities (`Submission.FoolingSlackLD5.quadrant`); the strong quadrant structure of
`Structure` then separates the eight flag families into the four quadrants, each family is
counted by a bijection with an index set, and exactly four candidate flags fall off the board
(one on each side).  The whiteness is immediate: a flag shares its row or its column with its
own black cell, which is the only black cell in that row or column.
-/

theorem Submission.FoolingSlackLD5.flags : ∀ (n : ℕ), 9 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → 5 ≤ L ∧ 5 ≤ D → ∀ (k m u v : ℕ), u = k + m ∧ v = k + (D - m) ∧ 1 ≤ u ∧ u ≤ n ∧ 1 ≤ v ∧ v ≤ n ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val + (col i).val < D + 2 * i.val)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val + D - 1 < (col2 j).val + 2 * j.val)) ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val < u ∧ (col i).val < v)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val < u ∧ v ≤ (col2 j).val)) → ∀ S : Finset (Imo2025P6.Point n), (∀ z : Imo2025P6.Point n, z ∈ S ↔ ((∃ i : Fin L, i.val < k ∧ z.1.val + 1 = (row i).val ∧ z.2 = col i) ∨ (∃ i : Fin L, i.val < k ∧ z.1 = row i ∧ z.2.val + 1 = (col i).val) ∨ (∃ i : Fin L, k ≤ i.val ∧ (row i).val + 1 = z.1.val ∧ z.2 = col i) ∨ (∃ i : Fin L, k ≤ i.val ∧ z.1 = row i ∧ (col i).val + 1 = z.2.val) ∨ (∃ j : Fin D, j.val < m ∧ z.1.val + 1 = (row2 j).val ∧ z.2 = col2 j) ∨ (∃ j : Fin D, j.val < m ∧ z.1 = row2 j ∧ (col2 j).val + 1 = z.2.val) ∨ (∃ j : Fin D, m ≤ j.val ∧ (row2 j).val + 1 = z.1.val ∧ z.2 = col2 j) ∨ (∃ j : Fin D, m ≤ j.val ∧ z.1 = row2 j ∧ z.2.val + 1 = (col2 j).val))) → S.card = 2 * n - 4 ∧ (∀ z ∈ S, z ∉ all_black) := by
  intro n hn all_black hcard hrow hcol L D row col row2 col2 hI hIrow hIcol hJ hJrow hJcol
    hLmax hDmax hLD hcover h5 k m u v hstruct S hS
  obtain ⟨hu, hv, hu1, hun, hv1, hvn, hk, hm, hkI, hmJ⟩ := hstruct
  exact Submission.Obl.FoolingSlackLD5__flags.flags_main n hn all_black hcard hrow hcol
    L D row col row2 col2 hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD hcover h5
    k m u v hu hv hu1 hun hv1 hvn hk hm hkI hmJ S hS
