import Mathlib
import ChallengeDeps
import Submission.Obl.fooling_cells.Basic
import Submission.Obl.fooling_cells_tight
import Submission.Obl.fooling_cells_slack
set_option linter.unusedVariables false

/-!
# `Submission.fooling_cells`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.fooling_cells`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/fooling_cells/`
belong to this obligation.
-/

theorem Submission.fooling_cells : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2 := by
  intro n _ hn all_black hcard hrow hcol L D row col row2 col2 h1 h2 h3 h4 h5 h6 hmaxL hmaxD
  -- `L + D <= n + 1`: a decreasing chain shares at most one cell with a maximum increasing chain
  have hLD : L + D ≤ n + 1 :=
    Submission.Obl.fooling_cells.lis_add_lds_le hcard row col h2 h3 h1 row2 col2 h5 h6 h4
  rcases lt_or_eq_of_le hLD with hlt | heq
  · -- slack case: `L + D <= n`
    exact Submission.fooling_cells_slack n hn all_black hcard hrow hcol L D row col row2 col2
      h1 h2 h3 h4 h5 h6 hmaxL hmaxD (by omega)
  · -- tight case: `L + D = n + 1`
    exact Submission.fooling_cells_tight n hn all_black hcard hrow hcol L D row col row2 col2
      h1 h2 h3 h4 h5 h6 hmaxL hmaxD heq
