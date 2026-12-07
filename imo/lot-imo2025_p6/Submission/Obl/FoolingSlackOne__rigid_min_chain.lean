import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__rigid_counts_inc
import Submission.Obl.FoolingSlackOne__rigid_counts_dec
import Submission.Obl.FoolingSlackOne__rigid_arith
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackOne.rigid_min_chain`

In the rigid case both maximum chain lengths are at least 4.  The proof is the glue of
the split: `rigid_counts_inc` and `rigid_counts_dec` extract, from the essentiality
hypothesis and the maximality of the two chains, the two counting conditions (CI) and
(CD); `rigid_arith` turns those conditions into `4 ≤ L` and `4 ≤ D`.
-/

theorem Submission.FoolingSlackOne.rigid_min_chain : ∀ (n : ℕ), 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x)))) → 4 ≤ L ∧ 4 ≤ D := by
  intro n hn all_black hcard hrow hcol L D row col row2 col2 h1 h2 h3 h4 h5 h6 hmaxL hmaxD hsum hess
  exact Submission.FoolingSlackOne.rigid_arith n hn all_black hcard hrow hcol L D row col row2 col2 h1 h2 h3 h4 h5 h6 hmaxL hmaxD hsum hess
    (Submission.FoolingSlackOne.rigid_counts_inc n hn all_black hcard hrow hcol L D row col row2 col2 h1 h2 h3 h4 h5 h6 hmaxL hmaxD hsum hess)
    (Submission.FoolingSlackOne.rigid_counts_dec n hn all_black hcard hrow hcol L D row col row2 col2 h1 h2 h3 h4 h5 h6 hmaxL hmaxD hsum hess)
