import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackOne.rigid_structure`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackOne__rigid_structure`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackOne__rigid_structure/`
belong to this obligation.
-/

theorem Submission.FoolingSlackOne.rigid_structure : ∀ (n : ℕ), 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ x : Imo2025P6.Point n, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x)))) → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) := by
  intro n _hn all_black _hcard _hrow _hcol L D row col row2 col2
    hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hess x hx
  -- If `x` lies on neither chain, each chain itself is a maximum chain avoiding `x`,
  -- contradicting the essentiality hypothesis at `x`.
  by_contra hcover
  have hInot : ∀ i : Fin L, (row i, col i) ≠ x := fun i he => hcover (Or.inl ⟨i, he⟩)
  have hJnot : ∀ i : Fin D, (row2 i, col2 i) ≠ x := fun i he => hcover (Or.inr ⟨i, he⟩)
  exact hess x hx
    ⟨⟨row, col, hI_mem, hI_row, hI_col, hInot⟩,
     ⟨row2, col2, hJ_mem, hJ_row, hJ_col, hJnot⟩⟩
