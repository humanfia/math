import Mathlib
import ChallengeDeps
import Submission.Obl.TightSep__both_hi
import Submission.Obl.TightSep__reflect_both_hi
set_option linter.unusedVariables false

/-!
# `Submission.TightSep.both_lo`

The target is the column reflection `rho(r,c) = (r, n-1-c)` of the reused obligation
`o065 TightSep.both_hi`: `rho` maps the board and the degree set to a board and degree set of
the reflected tight configuration, exchanges increasing and decreasing chains (so `L` and `D`
swap and `L + D = n + 1` is preserved), swaps the left/right and above/below slot conditions,
and turns the both_lo sign hypotheses `brow.2 < min z.2 z'.2` into the both_hi sign
hypotheses `max (rho z).2 (rho z').2 < (rho brow).2`; the conclusion (a black cell of column
`z.2` or `z'.2` with row between `z.1` and `z'.1`) is unchanged.  The whole transport is the
child `Submission.TightSep.reflect_both_hi`; used here once, applied to `o065`'s theorem.
-/

theorem Submission.TightSep.both_lo : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val < z'.1.val → z.2.val ≠ z'.2.val → ∀ brow : Imo2025P6.Point n, brow ∈ all_black → brow.1 = z.1 → ∀ brow2 : Imo2025P6.Point n, brow2 ∈ all_black → brow2.1 = z'.1 → brow.2.val < min z.2.val z'.2.val → brow2.2.val < min z.2.val z'.2.val → ((∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z.2 ∧ z.1.val ≤ b.1.val ∧ b.1.val ≤ z'.1.val) ∨ (∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z'.2 ∧ z.1.val ≤ b.1.val ∧ b.1.val ≤ z'.1.val)) := by
  intro n inst hn
  exact Submission.TightSep.reflect_both_hi n hn
    (fun all_black hcard hinj1 hinj2 =>
      Submission.TightSep.both_hi n hn all_black hcard hinj1 hinj2)
