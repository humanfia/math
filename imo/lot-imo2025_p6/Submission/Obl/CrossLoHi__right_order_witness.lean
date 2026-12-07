import Mathlib
import ChallengeDeps
import Submission.Obl.CrossLoHi__column_c_not_above
import Submission.Obl.CrossLoHi__column_left_not_below
set_option linter.unusedVariables false

/-!
# `Submission.CrossLoHi.right_order_witness`

Glue: the target is the conjunction of two bounds on the row of the (unique) black cell of
column `z.2`:

* at most `z'.1`  -- the reused obligation `o086 CrossLoHi.column_left_not_below`
  (its hypotheses are a subset of ours: it does not need `z'.2 < z.2`);
* at least `z.1`  -- the child `CrossLoHi.column_c_not_above`.

Since `all_black` has no two cells in one column, the two cells are equal.
-/

theorem Submission.CrossLoHi.right_order_witness : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val < z'.1.val → z.2.val ≠ z'.2.val → ∀ brow : Imo2025P6.Point n, brow ∈ all_black → brow.1 = z.1 → ∀ brow2 : Imo2025P6.Point n, brow2 ∈ all_black → brow2.1 = z'.1 → brow.2.val < min z.2.val z'.2.val → max z.2.val z'.2.val < brow2.2.val → z'.2.val < z.2.val → ∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z.2 ∧ z.1.val ≤ b.1.val ∧ b.1.val ≤ z'.1.val := by
  intro n inst h2 all_black hcard hrowuniq hcoluniq L D row col row2 col2
    hmem hrow hcol hmem2 hrow2 hcol2 hLmax hDmax hLD S hScard hSwhite
    hleft hright habove hbelow z hz z' hz' hne hlt hcolne brow hbrow hbrow1
    brow2 hbrow2 hbrow21 hbrow22 hmaxlt hc'
  -- lower bound: the black cell of column `z.2` is not strictly above `z`
  obtain ⟨b1, hb1mem, hb1col, hb1row⟩ :=
    Submission.CrossLoHi.column_c_not_above n h2 all_black hcard hrowuniq hcoluniq
      L D row col row2 col2 hmem hrow hcol hmem2 hrow2 hcol2 hLmax hDmax hLD
      S hScard hSwhite hleft hright habove hbelow z hz z' hz' hne hlt hcolne
      brow hbrow hbrow1 brow2 hbrow2 hbrow21 hbrow22 hmaxlt hc'
  -- upper bound: the black cell of column `z.2` is not strictly below `z'`
  obtain ⟨b2, hb2mem, hb2col, hb2row⟩ :=
    Submission.CrossLoHi.column_left_not_below n h2 all_black hcard hrowuniq hcoluniq
      L D row col row2 col2 hmem hrow hcol hmem2 hrow2 hcol2 hLmax hDmax hLD
      S hScard hSwhite hleft hright habove hbelow z hz z' hz' hne hlt hcolne
      brow hbrow hbrow1 brow2 hbrow2 hbrow21 hbrow22 hmaxlt
  -- both lie in column `z.2`, so the permutation hypothesis identifies them
  have heq : b1 = b2 := hcoluniq b1 hb1mem b2 hb2mem (by rw [hb1col, hb2col])
  refine ⟨b1, hb1mem, hb1col, hb1row, ?_⟩
  rw [heq]
  exact hb2row
