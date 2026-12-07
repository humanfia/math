import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingStructure
set_option linter.unusedVariables false

/-!
# `Submission.CrossLoHi.left_column_case`

Crossed-mirror sign pattern of the tight case, left-column case `z.2 < z'.2`: if the black
cell of the column of `z` lies strictly above `z`, then the black cell of the column of `z'`
lies at row at most `z'.1`.

The proof is the five-pair order-rule argument of the parent o068's `PROOF.md`, section 3.
In a tight board (`L + D = n + 1`) the two maximum chains cover `all_black`
(`FoolingStructure.tight_union_eq`).  Write `I` for the increasing chain and `J` for the
decreasing one.  Assume for contradiction that the black cell `b2 = (t', z'.2)` of the column
of `z'` lies strictly below `z'`.  The four black cells

`A = brow`, `A' = brow2`, `b1 = (t, z.2)`, `b2 = (t', z'.2)`

satisfy, by the sign pattern `sigma z.1 < z.2 < z'.2 < sigma z'.1` and the two given
inequalities on `brow`, `brow2`:

1. `A, A'` are in increasing position (lower left, upper right);
2. `b1, A` are in decreasing position (lower right, upper left);
3. `A', b2` are in decreasing position;
4. `A, b2` are in increasing position;
5. `b1, A'` are in increasing position.

Two cells in increasing position are never both on `J`, and two cells in decreasing position
are never both on `I`.  From these, `A ∈ I` (else `A'`, `b2 ∈ I` by 1 and 4, contradicting 3)
and then `A' ∈ I` (else `b1 ∈ I` by 5, contradicting 2 together with `A ∈ I`).  Hence
`b1 ∉ I` and `b2 ∉ I` by 2 and 3, so `b1, b2 ∈ J`; but they are in increasing position, a
contradiction.
-/

namespace Submission.Obl.CrossLoHi__left_column_case

open Imo2025P6

variable {n : ℕ}

/-- Cells of an increasing chain: the lower cell has the smaller column. -/
lemma chainSet_inc_cols {L : ℕ} {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {p q : Point n}
    (hp : p ∈ Submission.Lib.FoolingStructure.chainSet row col)
    (hq : q ∈ Submission.Lib.FoolingStructure.chainSet row col)
    (h : p.1.val < q.1.val) : p.2.val < q.2.val := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
  exact hcol i j (Submission.Lib.FoolingStructure.lt_of_lt_of_monotone hrow h)

/-- Cells of a decreasing chain: the lower cell has the larger column. -/
lemma chainSet_dec_cols {D : ℕ} {row2 col2 : Fin D → Fin n}
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {p q : Point n}
    (hp : p ∈ Submission.Lib.FoolingStructure.chainSet row2 col2)
    (hq : q ∈ Submission.Lib.FoolingStructure.chainSet row2 col2)
    (h : p.1.val < q.1.val) : q.2.val < p.2.val := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
  exact hcol2 i j (Submission.Lib.FoolingStructure.lt_of_lt_of_monotone hrow2 h)

/-- An increasing pair of black cells is never contained in the decreasing chain. -/
lemma not_both_dec {D : ℕ} {row2 col2 : Fin D → Fin n}
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {p q : Point n}
    (hp : p ∈ Submission.Lib.FoolingStructure.chainSet row2 col2)
    (hq : q ∈ Submission.Lib.FoolingStructure.chainSet row2 col2)
    (hrow : p.1.val < q.1.val) (hcol : p.2.val < q.2.val) : False :=
  lt_asymm (chainSet_dec_cols hrow2 hcol2 hp hq hrow) hcol

/-- A decreasing pair of black cells is never contained in the increasing chain. -/
lemma not_both_inc {L : ℕ} {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {p q : Point n}
    (hp : p ∈ Submission.Lib.FoolingStructure.chainSet row col)
    (hq : q ∈ Submission.Lib.FoolingStructure.chainSet row col)
    (hrow' : p.1.val < q.1.val) (hcol' : q.2.val < p.2.val) : False :=
  lt_asymm (chainSet_inc_cols hrow hcol hp hq hrow') hcol'

end Submission.Obl.CrossLoHi__left_column_case

open Submission.Obl.CrossLoHi__left_column_case in
theorem Submission.CrossLoHi.left_column_case : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val < z'.1.val → z.2.val ≠ z'.2.val → ∀ brow : Imo2025P6.Point n, brow ∈ all_black → brow.1 = z.1 → ∀ brow2 : Imo2025P6.Point n, brow2 ∈ all_black → brow2.1 = z'.1 → brow.2.val < min z.2.val z'.2.val → max z.2.val z'.2.val < brow2.2.val → z.2.val < z'.2.val → (∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z.2 ∧ b.1.val < z.1.val) → (∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z'.2 ∧ b.1.val ≤ z'.1.val) := by
  intro n inst h2 B hcard hinjrow hinjcol L D row col row2 col2
    hmem hrow hcol hmem2 hrow2 hcol2 hLmax hDmax hLD
    S hScard hSnotB hleft hright habove hbelow
    z hzS z' hz'S hzne hzrow hzcol
    brow hbrowM hbrow1 brow2 hbrow2M hbrow2_1 hbrow_lo hbrow2_hi hcolorder hb1
  classical
  -- the frozen hypotheses are in `.val` form; the library wants `Fin` equality
  have hinjrow' : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q :=
    fun p hp q hq h => hinjrow p hp q hq (by rw [h])
  have hinjcol' : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q :=
    fun p hp q hq h => hinjcol p hp q hq (by rw [h])
  -- ## The two chains cover the board
  have hcover : Submission.Lib.FoolingStructure.chainSet row col ∪
      Submission.Lib.FoolingStructure.chainSet row2 col2 = B :=
    Submission.Lib.FoolingStructure.tight_union_eq (B := B) hrow hcol hrow2 hcol2
      hmem hmem2 hcard hLD
  have hcover' : ∀ p : Imo2025P6.Point n, p ∈ B ↔
      p ∈ Submission.Lib.FoolingStructure.chainSet row col ∪
        Submission.Lib.FoolingStructure.chainSet row2 col2 := by
    intro p; rw [hcover]
  have memIJ_of_mem : ∀ p : Imo2025P6.Point n, p ∈ B →
      p ∈ Submission.Lib.FoolingStructure.chainSet row col ∨
        p ∈ Submission.Lib.FoolingStructure.chainSet row2 col2 :=
    fun p hp => Finset.mem_union.mp ((hcover' p).mp hp)
  have memJ_of_notI : ∀ p : Imo2025P6.Point n, p ∈ B →
      p ∉ Submission.Lib.FoolingStructure.chainSet row col →
        p ∈ Submission.Lib.FoolingStructure.chainSet row2 col2 := by
    intro p hpB hpI
    rcases memIJ_of_mem p hpB with h | h
    · exact absurd h hpI
    · exact h
  have memI_of_notJ : ∀ p : Imo2025P6.Point n, p ∈ B →
      p ∉ Submission.Lib.FoolingStructure.chainSet row2 col2 →
        p ∈ Submission.Lib.FoolingStructure.chainSet row col := by
    intro p hpB hpJ
    rcases memIJ_of_mem p hpB with h | h
    · exact h
    · exact absurd h hpJ
  -- ## The black cell of the column of `z'`
  obtain ⟨t', hb2⟩ := Submission.Lib.FoolingStructure.exists_black_col hcard hinjcol' z'.2
  -- ## Suppose it lies strictly below `z'`
  by_contra hno
  have ht' : z'.1.val < t'.val := by
    by_contra h
    exact hno ⟨(t', z'.2), hb2, rfl, (not_lt.mp h)⟩
  -- ## The black cell `b1` of the column of `z`, strictly above `z`
  obtain ⟨b1, hb1M, hb1col, hb1lt⟩ := hb1
  -- ## Elementwise comparisons
  have hbrow_lt_c : brow.2.val < z.2.val := lt_of_lt_of_le hbrow_lo (min_le_left _ _)
  have hbrow_lt_c' : brow.2.val < z'.2.val := lt_of_lt_of_le hbrow_lo (min_le_right _ _)
  have hc_lt_brow2 : z.2.val < brow2.2.val := lt_of_le_of_lt (le_max_left _ _) hbrow2_hi
  have hc'_lt_brow2 : z'.2.val < brow2.2.val := lt_of_le_of_lt (le_max_right _ _) hbrow2_hi
  have hbrow_lt_brow2 : brow.2.val < brow2.2.val :=
    lt_trans hbrow_lt_c (lt_trans hcolorder hc'_lt_brow2)
  have hAA_row : brow.1.val < brow2.1.val := by rw [hbrow1, hbrow2_1]; exact hzrow
  have hb1A_row : b1.1.val < brow.1.val := by rw [hbrow1]; exact hb1lt
  have hb1A'_row : b1.1.val < brow2.1.val := by
    rw [hbrow2_1]; exact lt_trans hb1lt hzrow
  have hA'b2_row : brow2.1.val < t'.val := by rw [hbrow2_1]; exact ht'
  have hAb2_row : brow.1.val < t'.val := by rw [hbrow1]; exact lt_trans hzrow ht'
  have hb1_col : brow.2.val < b1.2.val := by rw [hb1col]; exact hbrow_lt_c
  have hb1A'_col : b1.2.val < brow2.2.val := by
    rw [hb1col]; exact lt_trans hcolorder hc'_lt_brow2
  have hb1b2_row : b1.1.val < t'.val := lt_trans hb1lt (lt_trans hzrow ht')
  have hb1b2_col : b1.2.val < z'.2.val := by rw [hb1col]; exact hcolorder
  -- ## `A = brow` lies on the increasing chain
  have hA_I : brow ∈ Submission.Lib.FoolingStructure.chainSet row col := by
    by_contra hAI
    have hAJ : brow ∈ Submission.Lib.FoolingStructure.chainSet row2 col2 :=
      memJ_of_notI brow hbrowM hAI
    have hA'J : brow2 ∉ Submission.Lib.FoolingStructure.chainSet row2 col2 :=
      fun h => not_both_dec hrow2 hcol2 hAJ h hAA_row hbrow_lt_brow2
    have hA'_I : brow2 ∈ Submission.Lib.FoolingStructure.chainSet row col :=
      memI_of_notJ brow2 hbrow2M hA'J
    have hb2J : (t', z'.2) ∉ Submission.Lib.FoolingStructure.chainSet row2 col2 :=
      fun h => not_both_dec hrow2 hcol2 hAJ h hAb2_row hbrow_lt_c'
    have hb2_I : (t', z'.2) ∈ Submission.Lib.FoolingStructure.chainSet row col :=
      memI_of_notJ (t', z'.2) hb2 hb2J
    exact not_both_inc hrow hcol hA'_I hb2_I hA'b2_row hc'_lt_brow2
  -- ## `A' = brow2` lies on the increasing chain
  have hA'_I : brow2 ∈ Submission.Lib.FoolingStructure.chainSet row col := by
    by_contra hA'I
    have hA'J : brow2 ∈ Submission.Lib.FoolingStructure.chainSet row2 col2 :=
      memJ_of_notI brow2 hbrow2M hA'I
    have hb1J : b1 ∉ Submission.Lib.FoolingStructure.chainSet row2 col2 :=
      fun h => not_both_dec hrow2 hcol2 h hA'J hb1A'_row hb1A'_col
    have hb1I : b1 ∈ Submission.Lib.FoolingStructure.chainSet row col :=
      memI_of_notJ b1 hb1M hb1J
    exact not_both_inc hrow hcol hb1I hA_I hb1A_row hb1_col
  -- ## `b1` and `b2` are therefore both on the decreasing chain
  have hb1J : b1 ∈ Submission.Lib.FoolingStructure.chainSet row2 col2 := by
    refine memJ_of_notI b1 hb1M ?_
    intro hb1I
    exact not_both_inc hrow hcol hb1I hA_I hb1A_row hb1_col
  have hb2J : (t', z'.2) ∈ Submission.Lib.FoolingStructure.chainSet row2 col2 := by
    refine memJ_of_notI (t', z'.2) hb2 ?_
    intro hb2I
    exact not_both_inc hrow hcol hA'_I hb2I hA'b2_row hc'_lt_brow2
  -- ## But they are in increasing position: contradiction with `J` decreasing
  exact not_both_dec hrow2 hcol2 hb1J hb2J hb1b2_row hb1b2_col
