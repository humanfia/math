import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.kind_pattern`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.kind_pattern`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/kind_pattern/`
belong to this obligation.
-/

namespace Submission.Obl.kind_pattern

variable {n : ℕ}

/-! ## Extreme positions in a chain

The rows of a chain strictly increase, so the element whose row is `0` is its first element
and the element whose row is `n - 1` is its last one.  For increasing columns the same holds
for columns; for decreasing columns the roles of the extreme columns are exchanged: column
`n - 1` is the first element and column `0` the last one. -/

/-- In a chain with strictly increasing rows, an element of row `0` starts the chain. -/
lemma le_all_of_row_eq_zero {L : ℕ} {row : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j) {i : Fin L} (hi : (row i).val = 0) :
    ∀ k : Fin L, i ≤ k := by
  intro k
  by_contra h
  have hki : k < i := lt_of_not_ge h
  have h1 : (row k).val < (row i).val := hrow k i hki
  omega

/-- In a chain with strictly increasing rows, an element of row `n - 1` ends the chain. -/
lemma ge_all_of_row_eq_last {L : ℕ} {row : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j) {i : Fin L} (hi : (row i).val = n - 1) :
    ∀ k : Fin L, k ≤ i := by
  intro k
  by_contra h
  have hik : i < k := lt_of_not_ge h
  have h1 : (row i).val < (row k).val := hrow i k hik
  have h2 : (row k).val ≤ n - 1 := Nat.le_pred_of_lt (row k).isLt
  omega

/-- In a chain with strictly increasing columns, an element of column `0` starts the chain. -/
lemma le_all_of_col_eq_zero {L : ℕ} {col : Fin L → Fin n}
    (hcol : ∀ i j : Fin L, i < j → col i < col j) {j : Fin L} (hj : (col j).val = 0) :
    ∀ k : Fin L, j ≤ k := by
  intro k
  by_contra h
  have hkj : k < j := lt_of_not_ge h
  have h1 : (col k).val < (col j).val := hcol k j hkj
  omega

/-- In a chain with strictly increasing columns, an element of column `n - 1` ends the
chain. -/
lemma ge_all_of_col_eq_last {L : ℕ} {col : Fin L → Fin n}
    (hcol : ∀ i j : Fin L, i < j → col i < col j) {j : Fin L} (hj : (col j).val = n - 1) :
    ∀ k : Fin L, k ≤ j := by
  intro k
  by_contra h
  have hjk : j < k := lt_of_not_ge h
  have h1 : (col j).val < (col k).val := hcol j k hjk
  have h2 : (col k).val ≤ n - 1 := Nat.le_pred_of_lt (col k).isLt
  omega

/-- In a chain with strictly decreasing columns, an element of column `n - 1` starts the
chain. -/
lemma le_all_of_col_eq_last_dec {L : ℕ} {col : Fin L → Fin n}
    (hcol : ∀ i j : Fin L, i < j → col j < col i) {j : Fin L} (hj : (col j).val = n - 1) :
    ∀ k : Fin L, j ≤ k := by
  intro k
  by_contra h
  have hkj : k < j := lt_of_not_ge h
  have h1 : (col j).val < (col k).val := hcol k j hkj
  have h2 : (col k).val ≤ n - 1 := Nat.le_pred_of_lt (col k).isLt
  omega

/-- In a chain with strictly decreasing columns, an element of column `0` ends the chain. -/
lemma ge_all_of_col_eq_zero_dec {L : ℕ} {col : Fin L → Fin n}
    (hcol : ∀ i j : Fin L, i < j → col j < col i) {j : Fin L} (hj : (col j).val = 0) :
    ∀ k : Fin L, k ≤ j := by
  intro k
  by_contra h
  have hjk : j < k := lt_of_not_ge h
  have h1 : (col k).val < (col j).val := hcol j k hjk
  omega

/-! ## A chain has only one first and only one last cell

Two cells that both lie on *every* chain of one kind must therefore coincide when each of
them is forced to be the first (or each forced to be the last) element of such a chain. -/

/-- Both cells lie on every increasing `L`-chain; one has row `0`, the other column `0`.
Thus both are the first cell of every such chain, so they are equal. -/
lemma eq_of_inc_row_zero_col_zero {B : Finset (Imo2025P6.Point n)} {L : ℕ}
    {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hblack : ∀ i : Fin L, (row i, col i) ∈ B)
    {r c r' c' : Fin n} (hr : r.val = 0) (hc' : c'.val = 0)
    (e : ∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ B) →
        (∀ i j : Fin L, i < j → row' i < row' j) →
        (∀ i j : Fin L, i < j → col' i < col' j) →
        ∃ i : Fin L, row' i = r ∧ col' i = c)
    (e' : ∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ B) →
        (∀ i j : Fin L, i < j → row' i < row' j) →
        (∀ i j : Fin L, i < j → col' i < col' j) →
        ∃ i : Fin L, row' i = r' ∧ col' i = c') :
    (r, c) = (r', c') := by
  obtain ⟨i, hi1, hi2⟩ := e row col hblack hrow hcol
  obtain ⟨j, hj1, hj2⟩ := e' row col hblack hrow hcol
  have himin : ∀ k : Fin L, i ≤ k := le_all_of_row_eq_zero hrow (by rw [hi1]; exact hr)
  have hjmin : ∀ k : Fin L, j ≤ k := le_all_of_col_eq_zero hcol (by rw [hj2]; exact hc')
  have hij : i = j := le_antisymm (himin j) (hjmin i)
  exact Prod.ext (by rw [← hi1, ← hj1, hij]) (by rw [← hi2, ← hj2, hij])

/-- Both cells lie on every increasing `L`-chain; one has row `n - 1`, the other column
`n - 1`.  Thus both are the last cell of every such chain, so they are equal. -/
lemma eq_of_inc_row_last_col_last {B : Finset (Imo2025P6.Point n)} {L : ℕ}
    {row col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hblack : ∀ i : Fin L, (row i, col i) ∈ B)
    {r c r' c' : Fin n} (hr : r.val = n - 1) (hc' : c'.val = n - 1)
    (e : ∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ B) →
        (∀ i j : Fin L, i < j → row' i < row' j) →
        (∀ i j : Fin L, i < j → col' i < col' j) →
        ∃ i : Fin L, row' i = r ∧ col' i = c)
    (e' : ∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ B) →
        (∀ i j : Fin L, i < j → row' i < row' j) →
        (∀ i j : Fin L, i < j → col' i < col' j) →
        ∃ i : Fin L, row' i = r' ∧ col' i = c') :
    (r, c) = (r', c') := by
  obtain ⟨i, hi1, hi2⟩ := e row col hblack hrow hcol
  obtain ⟨j, hj1, hj2⟩ := e' row col hblack hrow hcol
  have himax : ∀ k : Fin L, k ≤ i := ge_all_of_row_eq_last hrow (by rw [hi1]; exact hr)
  have hjmax : ∀ k : Fin L, k ≤ j := ge_all_of_col_eq_last hcol (by rw [hj2]; exact hc')
  have hij : i = j := le_antisymm (hjmax i) (himax j)
  exact Prod.ext (by rw [← hi1, ← hj1, hij]) (by rw [← hi2, ← hj2, hij])

/-- Both cells lie on every decreasing `D`-chain; one has row `0`, the other column
`n - 1`.  In a decreasing chain both are the first cell, so they are equal. -/
lemma eq_of_dec_row_zero_col_last {B : Finset (Imo2025P6.Point n)} {D : ℕ}
    {row col : Fin D → Fin n}
    (hrow : ∀ i j : Fin D, i < j → row i < row j)
    (hcol : ∀ i j : Fin D, i < j → col j < col i)
    (hblack : ∀ i : Fin D, (row i, col i) ∈ B)
    {r c r' c' : Fin n} (hr : r.val = 0) (hc' : c'.val = n - 1)
    (e : ∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ B) →
        (∀ i j : Fin D, i < j → row' i < row' j) →
        (∀ i j : Fin D, i < j → col' j < col' i) →
        ∃ i : Fin D, row' i = r ∧ col' i = c)
    (e' : ∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ B) →
        (∀ i j : Fin D, i < j → row' i < row' j) →
        (∀ i j : Fin D, i < j → col' j < col' i) →
        ∃ i : Fin D, row' i = r' ∧ col' i = c') :
    (r, c) = (r', c') := by
  obtain ⟨i, hi1, hi2⟩ := e row col hblack hrow hcol
  obtain ⟨j, hj1, hj2⟩ := e' row col hblack hrow hcol
  have himin : ∀ k : Fin D, i ≤ k := le_all_of_row_eq_zero hrow (by rw [hi1]; exact hr)
  have hjmin : ∀ k : Fin D, j ≤ k :=
    le_all_of_col_eq_last_dec hcol (by rw [hj2]; exact hc')
  have hij : i = j := le_antisymm (himin j) (hjmin i)
  exact Prod.ext (by rw [← hi1, ← hj1, hij]) (by rw [← hi2, ← hj2, hij])

/-- Both cells lie on every decreasing `D`-chain; one has row `n - 1`, the other column
`0`.  In a decreasing chain both are the last cell, so they are equal. -/
lemma eq_of_dec_row_last_col_zero {B : Finset (Imo2025P6.Point n)} {D : ℕ}
    {row col : Fin D → Fin n}
    (hrow : ∀ i j : Fin D, i < j → row i < row j)
    (hcol : ∀ i j : Fin D, i < j → col j < col i)
    (hblack : ∀ i : Fin D, (row i, col i) ∈ B)
    {r c r' c' : Fin n} (hr : r.val = n - 1) (hc' : c'.val = 0)
    (e : ∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ B) →
        (∀ i j : Fin D, i < j → row' i < row' j) →
        (∀ i j : Fin D, i < j → col' j < col' i) →
        ∃ i : Fin D, row' i = r ∧ col' i = c)
    (e' : ∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ B) →
        (∀ i j : Fin D, i < j → row' i < row' j) →
        (∀ i j : Fin D, i < j → col' j < col' i) →
        ∃ i : Fin D, row' i = r' ∧ col' i = c') :
    (r, c) = (r', c') := by
  obtain ⟨i, hi1, hi2⟩ := e row col hblack hrow hcol
  obtain ⟨j, hj1, hj2⟩ := e' row col hblack hrow hcol
  have himax : ∀ k : Fin D, k ≤ i := ge_all_of_row_eq_last hrow (by rw [hi1]; exact hr)
  have hjmax : ∀ k : Fin D, k ≤ j := ge_all_of_col_eq_zero_dec hcol (by rw [hj2]; exact hc')
  have hij : i = j := le_antisymm (hjmax i) (himax j)
  exact Prod.ext (by rw [← hi1, ← hj1, hij]) (by rw [← hi2, ← hj2, hij])

/-- The propositional skeleton of `kind_pattern`.  Four boundary cells, each essential in at
least one of the two kinds; the `L`-kind of a row cell is incompatible with the `L`-kind of a
column cell, and the `D`-kind of a row cell with the `D`-kind of the other column cell.  Then
the kinds follow one of the two patterns. -/
lemma pattern_of_incompatible {A A' B B' C C' D D' : Prop}
    (h1 : A ∨ A') (h2 : B ∨ B') (h3 : C ∨ C') (h4 : D ∨ D')
    (hAC : ¬ (A ∧ C)) (hBD : ¬ (B ∧ D)) (hA'D' : ¬ (A' ∧ D')) (hB'C' : ¬ (B' ∧ C')) :
    (A ∧ B ∧ C' ∧ D') ∨ (A' ∧ B' ∧ C ∧ D) := by
  rcases h1 with hA | hA'
  · have hC' : C' := by
      rcases h3 with hC | hC'
      · exact (hAC ⟨hA, hC⟩).elim
      · exact hC'
    have hB : B := by
      rcases h2 with hB | hB'
      · exact hB
      · exact (hB'C' ⟨hB', hC'⟩).elim
    have hD' : D' := by
      rcases h4 with hD | hD'
      · exact (hBD ⟨hB, hD⟩).elim
      · exact hD'
    exact Or.inl ⟨hA, hB, hC', hD'⟩
  · have hB' : B' := by
      rcases h2 with hB | hB'
      · have hD : D := by
          rcases h4 with hD | hD'
          · exact hD
          · exact (hA'D' ⟨hA', hD'⟩).elim
        exact (hBD ⟨hB, hD⟩).elim
      · exact hB'
    have hC : C := by
      rcases h3 with hC | hC'
      · exact hC
      · exact (hB'C' ⟨hB', hC'⟩).elim
    have hD : D := by
      rcases h4 with hD | hD'
      · exact hD
      · exact (hA'D' ⟨hA', hD'⟩).elim
    exact Or.inr ⟨hA', hB', hC, hD⟩

end Submission.Obl.kind_pattern

open Submission.Obl.kind_pattern

theorem Submission.kind_pattern : ∀ (n : ℕ) [NeZero n],2 ≤ n→ ∀ (all_black : Finset (Imo2025P6.Point n)) (partition : Finset (Imo2025P6.Matilda n all_black)),Imo2025P6.IsValidConfiguration n all_black partition→ ∀ (L : ℕ) (row col : Fin L→ Fin n),(∀ i : Fin L,(row i,col i) ∈ all_black)→ (∀ i j : Fin L,i < j→ row i < row j)→ (∀ i j : Fin L,i < j→ col i < col j)→ ∀ (D : ℕ) (row2 col2 : Fin D→ Fin n),(∀ i : Fin D,(row2 i,col2 i) ∈ all_black)→ (∀ i j : Fin D,i < j→ row2 i < row2 j)→ (∀ i j : Fin D,i < j→ col2 j < col2 i)→ ∀ (r1 r2 r3 r4 c1 c2 c3 c4 : Fin n),r1.val = 0→ r2.val = n - 1→ c3.val = 0→ c4.val = n - 1→ (r1,c1) ≠ (r3,c3)→ (r2,c2) ≠ (r4,c4)→ (r1,c1) ≠ (r4,c4)→ (r2,c2) ≠ (r3,c3)→ ((∀ (row' col' : Fin L→ Fin n),(∀ i : Fin L,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin L,i < j→ row' i < row' j)→ (∀ i j : Fin L,i < j→ col' i < col' j)→ ∃ i : Fin L,row' i = r1 ∧ col' i = c1) ∨ (∀ (row' col' : Fin D→ Fin n),(∀ i : Fin D,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin D,i < j→ row' i < row' j)→ (∀ i j : Fin D,i < j→ col' j < col' i)→ ∃ i : Fin D,row' i = r1 ∧ col' i = c1))→ ((∀ (row' col' : Fin L→ Fin n),(∀ i : Fin L,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin L,i < j→ row' i < row' j)→ (∀ i j : Fin L,i < j→ col' i < col' j)→ ∃ i : Fin L,row' i = r2 ∧ col' i = c2) ∨ (∀ (row' col' : Fin D→ Fin n),(∀ i : Fin D,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin D,i < j→ row' i < row' j)→ (∀ i j : Fin D,i < j→ col' j < col' i)→ ∃ i : Fin D,row' i = r2 ∧ col' i = c2))→ ((∀ (row' col' : Fin L→ Fin n),(∀ i : Fin L,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin L,i < j→ row' i < row' j)→ (∀ i j : Fin L,i < j→ col' i < col' j)→ ∃ i : Fin L,row' i = r3 ∧ col' i = c3) ∨ (∀ (row' col' : Fin D→ Fin n),(∀ i : Fin D,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin D,i < j→ row' i < row' j)→ (∀ i j : Fin D,i < j→ col' j < col' i)→ ∃ i : Fin D,row' i = r3 ∧ col' i = c3))→ ((∀ (row' col' : Fin L→ Fin n),(∀ i : Fin L,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin L,i < j→ row' i < row' j)→ (∀ i j : Fin L,i < j→ col' i < col' j)→ ∃ i : Fin L,row' i = r4 ∧ col' i = c4) ∨ (∀ (row' col' : Fin D→ Fin n),(∀ i : Fin D,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin D,i < j→ row' i < row' j)→ (∀ i j : Fin D,i < j→ col' j < col' i)→ ∃ i : Fin D,row' i = r4 ∧ col' i = c4))→ (((∀ (row' col' : Fin L→ Fin n),(∀ i : Fin L,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin L,i < j→ row' i < row' j)→ (∀ i j : Fin L,i < j→ col' i < col' j)→ ∃ i : Fin L,row' i = r1 ∧ col' i = c1) ∧ (∀ (row' col' : Fin L→ Fin n),(∀ i : Fin L,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin L,i < j→ row' i < row' j)→ (∀ i j : Fin L,i < j→ col' i < col' j)→ ∃ i : Fin L,row' i = r2 ∧ col' i = c2) ∧ (∀ (row' col' : Fin D→ Fin n),(∀ i : Fin D,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin D,i < j→ row' i < row' j)→ (∀ i j : Fin D,i < j→ col' j < col' i)→ ∃ i : Fin D,row' i = r3 ∧ col' i = c3) ∧ (∀ (row' col' : Fin D→ Fin n),(∀ i : Fin D,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin D,i < j→ row' i < row' j)→ (∀ i j : Fin D,i < j→ col' j < col' i)→ ∃ i : Fin D,row' i = r4 ∧ col' i = c4)) ∨ ((∀ (row' col' : Fin D→ Fin n),(∀ i : Fin D,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin D,i < j→ row' i < row' j)→ (∀ i j : Fin D,i < j→ col' j < col' i)→ ∃ i : Fin D,row' i = r1 ∧ col' i = c1) ∧ (∀ (row' col' : Fin D→ Fin n),(∀ i : Fin D,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin D,i < j→ row' i < row' j)→ (∀ i j : Fin D,i < j→ col' j < col' i)→ ∃ i : Fin D,row' i = r2 ∧ col' i = c2) ∧ (∀ (row' col' : Fin L→ Fin n),(∀ i : Fin L,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin L,i < j→ row' i < row' j)→ (∀ i j : Fin L,i < j→ col' i < col' j)→ ∃ i : Fin L,row' i = r3 ∧ col' i = c3) ∧ (∀ (row' col' : Fin L→ Fin n),(∀ i : Fin L,(row' i,col' i) ∈ all_black)→ (∀ i j : Fin L,i < j→ row' i < row' j)→ (∀ i j : Fin L,i < j→ col' i < col' j)→ ∃ i : Fin L,row' i = r4 ∧ col' i = c4))) := by
  intro n _ hn all_black partition hv L row col hblack hrow hcol D row2 col2 hblack2 hrow2 hcol2
    r1 r2 r3 r4 c1 c2 c3 c4 hr1 hr2 hc3 hc4 hne13 hne24 hne14 hne23 h1 h2 h3 h4
  exact pattern_of_incompatible h1 h2 h3 h4
    (fun ⟨a, c⟩ => hne13 (eq_of_inc_row_zero_col_zero hrow hcol hblack hr1 hc3 a c))
    (fun ⟨b, d⟩ => hne24 (eq_of_inc_row_last_col_last hrow hcol hblack hr2 hc4 b d))
    (fun ⟨a, d⟩ => hne14 (eq_of_dec_row_zero_col_last hrow2 hcol2 hblack2 hr1 hc4 a d))
    (fun ⟨b, c⟩ => hne23 (eq_of_dec_row_last_col_zero hrow2 hcol2 hblack2 hr2 hc3 b c))
