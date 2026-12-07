import Mathlib
import ChallengeDeps
import Submission.Obl.CrossLoHi__column_left_not_below
import Submission.Obl.CrossLoHi__column_right_not_above
import Submission.Obl.CrossLoHi__left_column_case
import Submission.Obl.CrossLoHi__right_order_witness

/-!
# Glue for `Submission.TightSep.cross_lo_hi` (o068)

Write `r = z.1`, `c = z.2`, `r' = z'.1`, `c' = z'.2`.  The four children say:

* `column_left_not_below` : the black cell of column `c` has row `<= r'`;
* `column_right_not_above` : the black cell of column `c'` has row `>= r`;
* `left_column_case` : if `c < c'` and the black cell of column `c` is strictly above
  `z` (`row < r`), then the black cell of column `c'` has row `<= r'`;
* `right_order_witness` : if `c' < c`, the black cell of column `c` has row in `[r, r']`
  (both bounds), so it is the witness in column `c`.

Dispatch: if `c < c'`, the black cell `b1` of column `c` is the witness when its row is
`>= r`; otherwise its row is `< r`, `left_column_case` puts the black cell of column `c'`
at row `<= r'`, `column_right_not_above` puts it at row `>= r`, and column uniqueness
identifies the two descriptions.  If `c' < c`, `right_order_witness` gives the witness in
column `c` directly.
-/

set_option maxHeartbeats 1000000 in
theorem Submission.TightSep.cross_lo_hi :
    ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val < z'.1.val → z.2.val ≠ z'.2.val → ∀ brow : Imo2025P6.Point n, brow ∈ all_black → brow.1 = z.1 → ∀ brow2 : Imo2025P6.Point n, brow2 ∈ all_black → brow2.1 = z'.1 → brow.2.val < min z.2.val z'.2.val → max z.2.val z'.2.val < brow2.2.val → ((∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z.2 ∧ z.1.val ≤ b.1.val ∧ b.1.val ≤ z'.1.val) ∨ (∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z'.2 ∧ z.1.val ≤ b.1.val ∧ b.1.val ≤ z'.1.val)) :=
  fun n hn0 h2 all_black hcard hrowinj hcolinj L D row col row2 col2 hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD S hScard hSdisj hdeg1 hdeg2 hdeg3 hdeg4 z hzS z' hz'S hzne hzlt hzcne brow hbrow hbrow1 brow2 hbrow2 hbrow21 hbrowlt hbrow2gt => by
    have hA : ∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z.2 ∧ b.1.val ≤ z'.1.val :=
      @Submission.CrossLoHi.column_left_not_below n hn0 h2 all_black hcard hrowinj hcolinj L D row col row2 col2 hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD S hScard hSdisj hdeg1 hdeg2 hdeg3 hdeg4 z hzS z' hz'S hzne hzlt hzcne brow hbrow hbrow1 brow2 hbrow2 hbrow21 hbrowlt hbrow2gt
    have hB : ∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z'.2 ∧ z.1.val ≤ b.1.val :=
      @Submission.CrossLoHi.column_right_not_above n hn0 h2 all_black hcard hrowinj hcolinj L D row col row2 col2 hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD S hScard hSdisj hdeg1 hdeg2 hdeg3 hdeg4 z hzS z' hz'S hzne hzlt hzcne brow hbrow hbrow1 brow2 hbrow2 hbrow21 hbrowlt hbrow2gt
    rcases lt_or_gt_of_ne hzcne with hord | hord
    · obtain ⟨b1, hb1, hb12, hb1le⟩ := hA
      by_cases hge : z.1.val ≤ b1.1.val
      · exact Or.inl ⟨b1, hb1, hb12, hge, hb1le⟩
      · have hlt : b1.1.val < z.1.val := by omega
        obtain ⟨b3, hb3, hb32, hb3le⟩ : ∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z'.2 ∧ b.1.val ≤ z'.1.val :=
          @Submission.CrossLoHi.left_column_case n hn0 h2 all_black hcard hrowinj hcolinj L D row col row2 col2 hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD S hScard hSdisj hdeg1 hdeg2 hdeg3 hdeg4 z hzS z' hz'S hzne hzlt hzcne brow hbrow hbrow1 brow2 hbrow2 hbrow21 hbrowlt hbrow2gt hord ⟨b1, hb1, hb12, hlt⟩
        obtain ⟨b2, hb2, hb22, hb2ge⟩ := hB
        have heq : b3 = b2 := hcolinj b3 hb3 b2 hb2 (by rw [hb32, hb22])
        rw [heq] at hb3le
        exact Or.inr ⟨b2, hb2, hb22, hb2ge, hb3le⟩
    · obtain ⟨b4, hb4, hb42, hb4ge, hb4le⟩ := @Submission.CrossLoHi.right_order_witness n hn0 h2 all_black hcard hrowinj hcolinj L D row col row2 col2 hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD S hScard hSdisj hdeg1 hdeg2 hdeg3 hdeg4 z hzS z' hz'S hzne hzlt hzcne brow hbrow hbrow1 brow2 hbrow2 hbrow21 hbrowlt hbrow2gt hord
      exact Or.inl ⟨b4, hb4, hb42, hb4ge, hb4le⟩
