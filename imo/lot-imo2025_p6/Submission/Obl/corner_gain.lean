import Mathlib
import ChallengeDeps
import Submission.Lib.BoundaryThin
set_option linter.unusedVariables false

/-!
# `Submission.corner_gain`

Corner gain. If a corner cell of the board is black, then it already satisfies the choice
conclusion: its row and column carry at least `1 + [it lies on every longest increasing
chain] + [it lies on every longest decreasing chain]` one-cell-tall or one-cell-wide tiles.

The proof has two parts.

* A tile of height one in the first/last row and a tile of width one in the first/last
  column exist (`Submission.Lib.BoundaryThin`).  For a corner cell `(r,c)` both `r` and `c`
  are a first or last index, so the `r`-filter and the `c`-filter of the frozen statement
  are both nonempty, and their cardinalities sum to at least `2`.

* No corner is essential in the "diagonal-opposite" kind.  An increasing chain through
  `(0,n-1)` (or `(n-1,0)`) has length `1`: row `0` forces it to be the first element and
  column `n-1` forces it to be the first element (and symmetrically for the other corner).
  Likewise a decreasing chain through `(0,0)` or `(n-1,n-1)` has length `1`.  Since
  `all_black.card = n ≥ 2`, there is a black cell other than the corner, whose length-one
  chain avoids it; so the corresponding essentiality hypothesis fails.  Hence the two
  essentiality hypotheses of the fourth conjunct cannot hold together.
-/

namespace Submission.Obl.corner_gain

open Imo2025P6

variable {n : ℕ} [NeZero n]

/-! ## Boundary rows and columns carry a thin tile -/

/-- When `r` is the first or the last row, the tiles of height one in row `r` form a
nonempty family. -/
theorem row_tiles_card_pos {all_black : Finset (Imo2025P6.Point n)}
    {partition : Finset (Imo2025P6.Matilda n all_black)}
    (hv : Imo2025P6.IsValidConfiguration n all_black partition) (hn : 2 ≤ n) {r : Fin n}
    (hr : r.val = 0 ∨ r.val = n - 1) :
    0 < (@Finset.filter (Imo2025P6.Matilda n all_black)
      (fun M => M.x_min = r.val ∧ M.x_max = r.val) (Classical.decPred _) partition).card := by
  rw [show @Finset.filter (Imo2025P6.Matilda n all_black)
        (fun M => M.x_min = r.val ∧ M.x_max = r.val) (Classical.decPred _) partition
      = partition.filter (fun M => M.x_min = r.val ∧ M.x_max = r.val) from
    Finset.filter_congr_decidable partition _ (Classical.decPred _)]
  rcases hr with hr | hr
  · obtain ⟨M, hM, hx1, hx2⟩ :=
      Submission.Lib.BoundaryThin.exists_height_one_tile_row_zero hn hv
    exact Finset.card_pos.mpr
      ⟨M, Finset.mem_filter.mpr ⟨hM, hx1.trans hr.symm, hx2.trans hr.symm⟩⟩
  · obtain ⟨M, hM, hx1, hx2⟩ :=
      Submission.Lib.BoundaryThin.exists_height_one_tile_row_last hn hv
    exact Finset.card_pos.mpr
      ⟨M, Finset.mem_filter.mpr ⟨hM, hx1.trans hr.symm, hx2.trans hr.symm⟩⟩

/-- When `c` is the first or the last column, the tiles of width one in column `c` form a
nonempty family. -/
theorem col_tiles_card_pos {all_black : Finset (Imo2025P6.Point n)}
    {partition : Finset (Imo2025P6.Matilda n all_black)}
    (hv : Imo2025P6.IsValidConfiguration n all_black partition) (hn : 2 ≤ n) {c : Fin n}
    (hc : c.val = 0 ∨ c.val = n - 1) :
    0 < (@Finset.filter (Imo2025P6.Matilda n all_black)
      (fun M => M.y_min = c.val ∧ M.y_max = c.val) (Classical.decPred _) partition).card := by
  rw [show @Finset.filter (Imo2025P6.Matilda n all_black)
        (fun M => M.y_min = c.val ∧ M.y_max = c.val) (Classical.decPred _) partition
      = partition.filter (fun M => M.y_min = c.val ∧ M.y_max = c.val) from
    Finset.filter_congr_decidable partition _ (Classical.decPred _)]
  rcases hc with hc | hc
  · obtain ⟨M, hM, hy1, hy2⟩ :=
      Submission.Lib.BoundaryThin.exists_width_one_tile_col_zero hn hv
    exact Finset.card_pos.mpr
      ⟨M, Finset.mem_filter.mpr ⟨hM, hy1.trans hc.symm, hy2.trans hc.symm⟩⟩
  · obtain ⟨M, hM, hy1, hy2⟩ :=
      Submission.Lib.BoundaryThin.exists_width_one_tile_col_last hn hv
    exact Finset.card_pos.mpr
      ⟨M, Finset.mem_filter.mpr ⟨hM, hy1.trans hc.symm, hy2.trans hc.symm⟩⟩

/-! ## Where a chain can sit at a corner -/

/-- In a strictly increasing sequence of rows, an entry equal to `0` is the first one. -/
theorem index_eq_zero_of_row_inc {D : ℕ} {row' : Fin D → Fin n}
    (hmono : ∀ i j : Fin D, i < j → row' i < row' j) {i : Fin D}
    (hi : (row' i).val = 0) : i.val = 0 := by
  by_contra hne
  have hpos : 0 < i.val := Nat.pos_of_ne_zero hne
  have hiD : i.val < D := i.isLt
  let j : Fin D := ⟨0, by omega⟩
  have hji : j < i := by
    show (j : Fin D).val < i.val
    simp only [j]
    exact hpos
  have hlt : row' j < row' i := hmono j i hji
  have hltv : (row' j).val < (row' i).val := hlt
  omega

/-- In a strictly increasing sequence of rows, an entry equal to `n - 1` is the last one. -/
theorem index_eq_last_of_row_inc {D : ℕ} {row' : Fin D → Fin n}
    (hmono : ∀ i j : Fin D, i < j → row' i < row' j) {i : Fin D}
    (hi : (row' i).val = n - 1) : i.val = D - 1 := by
  by_contra hne
  have hiD : i.val < D := i.isLt
  have hlt : i.val < D - 1 := by omega
  let j : Fin D := ⟨D - 1, by omega⟩
  have hij : i < j := by
    show i.val < (j : Fin D).val
    simp only [j]
    exact hlt
  have hlt2 : row' i < row' j := hmono i j hij
  have hltv : (row' i).val < (row' j).val := hlt2
  have hj : (row' j).val < n := (row' j).isLt
  omega

/-- In a strictly decreasing sequence of columns, an entry equal to `0` is the last one. -/
theorem index_eq_last_of_col_dec {D : ℕ} {col' : Fin D → Fin n}
    (hmono : ∀ i j : Fin D, i < j → col' j < col' i) {i : Fin D}
    (hi : (col' i).val = 0) : i.val = D - 1 := by
  by_contra hne
  have hiD : i.val < D := i.isLt
  have hlt : i.val < D - 1 := by omega
  let j : Fin D := ⟨D - 1, by omega⟩
  have hij : i < j := by
    show i.val < (j : Fin D).val
    simp only [j]
    exact hlt
  have hlt2 : col' j < col' i := hmono i j hij
  have hltv : (col' j).val < (col' i).val := hlt2
  omega

/-- In a strictly decreasing sequence of columns, an entry equal to `n - 1` is the first
one. -/
theorem index_eq_zero_of_col_dec {D : ℕ} {col' : Fin D → Fin n}
    (hmono : ∀ i j : Fin D, i < j → col' j < col' i) {i : Fin D}
    (hi : (col' i).val = n - 1) : i.val = 0 := by
  by_contra hne
  have hpos : 0 < i.val := Nat.pos_of_ne_zero hne
  have hiD : i.val < D := i.isLt
  let j : Fin D := ⟨0, by omega⟩
  have hji : j < i := by
    show (j : Fin D).val < i.val
    simp only [j]
    exact hpos
  have hlt2 : col' i < col' j := hmono j i hji
  have hltv : (col' i).val < (col' j).val := hlt2
  have hj : (col' j).val < n := (col' j).isLt
  omega

/-- A decreasing chain through a corner that is essential in no decreasing chain can only
have length one: `(0,0)` is first (row `0`) and last (column `0`), and `(n-1,n-1)` is last
(row `n-1`) and first (column `n-1`). -/
theorem dec_chain_length_one_of_corner {D : ℕ} {r c : Fin n} {row' col' : Fin D → Fin n}
    (hrowmono : ∀ i j : Fin D, i < j → row' i < row' j)
    (hcolmono : ∀ i j : Fin D, i < j → col' j < col' i)
    (hb : (r.val = 0 ∧ c.val = 0) ∨ (r.val = n - 1 ∧ c.val = n - 1))
    {i : Fin D} (hir : row' i = r) (hic : col' i = c) : D = 1 := by
  rcases hb with ⟨hr, hc⟩ | ⟨hr, hc⟩
  · have h1 : i.val = 0 := index_eq_zero_of_row_inc hrowmono (by rw [hir, hr])
    have h2 : i.val = D - 1 := index_eq_last_of_col_dec hcolmono (by rw [hic, hc])
    have hiD : i.val < D := i.isLt
    omega
  · have h1 : i.val = D - 1 := index_eq_last_of_row_inc hrowmono (by rw [hir, hr])
    have h2 : i.val = 0 := index_eq_zero_of_col_dec hcolmono (by rw [hic, hc])
    have hiD : i.val < D := i.isLt
    omega

/-- An increasing chain through `(0,n-1)` or `(n-1,0)` has length one: `(0,n-1)` is first
in both coordinates, and `(n-1,0)` is last in both. -/
theorem inc_chain_length_one_of_corner {L : ℕ} {r c : Fin n} {row' col' : Fin L → Fin n}
    (hrowmono : ∀ i j : Fin L, i < j → row' i < row' j)
    (hcolmono : ∀ i j : Fin L, i < j → col' i < col' j)
    (hb : (r.val = 0 ∧ c.val = n - 1) ∨ (r.val = n - 1 ∧ c.val = 0))
    {i : Fin L} (hir : row' i = r) (hic : col' i = c) : L = 1 := by
  rcases hb with ⟨hr, hc⟩ | ⟨hr, hc⟩
  · have h1 : i.val = 0 := index_eq_zero_of_row_inc hrowmono (by rw [hir, hr])
    have h2 : i.val = L - 1 := index_eq_last_of_row_inc hcolmono (by rw [hic, hc])
    have hiD : i.val < L := i.isLt
    omega
  · have h1 : i.val = L - 1 := index_eq_last_of_row_inc hrowmono (by rw [hir, hr])
    have h2 : i.val = 0 := index_eq_zero_of_row_inc hcolmono (by rw [hic, hc])
    have hiD : i.val < L := i.isLt
    omega

/-- With `n ≥ 2` and `n` black cells there is a black cell different from a given cell. -/
theorem exists_other_black {all_black : Finset (Imo2025P6.Point n)}
    (hcard : all_black.card = n) (hn : 2 ≤ n) (r c : Fin n) :
    ∃ p ∈ all_black, p ≠ (r, c) := by
  have h2 : 1 < all_black.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h2
  by_cases hax : a = (r, c)
  · refine ⟨b, hb, ?_⟩
    intro hbax
    exact hab (hax.trans hbax.symm)
  · exact ⟨a, ha, hax⟩

/-- The decreasing essentiality hypothesis fails at `(0,0)` and at `(n-1,n-1)`. -/
theorem false_of_dec_corner {all_black : Finset (Imo2025P6.Point n)} {D : ℕ}
    {r c : Fin n} {row2 col2 : Fin D → Fin n}
    (hrow2 : ∀ i : Fin D, (row2 i, col2 i) ∈ all_black)
    (hrowinc : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcoldec : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hcard : all_black.card = n) (hn : 2 ≤ n)
    (hb : (r.val = 0 ∧ c.val = 0) ∨ (r.val = n - 1 ∧ c.val = n - 1))
    (hD : ∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) →
      (∀ i j : Fin D, i < j → row' i < row' j) →
      (∀ i j : Fin D, i < j → col' j < col' i) →
      ∃ i : Fin D, row' i = r ∧ col' i = c) : False := by
  obtain ⟨i, hir, hic⟩ := hD row2 col2 hrow2 hrowinc hcoldec
  have hD1 : D = 1 := dec_chain_length_one_of_corner hrowinc hcoldec hb hir hic
  obtain ⟨p, hp, hpx⟩ := exists_other_black hcard hn r c
  have hmem : ∀ i : Fin D, ((fun _ : Fin D => p.1) i, (fun _ : Fin D => p.2) i) ∈ all_black := by
    intro i
    simpa using hp
  have hinc : ∀ i j : Fin D, i < j → (fun _ : Fin D => p.1) i < (fun _ : Fin D => p.1) j := by
    intro i j hij
    have hiD : i.val < D := i.isLt
    have hjD : j.val < D := j.isLt
    have hijv : i.val < j.val := hij
    omega
  have hdec : ∀ i j : Fin D, i < j → (fun _ : Fin D => p.2) j < (fun _ : Fin D => p.2) i := by
    intro i j hij
    have hiD : i.val < D := i.isLt
    have hjD : j.val < D := j.isLt
    have hijv : i.val < j.val := hij
    omega
  obtain ⟨i', hi'r, hi'c⟩ := hD (fun _ => p.1) (fun _ => p.2) hmem hinc hdec
  exact hpx (Prod.ext hi'r hi'c)

/-- The increasing essentiality hypothesis fails at `(0,n-1)` and at `(n-1,0)`. -/
theorem false_of_inc_corner {all_black : Finset (Imo2025P6.Point n)} {L : ℕ}
    {r c : Fin n} {row col : Fin L → Fin n}
    (hrow : ∀ i : Fin L, (row i, col i) ∈ all_black)
    (hrowinc : ∀ i j : Fin L, i < j → row i < row j)
    (hcolinc : ∀ i j : Fin L, i < j → col i < col j)
    (hcard : all_black.card = n) (hn : 2 ≤ n)
    (hb : (r.val = 0 ∧ c.val = n - 1) ∨ (r.val = n - 1 ∧ c.val = 0))
    (hL : ∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) →
      (∀ i j : Fin L, i < j → row' i < row' j) →
      (∀ i j : Fin L, i < j → col' i < col' j) →
      ∃ i : Fin L, row' i = r ∧ col' i = c) : False := by
  obtain ⟨i, hir, hic⟩ := hL row col hrow hrowinc hcolinc
  have hL1 : L = 1 := inc_chain_length_one_of_corner hrowinc hcolinc hb hir hic
  obtain ⟨p, hp, hpx⟩ := exists_other_black hcard hn r c
  have hmem : ∀ i : Fin L, ((fun _ : Fin L => p.1) i, (fun _ : Fin L => p.2) i) ∈ all_black := by
    intro i
    simpa using hp
  have hinc : ∀ i j : Fin L, i < j → (fun _ : Fin L => p.1) i < (fun _ : Fin L => p.1) j := by
    intro i j hij
    have hiD : i.val < L := i.isLt
    have hjD : j.val < L := j.isLt
    have hijv : i.val < j.val := hij
    omega
  have hincc : ∀ i j : Fin L, i < j → (fun _ : Fin L => p.2) i < (fun _ : Fin L => p.2) j := by
    intro i j hij
    have hiD : i.val < L := i.isLt
    have hjD : j.val < L := j.isLt
    have hijv : i.val < j.val := hij
    omega
  obtain ⟨i', hi'r, hi'c⟩ := hL (fun _ => p.1) (fun _ => p.2) hmem hinc hincc
  exact hpx (Prod.ext hi'r hi'c)

end Submission.Obl.corner_gain

theorem Submission.corner_gain : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)) (partition : Finset (Imo2025P6.Matilda n all_black)), Imo2025P6.IsValidConfiguration n all_black partition → ∀ (L : ℕ) (row col : Fin L → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → ∀ (D : ℕ) (row2 col2 : Fin D → Fin n), (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → ∀ (r c : Fin n), (r, c) ∈ all_black → (r.val = 0 ∨ r.val = n - 1) → (c.val = 0 ∨ c.val = n - 1) → 1 ≤ ((@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.x_min = r.val ∧ M.x_max = r.val) (Classical.decPred _) partition).card + (@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.y_min = c.val ∧ M.y_max = c.val) (Classical.decPred _) partition).card) ∧ ((∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → ∃ i : Fin L, row' i = r ∧ col' i = c) → 2 ≤ ((@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.x_min = r.val ∧ M.x_max = r.val) (Classical.decPred _) partition).card + (@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.y_min = c.val ∧ M.y_max = c.val) (Classical.decPred _) partition).card)) ∧ ((∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) → (∀ i j : Fin D, i < j → row' i < row' j) → (∀ i j : Fin D, i < j → col' j < col' i) → ∃ i : Fin D, row' i = r ∧ col' i = c) → 2 ≤ ((@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.x_min = r.val ∧ M.x_max = r.val) (Classical.decPred _) partition).card + (@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.y_min = c.val ∧ M.y_max = c.val) (Classical.decPred _) partition).card)) ∧ ((∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → ∃ i : Fin L, row' i = r ∧ col' i = c) → (∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) → (∀ i j : Fin D, i < j → row' i < row' j) → (∀ i j : Fin D, i < j → col' j < col' i) → ∃ i : Fin D, row' i = r ∧ col' i = c) → 3 ≤ ((@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.x_min = r.val ∧ M.x_max = r.val) (Classical.decPred _) partition).card + (@Finset.filter (Imo2025P6.Matilda n all_black) (fun M => M.y_min = c.val ∧ M.y_max = c.val) (Classical.decPred _) partition).card)) := by
  intro n _ hn all_black partition hv L row col hrow hinc hcol hmaxL D row2 col2 hrow2 hinc2 hdec2 hmaxD r c hblack hr hc
  have h1 := Submission.Obl.corner_gain.row_tiles_card_pos (n := n) hv hn hr
  have h2 := Submission.Obl.corner_gain.col_tiles_card_pos (n := n) hv hn hc
  have hk2 : 2 ≤ (@Finset.filter (Imo2025P6.Matilda n all_black)
      (fun M => M.x_min = r.val ∧ M.x_max = r.val) (Classical.decPred _) partition).card +
      (@Finset.filter (Imo2025P6.Matilda n all_black)
      (fun M => M.y_min = c.val ∧ M.y_max = c.val) (Classical.decPred _) partition).card := by
    omega
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro _
    exact hk2
  · intro _
    exact hk2
  · intro hL hD
    exfalso
    rcases hr with hr0 | hrN <;> rcases hc with hc0 | hcN
    · exact Submission.Obl.corner_gain.false_of_dec_corner (n := n) hrow2 hinc2 hdec2 hv.1 hn
        (Or.inl ⟨hr0, hc0⟩) hD
    · exact Submission.Obl.corner_gain.false_of_inc_corner (n := n) hrow hinc hcol hv.1 hn
        (Or.inl ⟨hr0, hcN⟩) hL
    · exact Submission.Obl.corner_gain.false_of_inc_corner (n := n) hrow hinc hcol hv.1 hn
        (Or.inr ⟨hrN, hc0⟩) hL
    · exact Submission.Obl.corner_gain.false_of_dec_corner (n := n) hrow2 hinc2 hdec2 hv.1 hn
        (Or.inr ⟨hrN, hcN⟩) hD
