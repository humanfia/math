import Mathlib
import ChallengeDeps
import Submission.Lib.BoundaryThin
set_option linter.unusedVariables false

/-!
# `Submission.boundary_row_zero`

A black cell in row `0` is not on every longest increasing chain and on every longest
decreasing chain at the same time.

Proof: let `x = (r,c)` with `r.val = 0`.  Let `y = (1, c1)` be the black cell of row `1`.
Since `x` lies on the increasing witness `(row, col)` and on the decreasing witness
`(row2, col2)`, and rows are strictly increasing in both, `x` occurs at an index of value
`0` of both.  If `c1 < c`, replace that first element of the increasing witness by `y`:
this is still an increasing chain of the same length avoiding `x` (`y`'s row is `1` and
every other row is at least `2` because row `1` has the unique black cell `y`; `y`'s column
precedes `c`).  If `c < c1`, replace the first element of the decreasing witness by `y`
similarly.  Either contradicts the essentiality of `x`.
-/

namespace Submission.Obl.boundary_row_zero

open Imo2025P6

/-- In a strictly increasing sequence of `Fin` values, an index at which the value `0`
is taken is the least index. -/
theorem val_eq_zero_of_apply_eq_zero {n L : ℕ} {f : Fin L → Fin n}
    (hf : ∀ i j : Fin L, i < j → f i < f j) {i : Fin L} {r : Fin n}
    (hi : f i = r) (hr : r.val = 0) : i.val = 0 := by
  by_contra h
  have hpos : 0 < i.val := Nat.pos_of_ne_zero h
  have h0 : (⟨0, by omega⟩ : Fin L) < i := by
    show (0 : ℕ) < i.val
    exact hpos
  have hlt : (f ⟨0, by omega⟩).val < (f i).val := hf _ _ h0
  rw [hi, hr] at hlt
  omega

end Submission.Obl.boundary_row_zero

theorem Submission.boundary_row_zero : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)) (partition : Finset (Imo2025P6.Matilda n all_black)), Imo2025P6.IsValidConfiguration n all_black partition → ∀ (L : ℕ) (row col : Fin L → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → ∀ (D : ℕ) (row2 col2 : Fin D → Fin n), (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → ∀ (r c : Fin n), (r, c) ∈ all_black → r.val = 0 → ¬((∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → ∃ i : Fin L, row' i = r ∧ col' i = c) ∧ (∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) → (∀ i j : Fin D, i < j → row' i < row' j) → (∀ i j : Fin D, i < j → col' j < col' i) → ∃ i : Fin D, row' i = r ∧ col' i = c)) := by
  intro n _inst hn all_black partition hv L row col hblack hrow hcol hLmax D row2 col2 hblack2 hrow2 hcol2 hDmax r c hrc hr0
  rintro ⟨hI, hD⟩
  have h1n : 1 < n := by omega
  let one : Fin n := ⟨1, h1n⟩
  have hone : one.val = 1 := rfl
  obtain ⟨c1, hc1mem, hc1uniq⟩ := Submission.Lib.BoundaryThin.existsUnique_black_row hv one
  -- `x = (r,c)` lies on the increasing witness `(row, col)` at an index of value `0`
  obtain ⟨i, hi_row, hi_col⟩ := hI row col hblack hrow hcol
  obtain ⟨j, hj_row, hj_col⟩ := hD row2 col2 hblack2 hrow2 hcol2
  have hi0 : i.val = 0 :=
    Submission.Obl.boundary_row_zero.val_eq_zero_of_apply_eq_zero hrow hi_row hr0
  have hj0 : j.val = 0 :=
    Submission.Obl.boundary_row_zero.val_eq_zero_of_apply_eq_zero hrow2 hj_row hr0
  -- the columns of `x` and of `y` differ
  have hc1ne : c1 ≠ c := by
    intro hcc
    have hmem : (one, c) ∈ all_black := by rwa [hcc] at hc1mem
    have hsame : (one, c) = (r, c) := hv.2.2.1 _ hmem _ hrc rfl
    have honeq : one = r := congrArg Prod.fst hsame
    have hvaleq : one.val = r.val := congrArg Fin.val honeq
    omega
  rcases lt_or_gt_of_ne hc1ne with hlt | hgt
  · -- case `c1 < c`: splice `y` into the increasing witness
    let rowI : Fin L → Fin n := fun t => if t = i then one else row t
    let colI : Fin L → Fin n := fun t => if t = i then c1 else col t
    have hrowI_i : rowI i = one := by dsimp only [rowI]; rw [if_pos rfl]
    have hcolI_i : colI i = c1 := by dsimp only [colI]; rw [if_pos rfl]
    have hrowI_ne : ∀ t : Fin L, t ≠ i → rowI t = row t := by
      intro t ht; dsimp only [rowI]; rw [if_neg ht]
    have hcolI_ne : ∀ t : Fin L, t ≠ i → colI t = col t := by
      intro t ht; dsimp only [colI]; rw [if_neg ht]
    have hblackI : ∀ t : Fin L, (rowI t, colI t) ∈ all_black := by
      intro t
      by_cases ht : t = i
      · rw [ht, hrowI_i, hcolI_i]
        exact hc1mem
      · rw [hrowI_ne t ht, hcolI_ne t ht]
        exact hblack t
    have hrowI : ∀ t k : Fin L, t < k → rowI t < rowI k := by
      intro t k htk
      by_cases ht : t = i
      · have hik : i < k := by rw [← ht]; exact htk
        have hk : k ≠ i := ne_of_gt hik
        rw [ht, hrowI_i, hrowI_ne k hk]
        have hrk : 2 ≤ (row k).val := by
          have h1 : 1 ≤ (row k).val := by
            have hlt1 : (row t).val < (row k).val := hrow t k htk
            rw [ht, hi_row, hr0] at hlt1
            omega
          by_contra h2
          have h2' : (row k).val ≤ 1 := by omega
          have h2'' : (row k).val = 1 := by omega
          have hrowone : row k = one := Fin.ext (by rw [h2'', hone])
          have hmem : (one, col k) ∈ all_black := by
            have hb := hblack k
            rwa [hrowone] at hb
          have hcolk : col k = c1 := hc1uniq (col k) hmem
          have hltc : (col t).val < (col k).val := hcol t k htk
          rw [ht, hi_col, hcolk] at hltc
          have hltv : c1.val < c.val := hlt
          omega
        show one.val < (row k).val
        rw [hone]
        omega
      · have hk : k ≠ i := by
          intro hki
          rw [hki] at htk
          have hcontra : t.val < i.val := htk
          rw [hi0] at hcontra
          omega
        rw [hrowI_ne t ht, hrowI_ne k hk]
        exact hrow t k htk
    have hcolI : ∀ t k : Fin L, t < k → colI t < colI k := by
      intro t k htk
      by_cases ht : t = i
      · have hik : i < k := by rw [← ht]; exact htk
        have hk : k ≠ i := ne_of_gt hik
        rw [ht, hcolI_i, hcolI_ne k hk]
        have hltc : (col t).val < (col k).val := hcol t k htk
        rw [ht, hi_col] at hltc
        show c1.val < (col k).val
        have hltv : c1.val < c.val := hlt
        omega
      · have hk : k ≠ i := by
          intro hki
          rw [hki] at htk
          have hcontra : t.val < i.val := htk
          rw [hi0] at hcontra
          omega
        rw [hcolI_ne t ht, hcolI_ne k hk]
        exact hcol t k htk
    obtain ⟨t, ht1, ht2⟩ := hI rowI colI hblackI hrowI hcolI
    by_cases ht : t = i
    · rw [ht, hrowI_i] at ht1
      have hvaleq : one.val = r.val := congrArg Fin.val ht1
      omega
    · have hik : i < t := by
        have htv : t.val ≠ 0 := by
          intro h0
          exact ht (Fin.ext (by rw [h0, hi0]))
        show i.val < t.val
        omega
      rw [hcolI_ne t ht] at ht2
      have hltc : (col i).val < (col t).val := hcol i t hik
      rw [hi_col] at hltc
      rw [ht2] at hltc
      omega
  · -- case `c < c1`: splice `y` into the decreasing witness
    let rowD : Fin D → Fin n := fun t => if t = j then one else row2 t
    let colD : Fin D → Fin n := fun t => if t = j then c1 else col2 t
    have hrowD_j : rowD j = one := by dsimp only [rowD]; rw [if_pos rfl]
    have hcolD_j : colD j = c1 := by dsimp only [colD]; rw [if_pos rfl]
    have hrowD_ne : ∀ t : Fin D, t ≠ j → rowD t = row2 t := by
      intro t ht; dsimp only [rowD]; rw [if_neg ht]
    have hcolD_ne : ∀ t : Fin D, t ≠ j → colD t = col2 t := by
      intro t ht; dsimp only [colD]; rw [if_neg ht]
    have hblackD : ∀ t : Fin D, (rowD t, colD t) ∈ all_black := by
      intro t
      by_cases ht : t = j
      · rw [ht, hrowD_j, hcolD_j]
        exact hc1mem
      · rw [hrowD_ne t ht, hcolD_ne t ht]
        exact hblack2 t
    have hrowD : ∀ t k : Fin D, t < k → rowD t < rowD k := by
      intro t k htk
      by_cases ht : t = j
      · have hjk : j < k := by rw [← ht]; exact htk
        have hk : k ≠ j := ne_of_gt hjk
        rw [ht, hrowD_j, hrowD_ne k hk]
        have hrk : 2 ≤ (row2 k).val := by
          have h1 : 1 ≤ (row2 k).val := by
            have hlt1 : (row2 t).val < (row2 k).val := hrow2 t k htk
            rw [ht, hj_row, hr0] at hlt1
            omega
          by_contra h2
          have h2' : (row2 k).val ≤ 1 := by omega
          have h2'' : (row2 k).val = 1 := by omega
          have hrowone : row2 k = one := Fin.ext (by rw [h2'', hone])
          have hmem : (one, col2 k) ∈ all_black := by
            have hb := hblack2 k
            rwa [hrowone] at hb
          have hcolk : col2 k = c1 := hc1uniq (col2 k) hmem
          have hltc : (col2 k).val < (col2 j).val := hcol2 j k hjk
          rw [hj_col, hcolk] at hltc
          have hgtv : c.val < c1.val := hgt
          omega
        show one.val < (row2 k).val
        rw [hone]
        omega
      · have hk : k ≠ j := by
          intro hkj
          rw [hkj] at htk
          have hcontra : t.val < j.val := htk
          rw [hj0] at hcontra
          omega
        rw [hrowD_ne t ht, hrowD_ne k hk]
        exact hrow2 t k htk
    have hcolD : ∀ t k : Fin D, t < k → colD k < colD t := by
      intro t k htk
      by_cases ht : t = j
      · have hjk : j < k := by rw [← ht]; exact htk
        have hk : k ≠ j := ne_of_gt hjk
        rw [ht, hcolD_j, hcolD_ne k hk]
        have hltc : (col2 k).val < (col2 j).val := hcol2 j k hjk
        rw [hj_col] at hltc
        show (col2 k).val < c1.val
        have hgtv : c.val < c1.val := hgt
        omega
      · have hk : k ≠ j := by
          intro hkj
          rw [hkj] at htk
          have hcontra : t.val < j.val := htk
          rw [hj0] at hcontra
          omega
        rw [hcolD_ne t ht, hcolD_ne k hk]
        exact hcol2 t k htk
    obtain ⟨t, ht1, ht2⟩ := hD rowD colD hblackD hrowD hcolD
    by_cases ht : t = j
    · rw [ht, hrowD_j] at ht1
      have hvaleq : one.val = r.val := congrArg Fin.val ht1
      omega
    · have hjt : j < t := by
        have htv : t.val ≠ 0 := by
          intro h0
          exact ht (Fin.ext (by rw [h0, hj0]))
        show j.val < t.val
        omega
      rw [hcolD_ne t ht] at ht2
      have hltc : (col2 t).val < (col2 j).val := hcol2 j t hjt
      rw [hj_col] at hltc
      rw [ht2] at hltc
      omega
