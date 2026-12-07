import Mathlib
import ChallengeDeps
import Submission.Lib.BoundaryThin
set_option linter.unusedVariables false

/-!
# `Submission.boundary_col_zero`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.boundary_col_zero`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/boundary_col_zero/`
belong to this obligation.
-/


namespace Submission.Obl.boundary_col_zero

open Imo2025P6

variable {n : ℕ}

/-- In a chain with strictly increasing columns, the cell of column `0` can only sit at
index `0`. -/
private lemma inc_index_val_zero {L : ℕ} {col : Fin L → Fin n} {c : Fin n}
    (hcol : ∀ i j : Fin L, i < j → col i < col j) (hc : c.val = 0)
    {i : Fin L} (hi : col i = c) : i.val = 0 := by
  by_contra h
  have hL : 0 < L := by
    have := i.isLt
    omega
  let z : Fin L := ⟨0, hL⟩
  have hzi : z < i := by
    show z.val < i.val
    show 0 < i.val
    omega
  have hlt : col z < col i := hcol z i hzi
  rw [hi] at hlt
  have hval : (col z).val < c.val := hlt
  omega

/-- In a chain with strictly decreasing columns, the cell of column `0` can only sit at
the last index. -/
private lemma dec_index_val_last {D : ℕ} {col2 : Fin D → Fin n} {c : Fin n}
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i) (hc : c.val = 0)
    {i : Fin D} (hi : col2 i = c) : i.val = D - 1 := by
  by_contra h
  have hD : 0 < D := by
    have := i.isLt
    omega
  let last : Fin D := ⟨D - 1, by omega⟩
  have hilt : i < last := by
    show i.val < last.val
    show i.val < D - 1
    have := i.isLt
    omega
  have hlt : col2 last < col2 i := hcol2 i last hilt
  rw [hi] at hlt
  have hval : (col2 last).val < c.val := hlt
  omega

end Submission.Obl.boundary_col_zero

theorem Submission.boundary_col_zero : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)) (partition : Finset (Imo2025P6.Matilda n all_black)), Imo2025P6.IsValidConfiguration n all_black partition → ∀ (L : ℕ) (row col : Fin L → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → ∀ (D : ℕ) (row2 col2 : Fin D → Fin n), (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → ∀ (r c : Fin n), (r, c) ∈ all_black → c.val = 0 → ¬((∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → ∃ i : Fin L, row' i = r ∧ col' i = c) ∧ (∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) → (∀ i j : Fin D, i < j → row' i < row' j) → (∀ i j : Fin D, i < j → col' j < col' i) → ∃ i : Fin D, row' i = r ∧ col' i = c)) := by
  intro n _ hn all_black partition hv L row col hmem hrow hcol hmaxL D row2 col2 hmem2 hrow2 hcol2 hmaxD r c hbc hc0
  rintro ⟨hInc, hDec⟩
  -- the black cell of column 1
  obtain ⟨p1, hp1, -⟩ := Submission.Lib.BoundaryThin.existsUnique_black_col hv (1 : Fin n)
  have h1val : ((1 : Fin n) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  -- the cell (r,c) of column 0 is not the cell of column 1
  have hp1ne : p1 ≠ r := by
    intro h
    have hb : (r, (1 : Fin n)) ∈ all_black := by
      rw [← h]
      exact hp1
    have heq : (r, (1 : Fin n)) = (r, c) := hv.2.1 _ hb _ hbc rfl
    have hcol_eq : (1 : Fin n) = c := congrArg Prod.snd heq
    have : ((1 : Fin n) : ℕ) = c.val := congrArg Fin.val hcol_eq
    omega
  have hp1ne_val : p1.val ≠ r.val := fun h => hp1ne (Fin.ext h)
  -- the increasing witness passes through x at index 0 (column 0 is the least column)
  obtain ⟨i0, hi0r, hi0c⟩ := hInc row col hmem hrow hcol
  have hi0 : i0.val = 0 := Submission.Obl.boundary_col_zero.inc_index_val_zero hcol hc0 hi0c
  -- the decreasing witness passes through x at its last index (column 0 is the least column)
  obtain ⟨j0, hj0r, hj0c⟩ := hDec row2 col2 hmem2 hrow2 hcol2
  have hj0 : j0.val = D - 1 := Submission.Obl.boundary_col_zero.dec_index_val_last hcol2 hc0 hj0c
  -- anything after i0 in the increasing chain is strictly to the right of r
  have hrow_gt : ∀ j : Fin L, i0 < j → r < row j := by
    intro j hj
    have h := hrow i0 j hj
    rwa [hi0r] at h
  have hcol_gt : ∀ j : Fin L, i0 < j → c < col j := by
    intro j hj
    have h := hcol i0 j hj
    rwa [hi0c] at h
  -- anything before j0 in the decreasing chain is strictly above r and strictly right of c
  have hrow2_lt : ∀ i : Fin D, i < j0 → row2 i < r := by
    intro i hi
    have h := hrow2 i j0 hi
    rwa [hj0r] at h
  have hcol2_gt : ∀ i : Fin D, i < j0 → c < col2 i := by
    intro i hi
    have h := hcol2 i j0 hi
    rwa [hj0c] at h
  -- index shifts
  have gt_i0_of_ne : ∀ i : Fin L, i ≠ i0 → i0 < i := by
    intro i hi
    show i0.val < i.val
    have hne : i.val ≠ i0.val := fun h => hi (Fin.ext h)
    omega
  have lt_j0_of_ne : ∀ i : Fin D, i ≠ j0 → i < j0 := by
    intro i hi
    show i.val < j0.val
    have hne : i.val ≠ j0.val := fun h => hi (Fin.ext h)
    have := i.isLt
    omega
  rcases Nat.lt_trichotomy p1.val r.val with hlt | hmid | hgt
  · -- Case A: the cell of column 1 lies above x: splice it at index 0 of the increasing chain
    let row' : Fin L → Fin n := fun i => if i = i0 then p1 else row i
    let col' : Fin L → Fin n := fun i => if i = i0 then (1 : Fin n) else col i
    have hrow'_def : ∀ i : Fin L, row' i = (if i = i0 then p1 else row i) := fun i => rfl
    have hcol'_def : ∀ i : Fin L, col' i = (if i = i0 then (1 : Fin n) else col i) := fun i => rfl
    have hmem' : ∀ i : Fin L, (row' i, col' i) ∈ all_black := by
      intro i
      rw [hrow'_def i, hcol'_def i]
      by_cases hi : i = i0
      · simp only [if_pos hi]
        exact hp1
      · simp only [if_neg hi]
        exact hmem i
    have hrow' : ∀ i j : Fin L, i < j → row' i < row' j := by
      intro i j hij
      rw [hrow'_def i, hrow'_def j]
      by_cases hi : i = i0
      · have hj : j ≠ i0 := by
          intro h
          rw [hi, h] at hij
          exact lt_irrefl i0 hij
        simp only [if_pos hi, if_neg hj]
        have hjr : r < row j := hrow_gt j (by rw [← hi]; exact hij)
        exact lt_trans (by show p1.val < r.val; exact hlt) hjr
      · by_cases hj : j = i0
        · exfalso
          rw [hj] at hij
          have h1 : i.val < i0.val := hij
          omega
        · simp only [if_neg hi, if_neg hj]
          exact hrow i j hij
    have hcol' : ∀ i j : Fin L, i < j → col' i < col' j := by
      intro i j hij
      rw [hcol'_def i, hcol'_def j]
      by_cases hi : i = i0
      · have hj : j ≠ i0 := by
          intro h
          rw [hi, h] at hij
          exact lt_irrefl i0 hij
        simp only [if_pos hi, if_neg hj]
        have hcj : c < col j := hcol_gt j (by rw [← hi]; exact hij)
        have hne : col j ≠ (1 : Fin n) := by
          intro h
          have hb : (row j, (1 : Fin n)) ∈ all_black := by
            rw [← h]
            exact hmem j
          have heq : (row j, (1 : Fin n)) = (p1, (1 : Fin n)) := hv.2.2.1 _ hb _ hp1 rfl
          have hrowj : row j = p1 := congrArg Prod.fst heq
          have hrj : r < row j := hrow_gt j (by rw [← hi]; exact hij)
          rw [hrowj] at hrj
          exact absurd hrj (not_lt.mpr (le_of_lt (by show p1.val < r.val; exact hlt)))
        show ((1 : Fin n) : ℕ) < (col j).val
        have hcv : c.val < (col j).val := hcj
        have hnev : (col j).val ≠ 1 := fun h => hne (Fin.ext (by rw [h, h1val]))
        omega
      · by_cases hj : j = i0
        · exfalso
          rw [hj] at hij
          have h1 : i.val < i0.val := hij
          omega
        · simp only [if_neg hi, if_neg hj]
          exact hcol i j hij
    obtain ⟨i, hir, hic⟩ := hInc row' col' hmem' hrow' hcol'
    by_cases hi : i = i0
    · have hc1 : col' i = (1 : Fin n) := by
        rw [hi, hcol'_def i0]
        simp
      rw [hc1] at hic
      have : ((1 : Fin n) : ℕ) = c.val := congrArg Fin.val hic
      omega
    · have hr : row' i = row i := by
        rw [hrow'_def i, if_neg hi]
      rw [hr] at hir
      have hgt' : i0 < i := gt_i0_of_ne i hi
      have hrgt : r < row i := hrow_gt i hgt'
      rw [hir] at hrgt
      exact absurd hrgt (lt_irrefl r)
  · exact absurd hmid hp1ne_val
  · -- Case B: the cell of column 1 lies below x: splice it at the last index of the decreasing chain
    let row'' : Fin D → Fin n := fun i => if i = j0 then p1 else row2 i
    let col'' : Fin D → Fin n := fun i => if i = j0 then (1 : Fin n) else col2 i
    have hrow''_def : ∀ i : Fin D, row'' i = (if i = j0 then p1 else row2 i) := fun i => rfl
    have hcol''_def : ∀ i : Fin D, col'' i = (if i = j0 then (1 : Fin n) else col2 i) := fun i => rfl
    have hmem'' : ∀ i : Fin D, (row'' i, col'' i) ∈ all_black := by
      intro i
      rw [hrow''_def i, hcol''_def i]
      by_cases hi : i = j0
      · simp only [if_pos hi]
        exact hp1
      · simp only [if_neg hi]
        exact hmem2 i
    have hrow'' : ∀ i j : Fin D, i < j → row'' i < row'' j := by
      intro i j hij
      rw [hrow''_def i, hrow''_def j]
      by_cases hj : j = j0
      · have hi : i ≠ j0 := by
          intro h
          rw [h, hj] at hij
          exact lt_irrefl j0 hij
        simp only [if_neg hi, if_pos hj]
        have hlt2 : row2 i < r := hrow2_lt i (by rw [← hj]; exact hij)
        exact lt_trans hlt2 (by show r.val < p1.val; exact hgt)
      · by_cases hi : i = j0
        · exfalso
          rw [hi] at hij
          have h1 : j0.val < j.val := hij
          have h2 : j.val < D := j.isLt
          omega
        · simp only [if_neg hi, if_neg hj]
          exact hrow2 i j hij
    have hcol'' : ∀ i j : Fin D, i < j → col'' j < col'' i := by
      intro i j hij
      rw [hcol''_def i, hcol''_def j]
      by_cases hj : j = j0
      · have hi : i ≠ j0 := by
          intro h
          rw [h, hj] at hij
          exact lt_irrefl j0 hij
        simp only [if_neg hi, if_pos hj]
        have hci : c < col2 i := hcol2_gt i (by rw [← hj]; exact hij)
        have hne : col2 i ≠ (1 : Fin n) := by
          intro h
          have hb : (row2 i, (1 : Fin n)) ∈ all_black := by
            rw [← h]
            exact hmem2 i
          have heq : (row2 i, (1 : Fin n)) = (p1, (1 : Fin n)) := hv.2.2.1 _ hb _ hp1 rfl
          have hrowi : row2 i = p1 := congrArg Prod.fst heq
          have hri : row2 i < r := hrow2_lt i (by rw [← hj]; exact hij)
          rw [hrowi] at hri
          exact absurd hri (not_lt.mpr (le_of_lt (by show r.val < p1.val; exact hgt)))
        show ((1 : Fin n) : ℕ) < (col2 i).val
        have hcv : c.val < (col2 i).val := hci
        have hnev : (col2 i).val ≠ 1 := fun h => hne (Fin.ext (by rw [h, h1val]))
        omega
      · by_cases hi : i = j0
        · exfalso
          rw [hi] at hij
          have h1 : j0.val < j.val := hij
          have h2 : j.val < D := j.isLt
          omega
        · simp only [if_neg hi, if_neg hj]
          exact hcol2 i j hij
    obtain ⟨i, hir, hic⟩ := hDec row'' col'' hmem'' hrow'' hcol''
    by_cases hi : i = j0
    · have hr1 : row'' i = p1 := by
        rw [hi, hrow''_def j0]
        simp
      rw [hr1] at hir
      exact absurd (congrArg Fin.val hir) (by omega)
    · have hr : row'' i = row2 i := by
        rw [hrow''_def i, if_neg hi]
      rw [hr] at hir
      have hlt2 : row2 i < r := hrow2_lt i (lt_j0_of_ne i hi)
      rw [hir] at hlt2
      exact absurd hlt2 (lt_irrefl r)
