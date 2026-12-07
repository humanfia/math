import Mathlib
import ChallengeDeps
import Submission.Lib.Fooling
set_option linter.unusedVariables false

/-!
# Structural lemmas for `Submission.fooling_cells` (o058)

Verified facts about separated sets of white cells on a permutation board.  The frozen
statement of o058 asks for a separated set of `n - 1 + L + D - 2` white cells, where
`L` and `D` are the lengths of a maximum increasing and a maximum decreasing chain.

* `lis_add_lds_le`: `L + D ≤ n + 1`.  A decreasing chain shares at most one cell with a
  maximum increasing chain (two cells of an increasing chain are increasing in both
  coordinates), so `D - 1 ≤ n - L`.  Hence the target is `≤ 2 n - 2`.
* `same_row_witness`: two cells of one row are separated only by a black cell of that
  same row, whose column then lies between them.  So a separated set has at most two
  cells in a row, one on each side of that row's black cell.
-/

namespace Submission.Obl.fooling_cells

open Imo2025P6

variable {n : ℕ}

/-- **`L + D ≤ n + 1`** for a maximum increasing chain of length `L` and a maximum
decreasing chain of length `D` of a board with `n` black cells. -/
theorem lis_add_lds_le [NeZero n] {B : Finset (Imo2025P6.Point n)} (hcard : B.card = n)
    {L : ℕ} (row col : Fin L → Fin n)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    {D : ℕ} (row2 col2 : Fin D → Fin n)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B) :
    L + D ≤ n + 1 := by
  classical
  -- the increasing chain, as a finset of cells of `B`
  set I : Finset (Imo2025P6.Point n) :=
    Finset.univ.image (fun i : Fin L => (row i, col i)) with hI
  have hinj : Function.Injective (fun i : Fin L => (row i, col i)) := by
    intro i j h
    by_contra hne
    rw [Prod.mk.injEq] at h
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hrow i j hlt; omega
    · have := hrow j i hlt; omega
  have hIcard : I.card = L := by rw [hI, Finset.card_image_of_injective _ hinj]; simp
  have hIsub : I ⊆ B := by
    intro x hx
    rw [hI, Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact hmem i
  -- the decreasing chain, as a finset of cells of `B`
  set J : Finset (Imo2025P6.Point n) :=
    Finset.univ.image (fun i : Fin D => (row2 i, col2 i)) with hJ
  have hinj2 : Function.Injective (fun i : Fin D => (row2 i, col2 i)) := by
    intro i j h
    by_contra hne
    rw [Prod.mk.injEq] at h
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hrow2 i j hlt; omega
    · have := hrow2 j i hlt; omega
  have hJcard : J.card = D := by rw [hJ, Finset.card_image_of_injective _ hinj2]; simp
  have hJsub : J ⊆ B := by
    intro x hx
    rw [hJ, Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact hmem2 i
  -- the two chains share at most one cell
  have hInter : (I ∩ J).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    obtain ⟨hxI, hxJ⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyI, hyJ⟩ := Finset.mem_inter.mp hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxI
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hyI
    obtain ⟨i2, -, hi2⟩ := Finset.mem_image.mp hxJ
    obtain ⟨j2, -, hj2⟩ := Finset.mem_image.mp hyJ
    rw [Prod.mk.injEq] at hi2 hj2
    obtain ⟨hri, hci⟩ := hi2
    obtain ⟨hrj, hcj⟩ := hj2
    have hciv : (col i).val = (col2 i2).val := by rw [hci]
    have hcjv : (col j).val = (col2 j2).val := by rw [hcj]
    have hriv : (row i).val = (row2 i2).val := by rw [hri]
    have hrjv : (row j).val = (row2 j2).val := by rw [hrj]
    rcases lt_trichotomy i j with hij | heq | hji
    · have hr : (row i).val < (row j).val := hrow i j hij
      have hc : (col i).val < (col j).val := hcol i j hij
      rcases lt_trichotomy i2 j2 with h2 | h2 | h2
      · have hlt : (col2 j2).val < (col2 i2).val := hcol2 i2 j2 h2
        omega
      · have e : (row2 i2).val = (row2 j2).val := by rw [h2]
        omega
      · have hlt : (row2 j2).val < (row2 i2).val := hrow2 j2 i2 h2
        omega
    · exact hne (by rw [heq])
    · have hr : (row j).val < (row i).val := hrow j i hji
      have hc : (col j).val < (col i).val := hcol j i hji
      rcases lt_trichotomy i2 j2 with h2 | h2 | h2
      · have hlt : (row2 i2).val < (row2 j2).val := hrow2 i2 j2 h2
        omega
      · have e : (row2 i2).val = (row2 j2).val := by rw [h2]
        omega
      · have hlt : (col2 i2).val < (col2 j2).val := hcol2 j2 i2 h2
        omega
  -- `J \ I` has `D - card (I ∩ J)` cells, all of them in `B \ I`, which has `n - L`
  have hLn : L ≤ n := by
    rw [← hcard, ← hIcard]
    exact Finset.card_le_card hIsub
  have hBI : (B \ I).card = n - L := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIsub, hcard, hIcard]
  have hJI : J \ I ⊆ B \ I := by
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨hJsub hx.1, hx.2⟩
  have h1 : (J \ I).card ≤ n - L := by
    rw [← hBI]; exact Finset.card_le_card hJI
  have h2 : (J \ I).card = D - (I ∩ J).card := by
    rw [Finset.card_sdiff, hJcard]
  rw [h2] at h1
  omega

/-- **Preimage witness.**  If a black cell `b` sits in the column of the cell `z` and its
row lies between the rows of `z` and `z'` (with `z` above `z'`), then `b` lies in the
bounding box of `z` and `z'`.  This is the "automatic" separation used by every
construction of a separated set: a white cell whose column's black cell lies below it is
separated from every cell below that black cell. -/
theorem betweenBox_of_black_intermediate {z z' b : Imo2025P6.Point n}
    (hrow1 : z.1.val < b.1.val) (hrow2 : b.1.val ≤ z'.1.val)
    (hcol : b.2 = z.2) : Submission.Lib.Fooling.BetweenBox z z' b := by
  simp only [Submission.Lib.Fooling.BetweenBox]
  rw [hcol]
  omega

/-- In a single row, a black cell witnessing separation of two cells of that row lies in
that row and its column is between theirs. -/
theorem same_row_witness [NeZero n] {B : Finset (Imo2025P6.Point n)} {r : Fin n}
    {c c' : Fin n} {b : Imo2025P6.Point n} (hb : b ∈ B)
    (h : Submission.Lib.Fooling.BetweenBox (r, c) (r, c') b) :
    b.1 = r ∧ min c.val c'.val ≤ b.2.val ∧ b.2.val ≤ max c.val c'.val := by
  simp only [Submission.Lib.Fooling.BetweenBox] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hr1 : b.1.val = r.val := by omega
  have hb1 : b.1 = r := Fin.ext hr1
  exact ⟨hb1, h3, h4⟩

end Submission.Obl.fooling_cells
