import Mathlib
import ChallengeDeps
import Submission.Lib.TightStructure
import Submission.Lib.FoolingStructure
import Submission.Obl.ColLt__vert_above
import Submission.Obl.ColLt__vert_below
import Submission.Obl.ColLt__horiz
import Submission.Obl.ColLt__assemble
set_option linter.unusedVariables false

/-!
# `Submission.CrossLoHi.column_right_not_above`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.CrossLoHi__column_right_not_above`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/CrossLoHi__column_right_not_above/`
belong to this obligation.
-/

namespace Submission.Obl.CrossLoHi__column_right_not_above

open Imo2025P6

/-- Auxiliary contradiction for `Submission.CrossLoHi.column_right_not_above`.

In the crossed configuration `σ r < c < c' < σ r'`, suppose that `z' = (r', c')` is the left
cell of its row and sits horizontally adjacent to the row black (`c' + 1 = σ r'`), in one of
the three positions that the row classification allows (`r' < r*` on the increasing chain,
`r' = r*`, or `r* < r'` on the decreasing chain).  Then the black cell `(rb, c')` of column
`c'` cannot have its row strictly above `r`.

Indeed, `σ rb = c'`; if `rb < r < r*` then the monotonicity of `σ` along the two chains puts
`c'` on both sides of `c*`: a row above the cut has `σ < c*` on `I` and `σ > c*` on `J`, and
the horizontal position of `z'` gives `σ r' = c' + 1 ≤ c*`. -/
theorem not_above_aux {n : ℕ} [NeZero n] {B : Finset (Imo2025P6.Point n)}
    {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    {σ : Fin n → Fin n} {rstar cstar : Fin n}
    (hσgraph : ∀ r c : Fin n, (r, c) ∈ B → c = σ r)
    (hσrst : σ rstar = cstar)
    (hcard : B.card = n)
    (hrowB : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrowI : ∀ i j : Fin L, i < j → row i < row j)
    (hcolI : ∀ i j : Fin L, i < j → col i < col j)
    (hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hLD : L + D = n + 1)
    (hIA : rstar ∈ Submission.Lib.TightStructure.chainRows row)
    (hJB : rstar ∈ Submission.Lib.TightStructure.chainRows row2)
    {r r' rb : Fin n} (hrr' : r.val < r'.val) (hrbr : rb.val < r.val)
    {c' : Fin n} (hσrb : c' = σ rb) (hlt : (σ r).val < c'.val)
    (hsucc : c'.val + 1 = (σ r').val)
    (hcase : (r' < rstar ∧ r' ∈ Submission.Lib.TightStructure.chainRows row) ∨
      r' = rstar ∨
      (rstar < r' ∧ r' ∈ Submission.Lib.TightStructure.chainRows row2)) :
    False := by
  classical
  obtain ⟨hs1, hs2, hs3, hs4⟩ :=
    Submission.Lib.TightStructure.sigma_side hσgraph hmem hrowI hcolI hmem2 hrow2 hcol2
      hIA hJB hσrst
  -- `σ r' ≤ c*`
  have hE : (σ r').val ≤ cstar.val := by
    rcases hcase with ⟨h1, h2⟩ | h1 | ⟨h1, h2⟩
    · exact le_of_lt (hs1 r' h2 h1)
    · rw [h1, hσrst]
    · exact le_of_lt (hs4 r' h2 h1)
  have hc'cst : c'.val < cstar.val := by omega
  have hcover : ∀ x : Fin n, x ∈ Submission.Lib.TightStructure.chainRows row ∨
      x ∈ Submission.Lib.TightStructure.chainRows row2 := fun x =>
    Submission.Lib.TightStructure.tight_row_cover hcard hrowB hrowI hcolI hmem hrow2 hcol2
      hmem2 hLD x
  rcases lt_trichotomy r rstar with hr_lt | hr_eq | hr_gt
  · -- `r < r*`
    rcases hcover r with hrI | hrJ
    · -- `r` on the increasing chain
      rcases hcover rb with hrbI | hrbJ
      · -- `rb` on the increasing chain: `σ` is increasing between them
        rcases lt_trichotomy rb r with h | h | h
        · have h1 : (σ rb).val < (σ r).val :=
            Submission.Lib.TightStructure.sigma_lt_of_I_rows hσgraph hmem hrowI hcolI hrbI hrI h
          rw [hσrb] at hlt
          omega
        · subst h
          rw [hσrb] at hlt
          omega
        · omega
      · -- `rb` on the decreasing chain, above the cut: `c* < σ rb`
        have hrb_rst : rb < rstar := by
          rw [Fin.lt_def]
          rw [Fin.lt_def] at hr_lt
          omega
        have h1 : cstar.val < (σ rb).val := hs2 rb hrbJ hrb_rst
        rw [hσrb] at hlt
        omega
    · -- `r` on the decreasing chain, above the cut: `c* < σ r`
      have h1 : cstar.val < (σ r).val := hs2 r hrJ hr_lt
      omega
  · -- `r = r*`
    subst hr_eq
    rw [hσrst] at hlt
    omega
  · -- `r* < r`
    rcases hcover r with hrI | hrJ
    · have h1 : cstar.val < (σ r).val := hs3 r hrI hr_gt
      omega
    · -- `r` on the decreasing chain below the cut; then so is `r'`
      have hr'J : r' ∈ Submission.Lib.TightStructure.chainRows row2 := by
        rcases hcase with ⟨h1, -⟩ | h1 | ⟨-, h2⟩
        · rw [Fin.lt_def] at h1 hr_gt
          exfalso
          omega
        · rw [h1] at hrr'
          rw [Fin.lt_def] at hr_gt
          omega
        · exact h2
      have h1 : (σ r').val < (σ r).val :=
        Submission.Lib.TightStructure.sigma_lt_of_J_rows hσgraph hmem2 hrow2 hcol2 hrJ hr'J
          (by rw [Fin.lt_def]; exact hrr')
      omega

end Submission.Obl.CrossLoHi__column_right_not_above

theorem Submission.CrossLoHi.column_right_not_above : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val < z'.1.val → z.2.val ≠ z'.2.val → ∀ brow : Imo2025P6.Point n, brow ∈ all_black → brow.1 = z.1 → ∀ brow2 : Imo2025P6.Point n, brow2 ∈ all_black → brow2.1 = z'.1 → brow.2.val < min z.2.val z'.2.val → max z.2.val z'.2.val < brow2.2.val → ∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z'.2 ∧ z.1.val ≤ b.1.val := by
  intro n inst h2 B hcard hrowB hcolB L D row col row2 col2
    hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD
    S hScard hSB hleft hright habove hbelow
    z hzS z' hz'S hzne hzlt hzcne brow hbrowM hbrow1 brow2 hbrow2M hbrow21 hmaxb hminb2
  classical
  -- ## The black column `σ` of a row
  let σ : Fin n → Fin n := Submission.Obl.ColLt__assemble.sigmaOf hcard hrowB
  have hσeq : ∀ r c : Fin n, (r, c) ∈ B → c = σ r :=
    fun r c h => Submission.Obl.ColLt__assemble.eq_sigmaOf hcard hrowB h
  -- ## `brow` and `brow2` are the row black cells of `z.1` and `z'.1`
  have hbrowz : brow.2 = σ z.1 := by
    have h := hσeq brow.1 brow.2 hbrowM
    rw [hbrow1] at h
    exact h
  have hbrowz' : brow2.2 = σ z'.1 := by
    have h := hσeq brow2.1 brow2.2 hbrow2M
    rw [hbrow21] at h
    exact h
  have hmaxb' : (σ z.1).val < min z.2.val z'.2.val := by
    rw [← hbrowz]; exact hmaxb
  have hminb2' : max z.2.val z'.2.val < (σ z'.1).val := by
    rw [← hbrowz']; exact hminb2
  have hsz : (σ z.1).val < z.2.val := lt_of_lt_of_le hmaxb' (min_le_left _ _)
  have hsz' : (σ z.1).val < z'.2.val := lt_of_lt_of_le hmaxb' (min_le_right _ _)
  have hz'lt : z'.2.val < (σ z'.1).val := lt_of_le_of_lt (le_max_right _ _) hminb2'
  -- ## The shared cell `(rstar, cstar)` of the two chains
  obtain ⟨x, hxmem, hxuniq⟩ := Submission.Lib.TightStructure.exists_shared_cell
    (B := B) hcard hrowI hcolI hmem hrow2 hcol2 hmem2 hLD
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hxmem
  obtain ⟨i0, -, hi0⟩ := Finset.mem_image.mp hx1
  obtain ⟨j0, -, hj0⟩ := Finset.mem_image.mp hx2
  set rstar : Fin n := x.1 with hrstar
  set cstar : Fin n := x.2 with hcstar
  have hxI : ∃ i : Fin L, row i = rstar ∧ col i = cstar := by
    refine ⟨i0, ?_, ?_⟩
    · rw [hrstar]; exact congrArg Prod.fst hi0
    · rw [hcstar]; exact congrArg Prod.snd hi0
  have hxJ : ∃ j : Fin D, row2 j = rstar ∧ col2 j = cstar := by
    refine ⟨j0, ?_, ?_⟩
    · rw [hrstar]; exact congrArg Prod.fst hj0
    · rw [hcstar]; exact congrArg Prod.snd hj0
  have hxB : x ∈ B := by rw [← hi0]; exact hmem i0
  have hxmemB : (rstar, cstar) ∈ B := by
    have hxeq : (rstar, cstar) = x := Prod.ext hrstar hcstar
    rw [hxeq]; exact hxB
  have hσrst : σ rstar = cstar := (hσeq rstar cstar hxmemB).symm
  have hIA : rstar ∈ Submission.Lib.TightStructure.chainRows row := by
    obtain ⟨i, hi, -⟩ := hxI
    exact Submission.Lib.TightStructure.mem_chainRows.mpr ⟨i, hi⟩
  have hJB : rstar ∈ Submission.Lib.TightStructure.chainRows row2 := by
    obtain ⟨j, hj, -⟩ := hxJ
    exact Submission.Lib.TightStructure.mem_chainRows.mpr ⟨j, hj⟩
  -- ## The four V-set identification claims at the shared cell
  have hcA := @Submission.ColLt.vert_above n inst h2 B hcard hrowB hcolB L D row col row2
    col2 hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD S hScard hSB hleft hright
    habove hbelow
  have hcB := @Submission.ColLt.vert_below n inst h2 B hcard hrowB hcolB L D row col row2
    col2 hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD S hScard hSB hleft hright
    habove hbelow
  have hcC := @Submission.ColLt.horiz n inst h2 B hcard hrowB hcolB L D row col row2 col2
    hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD S hScard hSB hleft hright habove
    hbelow
  -- ## The classification of the left `S`-cell `z'` of its row
  have hclass := Submission.Obl.ColLt__assemble.left_cell_form
    (B := B) (L := L) (D := D) (row := row) (col := col) (row2 := row2) (col2 := col2)
    hcard hrowB hmem hrowI hcolI hmem2 hrow2 hcol2 hLD hleft
    (rst := rstar) (cst := cstar) hxmemB hxI hxJ hcA hcB hcC
    (a := z'.1) (w := z') hz'S rfl hz'lt
  -- ## The black cell of column `z'.2`
  have hcolBfin : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q :=
    fun p hp q hq h => hcolB p hp q hq (by rw [h])
  obtain ⟨rb, hrbB⟩ := Submission.Lib.FoolingStructure.exists_black_col hcard hcolBfin z'.2
  have hσrb : z'.2 = σ rb := hσeq rb z'.2 hrbB
  rcases hclass with ⟨hlt, hI', hone⟩ | ⟨hlt, hJ', r1, hr1v, hr1B⟩ | ⟨heq, hone⟩ |
    ⟨hgt, hI', r0, hr0v, hr0B⟩ | ⟨hgt, hJ', hone⟩
  · -- `r' < r*` on the increasing chain: `z'` is horizontally adjacent
    refine ⟨(rb, z'.2), hrbB, rfl, ?_⟩
    show z.1.val ≤ rb.val
    by_contra hcon
    have hrbr : rb.val < z.1.val := by omega
    exact Submission.Obl.CrossLoHi__column_right_not_above.not_above_aux hσeq hσrst hcard
      hrowB hmem hrowI hcolI hmem2 hrow2 hcol2 hLD hIA hJB hzlt hrbr hσrb hsz' hone
      (Or.inl ⟨hlt, hI'⟩)
  · -- `r' < r*` on the decreasing chain: `z'` is the cell above the black of row `r'+1`
    refine ⟨(r1, z'.2), hr1B, rfl, ?_⟩
    show z.1.val ≤ r1.val
    omega
  · -- `r' = r*`: `z'` is horizontally adjacent
    refine ⟨(rb, z'.2), hrbB, rfl, ?_⟩
    show z.1.val ≤ rb.val
    by_contra hcon
    have hrbr : rb.val < z.1.val := by omega
    exact Submission.Obl.CrossLoHi__column_right_not_above.not_above_aux hσeq hσrst hcard
      hrowB hmem hrowI hcolI hmem2 hrow2 hcol2 hLD hIA hJB hzlt hrbr hσrb hsz' hone
      (Or.inr (Or.inl heq))
  · -- `r* < r'` on the increasing chain: `z'` is the cell below the black of row `r'-1`
    refine ⟨(r0, z'.2), hr0B, rfl, ?_⟩
    show z.1.val ≤ r0.val
    omega
  · -- `r* < r'` on the decreasing chain: `z'` is horizontally adjacent
    refine ⟨(rb, z'.2), hrbB, rfl, ?_⟩
    show z.1.val ≤ rb.val
    by_contra hcon
    have hrbr : rb.val < z.1.val := by omega
    exact Submission.Obl.CrossLoHi__column_right_not_above.not_above_aux hσeq hσrst hcard
      hrowB hmem hrowI hcolI hmem2 hrow2 hcol2 hLD hIA hJB hzlt hrbr hσrb hsz' hone
      (Or.inr (Or.inr ⟨hgt, hJ'⟩))
