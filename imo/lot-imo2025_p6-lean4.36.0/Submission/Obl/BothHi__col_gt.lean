import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingStructure
import Submission.Lib.TightStructure
import Submission.Obl.ColLt__vert_above
import Submission.Obl.ColLt__vert_below
import Submission.Obl.ColLt__horiz
import Submission.Obl.ColGt__large_col_low_I
set_option linter.unusedVariables false

/-!
# `Submission.BothHi.col_gt`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.BothHi__col_gt`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/BothHi__col_gt/`
belong to this obligation.
-/

theorem Submission.BothHi.col_gt : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val < z'.1.val → z.2.val ≠ z'.2.val → ∀ brow : Imo2025P6.Point n, brow ∈ all_black → brow.1 = z.1 → ∀ brow2 : Imo2025P6.Point n, brow2 ∈ all_black → brow2.1 = z'.1 → max z.2.val z'.2.val < brow.2.val → max z.2.val z'.2.val < brow2.2.val → z'.2.val < z.2.val → (∃ r1 : Fin n, (r1, z'.2) ∈ all_black ∧ r1.val + 1 = z'.1.val) := by
  intro n inst hn all_black hcard hrowinj hcolinj L D row col row2 col2
    hmem hrowmono hcolmono hmem2 hrow2mono hcol2mono hLmax hDmax hLD
    S hScard hSwhite deg1 deg2 deg3 deg4
    z hzS z' hz'S hne hlt hc brow hbrow hbrow1 brow2 hbrow2 hbrow2_1 hmax1 hmax2 hcgt
  -- injectivity of the row and the column of a black cell, in the lib's form
  have hrowB' : ∀ p ∈ all_black, ∀ q ∈ all_black, p.1 = q.1 → p = q := by
    intro p hp q hq hpq
    exact hrowinj p hp q hq (by rw [hpq])
  -- the black column sigma of each row
  let σ : Fin n → Fin n := fun r =>
    Classical.choose (Submission.Lib.FoolingStructure.exists_black_row hcard hrowB' r)
  have hσ : ∀ r, (r, σ r) ∈ all_black := fun r =>
    Classical.choose_spec (Submission.Lib.FoolingStructure.exists_black_row hcard hrowB' r)
  have hσgraph : ∀ r c, (r, c) ∈ all_black → c = σ r := by
    intro r c hc
    exact congrArg Prod.snd
      (Submission.Lib.FoolingStructure.eq_of_mem_row (hσ r) hrowB' hc rfl)
  -- the shared cell of the two chains
  obtain ⟨x, hxmem, _hxuniq⟩ :=
    Submission.Lib.TightStructure.exists_shared_cell hcard hrowmono hcolmono hmem
      hrow2mono hcol2mono hmem2 hLD
  have hxI : x ∈ Finset.univ.image (fun i : Fin L => (row i, col i)) :=
    (Finset.mem_inter.mp hxmem).1
  have hxJ : x ∈ Finset.univ.image (fun i : Fin D => (row2 i, col2 i)) :=
    (Finset.mem_inter.mp hxmem).2
  obtain ⟨i0, -, hi0⟩ := Finset.mem_image.mp hxI
  obtain ⟨j0, -, hj0⟩ := Finset.mem_image.mp hxJ
  have hchainI : ∃ i : Fin L, row i = x.1 ∧ col i = x.2 :=
    ⟨i0, congrArg Prod.fst hi0, congrArg Prod.snd hi0⟩
  have hchainJ : ∃ j : Fin D, row2 j = x.1 ∧ col2 j = x.2 :=
    ⟨j0, congrArg Prod.fst hj0, congrArg Prod.snd hj0⟩
  have hrstI : ∃ i : Fin L, row i = x.1 := ⟨i0, congrArg Prod.fst hi0⟩
  have hxB : (x.1, x.2) ∈ all_black := by
    rw [← hi0]
    exact hmem i0
  have hσrst : σ x.1 = x.2 := (hσgraph x.1 x.2 hxB).symm
  -- the three reused neighbour claims, at the shared cell
  have hA := Submission.ColLt.vert_above n hn all_black hcard hrowinj hcolinj
    L D row col row2 col2 hmem hrowmono hcolmono hmem2 hrow2mono hcol2mono
    hLmax hDmax hLD S hScard hSwhite deg1 deg2 deg3 deg4
    x.1 x.2 hxB hchainI hchainJ
  have hB := Submission.ColLt.vert_below n hn all_black hcard hrowinj hcolinj
    L D row col row2 col2 hmem hrowmono hcolmono hmem2 hrow2mono hcol2mono
    hLmax hDmax hLD S hScard hSwhite deg1 deg2 deg3 deg4
    x.1 x.2 hxB hchainI hchainJ
  have hH := Submission.ColLt.horiz n hn all_black hcard hrowinj hcolinj
    L D row col row2 col2 hmem hrowmono hcolmono hmem2 hrow2mono hcol2mono
    hLmax hDmax hLD S hScard hSwhite deg1 deg2 deg3 deg4
    x.1 x.2 hxB hchainI hchainJ
  -- Claim E: z' lies strictly below the shared row and on the increasing chain
  have hE := Submission.ColGt.large_col_low_I n hn all_black hcard hrowinj hcolinj
    L D row col row2 col2 hmem hrowmono hcolmono hmem2 hrow2mono hcol2mono
    hLmax hDmax hLD S hScard hSwhite deg1 deg2 deg3 deg4
    x.1 x.2 hxB hchainI hchainJ hA hH
    z hzS z' hz'S hne hlt hc brow hbrow hbrow1 brow2 hbrow2
    hbrow2_1 hmax1 hmax2 hcgt
  obtain ⟨hrstlt, hrI⟩ := hE
  have hbpos : 0 < z'.1.val := by
    have h1 := hrstlt
    omega
  -- the row above z'.1
  let b' : Fin n := ⟨z'.1.val - 1, by have h2 := z'.1.isLt; omega⟩
  have hb'val : b'.val + 1 = z'.1.val := by
    simp only [b']
    omega
  have hb'ge : x.1.val ≤ b'.val := by
    have h1 := hrstlt
    have h2 : b'.val = z'.1.val - 1 := rfl
    omega
  have hb'le : b'.val ≤ n - 2 := by
    have h1 := z'.1.isLt
    have h2 : b'.val = z'.1.val - 1 := rfl
    omega
  -- sigma is monotone at the step b' < z'.1
  have hIA : x.1 ∈ Submission.Lib.TightStructure.chainRows row :=
    Submission.Lib.TightStructure.mem_chainRows.mpr hrstI
  have hJB : x.1 ∈ Submission.Lib.TightStructure.chainRows row2 :=
    Submission.Lib.TightStructure.mem_chainRows.mpr ⟨j0, congrArg Prod.fst hj0⟩
  have hpred := Submission.Lib.TightStructure.sigma_pred_side
    (B := all_black) (σ := σ) (row := row) (col := col) (row2 := row2) (col2 := col2)
    hcard hrowinj hσgraph hmem hrowmono hcolmono hmem2 hrow2mono hcol2mono hLD
    (rst := x.1) (cst := x.2) hIA hJB hσrst (r := z'.1) hbpos hrstlt
  have hIrow : z'.1 ∈ Submission.Lib.TightStructure.chainRows row :=
    Submission.Lib.TightStructure.mem_chainRows.mpr hrI
  have hsigpred : σ b' < σ z'.1 := hpred.1 hIrow
  -- brow2 is the black cell of row z'.1
  have hbrow2eq : brow2 = (z'.1, σ z'.1) :=
    Submission.Lib.FoolingStructure.eq_of_mem_row (hσ z'.1) hrowB' hbrow2 hbrow2_1
  have hσb : σ z'.1 = brow2.2 := (congrArg Prod.snd hbrow2eq).symm
  have hsiglt : σ b' < brow2.2 := by rw [← hσb]; exact hsigpred
  -- Claim B puts the cell below the black of row b' in S
  obtain ⟨r1, hr1val, hr1mem⟩ := hB b' hb'ge hb'le (σ b') (hσ b')
  have hr1eq : r1 = z'.1 := by
    apply Fin.ext
    rw [hr1val, hb'val]
  have hcell : (z'.1, σ b') ∈ S := by
    rw [← hr1eq]
    exact hr1mem
  -- the left cell of row z'.1 is unique
  have hbrow2B : (z'.1, brow2.2) ∈ all_black := by
    rw [← hbrow2_1]
    exact hbrow2
  have hpos2 : 0 < brow2.2.val := by omega
  obtain ⟨w, ⟨hwS, hwr, hwc⟩, hwuniq⟩ := deg1 z'.1 brow2.2 hbrow2B hpos2
  have hz'lt : z'.2.val < brow2.2.val := by omega
  have h1 : z' = w := hwuniq z' ⟨hz'S, rfl, hz'lt⟩
  have h2 : (z'.1, σ b') = w := hwuniq (z'.1, σ b') ⟨hcell, rfl, hsiglt⟩
  have hz'eq : z' = (z'.1, σ b') := h1.trans h2.symm
  have hc' : z'.2 = σ b' := congrArg Prod.snd hz'eq
  exact ⟨b', by rw [hc']; exact hσ b', hb'val⟩
