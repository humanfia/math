import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingStructure
import Submission.Lib.TightStructure
import Submission.Obl.ColLt__vert_above
import Submission.Obl.ColLt__vert_below
set_option linter.unusedVariables false

/-!
# `Submission.CrossLoHi.column_left_not_below`

Crossing lemma, crossed-mirror pattern, in a *tight* board (`L + D = n + 1`): the black cell of
the row `z.1` lies strictly left of both columns `z.2`, `z'.2` and the black cell of the row
`z'.1` strictly right of both.  Then the black cell of column `z.2` is not strictly below
`z'.1`: some black cell of column `z.2` has row at most `z'.1`.

The proof uses the sharp form of the tight structure from `Submission.Lib.TightStructure`
(the two maximum chains cover the board and meet in one pivot cell `(r*, c*)`, and `σ` is
monotone along each chain), and the row identification of the degree set above and below the
pivot: for `k < r*` the cell `(k, σ (k+1))` lies in `S` and for `k > r*` the cell
`(k, σ (k-1))` does — the accepted `Submission.ColLt.vert_above` (o097) and
`Submission.ColLt.vert_below` (o098), applied here as `keyA` and `keyB`.  The pair of
`S`-cells `z, z'` generates two cases in which `z` is forced to be the vertical neighbour of a
black cell (giving the witness at once); in the remaining cases `z'` is forced to be the
vertical neighbour of the black cell of row `z'.1 - 1`, and then the black cell of column `z.2`
cannot lie below `z'.1`, since it would be a cell of the increasing chain in decreasing position
with respect to the black cell of row `z'.1`.
-/

namespace Submission.Obl.CrossLoHi__column_left_not_below

open Imo2025P6

end Submission.Obl.CrossLoHi__column_left_not_below

theorem Submission.CrossLoHi.column_left_not_below : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val < z'.1.val → z.2.val ≠ z'.2.val → ∀ brow : Imo2025P6.Point n, brow ∈ all_black → brow.1 = z.1 → ∀ brow2 : Imo2025P6.Point n, brow2 ∈ all_black → brow2.1 = z'.1 → brow.2.val < min z.2.val z'.2.val → max z.2.val z'.2.val < brow2.2.val → ∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z.2 ∧ b.1.val ≤ z'.1.val := by
  intro n inst h2 B hcard hrowB hcolB L D row col row2 col2
    hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD
    S hScard hSB hleft hright habove hbelow
    z hzS z' hz'S hne hrowlt hcolne brow hbrowM hbrowr brow2 hbrow2M hbrow2r hmaxb hminb2
  classical
  -- ## 1. The black cells of the rows: a function `σ` with graph `B`
  have hrowB' : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q :=
    fun p hp q hq h => hrowB p hp q hq (by rw [h])
  have hcolB' : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q :=
    fun p hp q hq h => hcolB p hp q hq (by rw [h])
  have hrow_ex : ∀ r : Fin n, ∃ c : Fin n, (r, c) ∈ B :=
    fun r => Submission.Lib.FoolingStructure.exists_black_row hcard hrowB' r
  choose σ hσ using hrow_ex
  have hσgraph : ∀ r c, (r, c) ∈ B → c = σ r := by
    intro r c hrc
    exact congrArg Prod.snd (hrowB' (r, c) hrc (r, σ r) (hσ r) rfl)
  have hσinj : Function.Injective σ := by
    intro r r' h
    have he : (r, σ r) = (r', σ r') :=
      hcolB' (r, σ r) (hσ r) (r', σ r') (hσ r') (by rw [h])
    exact congrArg Prod.fst he
  -- `brow` and `brow2` are the row blacks of `z.1` and `z'.1`
  have hbrow_eq : brow = (z.1, σ z.1) :=
    Submission.Lib.FoolingStructure.eq_of_mem_row (hσ z.1) hrowB' hbrowM hbrowr
  have hbrow2_eq : brow2 = (z'.1, σ z'.1) :=
    Submission.Lib.FoolingStructure.eq_of_mem_row (hσ z'.1) hrowB' hbrow2M hbrow2r
  have ha_lt_min : (σ z.1).val < min z.2.val z'.2.val := by
    rw [hbrow_eq] at hmaxb; exact hmaxb
  have hmax_lt_b : max z.2.val z'.2.val < (σ z'.1).val := by
    rw [hbrow2_eq] at hminb2; exact hminb2
  have ha_lt_c : (σ z.1).val < z.2.val := lt_of_lt_of_le ha_lt_min (min_le_left _ _)
  have ha_lt_c' : (σ z.1).val < z'.2.val := lt_of_lt_of_le ha_lt_min (min_le_right _ _)
  have hc_lt_b : z.2.val < (σ z'.1).val := lt_of_le_of_lt (le_max_left _ _) hmax_lt_b
  have hc'_lt_b : z'.2.val < (σ z'.1).val := lt_of_le_of_lt (le_max_right _ _) hmax_lt_b
  have hab : (σ z.1).val < (σ z'.1).val := lt_trans ha_lt_c hc_lt_b
  -- the Fin-level row order
  have hzrow : z.1 < z'.1 := Fin.lt_def.mpr hrowlt
  -- ## 3. The pivot `(r*, c*)`: the shared cell of the two chains
  obtain ⟨x, hxmem, hxuniq⟩ := Submission.Lib.TightStructure.exists_shared_cell
    (B := B) hcard hrowI hcolI hmem hrow2 hcol2 hmem2 hLD
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hxmem
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp hx1
  obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.mp hx2
  set rstar : Fin n := x.1 with hrstar
  set cstar : Fin n := x.2 with hcstar
  have hrow_i : row i₀ = rstar := by
    rw [hrstar]; exact (congrArg Prod.fst hi₀.symm).symm
  have hcol_i : col i₀ = cstar := by
    rw [hcstar]; exact (congrArg Prod.snd hi₀.symm).symm
  have hrow_j : row2 j₀ = rstar := by
    rw [hrstar]; exact (congrArg Prod.fst hj₀.symm).symm
  have hcol_j : col2 j₀ = cstar := by
    rw [hcstar]; exact (congrArg Prod.snd hj₀.symm).symm
  have hrstar_I : rstar ∈ Submission.Lib.TightStructure.chainRows row :=
    Submission.Lib.TightStructure.mem_chainRows.mpr ⟨i₀, hrow_i⟩
  have hrstar_J : rstar ∈ Submission.Lib.TightStructure.chainRows row2 :=
    Submission.Lib.TightStructure.mem_chainRows.mpr ⟨j₀, hrow_j⟩
  have hσrstar : σ rstar = cstar := by
    have h := Submission.Lib.TightStructure.col_eq_sigma (B := B) hσgraph hmem i₀
    rw [hcol_i, hrow_i] at h
    exact h.symm
  have hcover : ∀ r : Fin n,
      r ∈ Submission.Lib.TightStructure.chainRows row ∨
        r ∈ Submission.Lib.TightStructure.chainRows row2 :=
    fun r => Submission.Lib.TightStructure.tight_row_cover (B := B) hcard hrowB hrowI hcolI
      hmem hrow2 hcol2 hmem2 hLD r
  obtain ⟨hside1, hside2, hside3, hside4⟩ :=
    Submission.Lib.TightStructure.sigma_side (B := B) (σ := σ) hσgraph hmem hrowI hcolI
      hmem2 hrow2 hcol2 hrstar_I hrstar_J hσrstar
  -- ## 4. `σ` monotonicity relative to the pivot (strict forms)
  -- ## 5. The pivot cell is black
  have hxB : (rstar, cstar) ∈ B := by
    have hsub : x ∈ B :=
      Submission.Lib.FoolingStructure.chainSet_union_subset (B := B) hmem hmem2
        (Finset.mem_union.mpr (Or.inl hx1))
    rwa [show x = (rstar, cstar) from Prod.ext hrstar.symm hcstar.symm] at hsub
  -- ## 6. Row identification of the degree set, above the pivot:
  --     for `k < rstar` the cell `(k, σ (k+1))` is in `S`
  --     (the accepted `Submission.ColLt.vert_above` of o097).
  have keyA : ∀ (k : ℕ) (hkn : k < n) (hk : k < rstar.val),
      ((⟨k, hkn⟩ : Fin n), σ ⟨k + 1, by omega⟩) ∈ S := by
    intro k hkn hk
    have hk1n : k + 1 < n := by omega
    have hs1 : 1 ≤ (⟨k + 1, hk1n⟩ : Fin n).val := by
      simp only [Fin.val_mk]; omega
    have hsr : (⟨k + 1, hk1n⟩ : Fin n).val ≤ rstar.val := by
      simp only [Fin.val_mk]; omega
    obtain ⟨rr, hrrval, hrrS⟩ :=
      Submission.ColLt.vert_above n h2 B hcard hrowB hcolB L D row col row2 col2
        hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD S hScard hSB
        hleft hright habove hbelow rstar cstar hxB ⟨i₀, hrow_i, hcol_i⟩
        ⟨j₀, hrow_j, hcol_j⟩ ⟨k + 1, hk1n⟩ hs1 hsr (σ ⟨k + 1, hk1n⟩) (hσ _)
    have hkk : rr = ⟨k, hkn⟩ := by
      apply Fin.ext
      simp only [Fin.val_mk]
      have hr := hrrval
      simp only [Fin.val_mk] at hr
      omega
    rwa [hkk] at hrrS
  -- ## 7. Row identification of the degree set, below the pivot:
  --     for `rstar < k` the cell `(k, σ (k-1))` is in `S`
  --     (the accepted `Submission.ColLt.vert_below` of o098).
  have keyB : ∀ (k : Fin n), rstar < k → (k, σ ⟨k.val - 1, by omega⟩) ∈ S := by
    intro k hk
    have hkn : k.val - 1 < n := by omega
    have hkval : rstar.val < k.val := Fin.lt_def.mp hk
    have hge : rstar.val ≤ (⟨k.val - 1, hkn⟩ : Fin n).val := by
      simp only [Fin.val_mk]; omega
    have hle : (⟨k.val - 1, hkn⟩ : Fin n).val ≤ n - 2 := by
      simp only [Fin.val_mk]; have := k.isLt; omega
    obtain ⟨rr, hrrval, hrrS⟩ :=
      Submission.ColLt.vert_below n h2 B hcard hrowB hcolB L D row col row2 col2
        hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD S hScard hSB
        hleft hright habove hbelow rstar cstar hxB ⟨i₀, hrow_i, hcol_i⟩
        ⟨j₀, hrow_j, hcol_j⟩ ⟨k.val - 1, hkn⟩ hge hle (σ ⟨k.val - 1, hkn⟩) (hσ _)
    have hkk : rr = k := by
      apply Fin.ext
      rw [hrrval]
      simp only [Fin.val_mk]
      omega
    rwa [hkk] at hrrS
  -- ## 8. The black cell of the column of `z`
  obtain ⟨srow, hsrow⟩ : ∃ s : Fin n, (s, z.2) ∈ B :=
    Submission.Lib.FoolingStructure.exists_black_col hcard hcolB' z.2
  suffices hs_le : srow.val ≤ z'.1.val from ⟨(srow, z.2), hsrow, rfl, hs_le⟩
  -- ## 9. Case analysis
  -- First the two cases in which `z` is itself the vertical neighbour of a black cell.
  by_cases hcase1 : z.1 ∈ Submission.Lib.TightStructure.chainRows row ∧ z.1 < rstar
  · -- ### `z.1` is an `I`-row above the pivot: `z` is the cell below the black cell of row `z.1+1`
    obtain ⟨hzI, hzlt⟩ := hcase1
    have hk1n : z.1.val + 1 < n := by
      have h1 := rstar.isLt
      have h2 := Fin.lt_def.mp hzlt
      omega
    have hcellS : ((⟨z.1.val, z.1.isLt⟩ : Fin n), σ ⟨z.1.val + 1, hk1n⟩) ∈ S :=
      keyA z.1.val z.1.isLt (Fin.lt_def.mp hzlt)
    have hsucc_gt : (σ z.1).val < (σ ⟨z.1.val + 1, hk1n⟩).val :=
      (Submission.Lib.TightStructure.sigma_succ_side (B := B) (σ := σ) hcard hrowB hσgraph
        hmem hrowI hcolI hmem2 hrow2 hcol2 hLD hrstar_I hrstar_J hσrstar hk1n hzlt).1 hzI
    -- `z` is the unique right cell of row `z.1`, and so is that cell
    have hzP : z ∈ S ∧ z.1 = (⟨z.1.val, z.1.isLt⟩ : Fin n) ∧ (σ z.1).val < z.2.val :=
      ⟨hzS, Fin.ext rfl, ha_lt_c⟩
    obtain ⟨w, ⟨-, hw1, hw2⟩, hwu⟩ := hright z.1 (σ z.1) (hσ z.1) (by omega)
    have hzeq : z = w := hwu z hzP
    have hcelleq : ((⟨z.1.val, z.1.isLt⟩ : Fin n), σ ⟨z.1.val + 1, hk1n⟩) = w :=
      hwu _ ⟨hcellS, Fin.ext rfl, hsucc_gt⟩
    have hcol : z.2 = σ ⟨z.1.val + 1, hk1n⟩ :=
      congrArg Prod.snd (hzeq.trans hcelleq.symm)
    -- the black cell of row `z.1 + 1` is the column black of `z.2`
    have hblack : ((⟨z.1.val + 1, hk1n⟩ : Fin n), z.2) ∈ B := by
      rw [hcol]; exact hσ _
    have hsrow_eq : srow = ⟨z.1.val + 1, hk1n⟩ :=
      congrArg Prod.fst
        (hcolB' (srow, z.2) hsrow ((⟨z.1.val + 1, hk1n⟩ : Fin n), z.2) hblack rfl)
    rw [hsrow_eq]
    simp only [Fin.val_mk]
    omega
  · by_cases hcase2 : z.1 ∈ Submission.Lib.TightStructure.chainRows row2 ∧ rstar < z.1
    · -- ### `z.1` is a `J`-row below the pivot: `z` is the cell above the black cell of
      --     row `z.1 - 1`
      obtain ⟨hzJ, hzgt⟩ := hcase2
      have hkm : z.1.val - 1 < n := by omega
      have hcellS : (z.1, σ ⟨z.1.val - 1, hkm⟩) ∈ S := keyB z.1 hzgt
      have hprev_gt : (σ z.1).val < (σ ⟨z.1.val - 1, hkm⟩).val :=
        (Submission.Lib.TightStructure.sigma_pred_side (B := B) (σ := σ) hcard hrowB hσgraph
          hmem hrowI hcolI hmem2 hrow2 hcol2 hLD hrstar_I hrstar_J hσrstar
          (by omega) hzgt).2 hzJ
      have hzP : z ∈ S ∧ z.1 = (⟨z.1.val, z.1.isLt⟩ : Fin n) ∧ (σ z.1).val < z.2.val :=
        ⟨hzS, Fin.ext rfl, ha_lt_c⟩
      obtain ⟨w, ⟨-, hw1, hw2⟩, hwu⟩ := hright z.1 (σ z.1) (hσ z.1) (by omega)
      have hzeq : z = w := hwu z hzP
      have hcelleq : (z.1, σ ⟨z.1.val - 1, hkm⟩) = w :=
        hwu _ ⟨hcellS, Fin.ext rfl, hprev_gt⟩
      have hcol : z.2 = σ ⟨z.1.val - 1, hkm⟩ :=
        congrArg Prod.snd (hzeq.trans hcelleq.symm)
      have hblack : ((⟨z.1.val - 1, hkm⟩ : Fin n), z.2) ∈ B := by
        rw [hcol]; exact hσ _
      have hsrow_eq : srow = ⟨z.1.val - 1, hkm⟩ :=
        congrArg Prod.fst
          (hcolB' (srow, z.2) hsrow ((⟨z.1.val - 1, hkm⟩ : Fin n), z.2) hblack rfl)
      rw [hsrow_eq]
      simp only [Fin.val_mk]
      omega
    · -- ### the remaining cases: `z.1` is a `J`-row above the pivot, an `I`-row below it, or
      --     the pivot row.  Then `z'.1` is an `I`-row below the pivot.
      have hA_le : z.1 ∈ Submission.Lib.TightStructure.chainRows row → rstar ≤ z.1 :=
        fun h => not_lt.mp (fun hlt => hcase1 ⟨h, hlt⟩)
      have hB_le : z.1 ∈ Submission.Lib.TightStructure.chainRows row2 → z.1 ≤ rstar :=
        fun h => not_lt.mp (fun hlt => hcase2 ⟨h, hlt⟩)
      -- the black column of the pivot row is at most the black column of row `z.1`
      have ha_ge : cstar.val ≤ (σ z.1).val := by
        rcases hcover z.1 with h | h
        · rcases lt_or_eq_of_le (hA_le h) with hlt | heq
          · exact (hside3 z.1 h hlt).le
          · rw [← heq, hσrstar]
        · rcases lt_or_eq_of_le (hB_le h) with hlt | heq
          · exact (hside2 z.1 h hlt).le
          · rw [heq, hσrstar]
      have hb_gt_cstar : cstar.val < (σ z'.1).val := lt_of_le_of_lt ha_ge hab
      have hc_gt_cstar : cstar.val < z.2.val := lt_of_le_of_lt ha_ge ha_lt_c
      have hr'facts : z'.1 ∈ Submission.Lib.TightStructure.chainRows row ∧ rstar < z'.1 := by
        rcases hcover z.1 with hzA | hzB
        · have hlt' : rstar < z'.1 := lt_of_le_of_lt (hA_le hzA) hzrow
          refine ⟨?_, hlt'⟩
          rcases hcover z'.1 with h' | h'
          · exact h'
          · exact absurd (hside4 z'.1 h' hlt') (not_lt.mpr hb_gt_cstar.le)
        · have hlt' : rstar < z'.1 := by
            rcases le_or_gt z'.1 rstar with hle' | hgt'
            · rcases lt_or_eq_of_le hle' with hlt'' | heq'
              · rcases hcover z'.1 with h' | h'
                · exact absurd (hside1 z'.1 h' hlt'') (not_lt.mpr hb_gt_cstar.le)
                · have hdec := Submission.Lib.TightStructure.sigma_lt_of_J_rows hσgraph hmem2
                    hrow2 hcol2 hzB h' hzrow
                  omega
              · rw [heq', hσrstar] at hb_gt_cstar
                exact absurd hb_gt_cstar (lt_irrefl _)
            · exact hgt'
          refine ⟨?_, hlt'⟩
          rcases hcover z'.1 with h' | h'
          · exact h'
          · exact absurd (hside4 z'.1 h' hlt') (not_lt.mpr hb_gt_cstar.le)
      obtain ⟨hr'I, hr'gt⟩ := hr'facts
      -- `z'` is the cell above the black cell of row `z'.1 - 1`
      have hkm : z'.1.val - 1 < n := by omega
      have hc'_eq : z'.2 = σ ⟨z'.1.val - 1, hkm⟩ := by
        have hcellS : (z'.1, σ ⟨z'.1.val - 1, hkm⟩) ∈ S := keyB z'.1 hr'gt
        have hprev_lt : (σ ⟨z'.1.val - 1, hkm⟩).val < (σ z'.1).val :=
          (Submission.Lib.TightStructure.sigma_pred_side (B := B) (σ := σ) hcard hrowB hσgraph
            hmem hrowI hcolI hmem2 hrow2 hcol2 hLD hrstar_I hrstar_J hσrstar
            (by omega) hr'gt).1 hr'I
        have hz'P : z' ∈ S ∧ z'.1 = (⟨z'.1.val, z'.1.isLt⟩ : Fin n) ∧
            z'.2.val < (σ z'.1).val := ⟨hz'S, Fin.ext rfl, hc'_lt_b⟩
        obtain ⟨w, ⟨-, hw1, hw2⟩, hwu⟩ := hleft z'.1 (σ z'.1) (hσ z'.1) (by omega)
        have hz'eq : z' = w := hwu z' hz'P
        have hcelleq : ((⟨z'.1.val, z'.1.isLt⟩ : Fin n), σ ⟨z'.1.val - 1, hkm⟩) = w :=
          hwu _ ⟨hcellS, Fin.ext rfl, hprev_lt⟩
        exact congrArg Prod.snd (hz'eq.trans hcelleq.symm)
      -- the column black of `z.2` cannot lie below `z'.1`
      by_contra hcon
      have hs_gt : z'.1.val < srow.val := not_le.mp hcon
      have hs_gt' : z'.1 < srow := Fin.lt_def.mpr hs_gt
      have hrs_gt : rstar < srow := lt_trans hr'gt hs_gt'
      have hsA : srow ∈ Submission.Lib.TightStructure.chainRows row := by
        rcases hcover srow with h' | h'
        · exact h'
        · exfalso
          have hσs : σ srow = z.2 := (hσgraph srow z.2 hsrow).symm
          have h4 := hside4 srow h' hrs_gt
          rw [hσs] at h4
          omega
      obtain ⟨i, hi⟩ := Submission.Lib.TightStructure.mem_chainRows.mp hsA
      obtain ⟨i', hi'⟩ := Submission.Lib.TightStructure.mem_chainRows.mp hr'I
      have hrow_lt : row i' < row i := by
        rw [hi', hi]
        exact hs_gt'
      have hii' : i' < i := Submission.Lib.FoolingStructure.lt_of_lt_of_monotone hrowI hrow_lt
      have hcol_lt : col i' < col i := hcolI i' i hii'
      have hci' : col i' = σ z'.1 := by
        have h := Submission.Lib.TightStructure.col_eq_sigma (B := B) hσgraph hmem i'
        rw [hi'] at h
        exact h
      have hci : col i = z.2 := by
        have h := Submission.Lib.TightStructure.col_eq_sigma (B := B) hσgraph hmem i
        rw [hi] at h
        exact h.trans (hσgraph srow z.2 hsrow).symm
      rw [hci', hci] at hcol_lt
      have hcl : (σ z'.1).val < z.2.val := hcol_lt
      exact absurd hcl (not_lt.mpr hc_lt_b.le)
