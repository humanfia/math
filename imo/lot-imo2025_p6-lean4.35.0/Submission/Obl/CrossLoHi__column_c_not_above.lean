import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingStructure
import Submission.Lib.TightStructure
import Submission.Obl.ColLt__vert_above_I
import Submission.Obl.ColLt__vert_above_J
import Submission.Obl.ColLt__vert_below
import Submission.Obl.ColLt__horiz
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `Submission.CrossLoHi.column_c_not_above`

In the tight case (`L + D = n + 1`) of a permutation matrix `B = all_black` covered by a
maximum increasing chain `I` and a maximum decreasing chain `J` sharing `(r*, c*)`, with the
degree set `S` (one `S`-cell on each side of every black cell), take two `S`-cells
`z = (r, c)`, `z' = (r', c')` with `r < r'`, `c' < c` and the crossed-mirror sign pattern

> `σ r < c'` and `c < σ r'`

(where `σ r` is the black column of row `r`).  The theorem says that the black cell of the
column `c = z.2` is not strictly above `z`: its row `τ c` satisfies `r ≤ τ c`.

Proof outline.

* The identification claims of the V-set (proved in the accepted obligations `o098`, `o111`,
  `o112`, `o099`, and used here through their statements) say: for a row `s` at or above the
  cut, the cell above the black cell of row `s` is in `S` (`s ≥ 1`), for `s` at or below the
  cut the cell below is in `S` (`s ≤ n - 2`), and the cell left of the black cell of a column
  `t ≤ c*` (resp. right, for `t ≥ c*`) is in `S`.
* First, `σ r < c*`: if `σ r ≥ c*` the right neighbour of the black cell of column `σ r`
  would be an `S`-cell of row `r` on the right of the black cell, and `z` is the unique such
  cell, forcing `c = σ r + 1`, against `c ≥ c' + 1 ≥ σ r + 2`.  Dually `c* < σ r'`.
* Second, `r < r*`.  Suppose `r* < r`.  Then `r` is a `J`-row and `r'` an `I`-row (both
  below the cut).  The cell below the black cell of row `r' - 1` is `(r', σ (r'-1)) ∈ S` and
  lies left of the black cell of row `r'`, so it is `z'`; thus `c' = σ (r'-1)`.  If
  `r' - 1 ∈ J`, monotonicity of `J` against `r ∈ J` gives `c' = σ (r'-1) < σ r`, against
  `σ r < c'`; hence `r' - 1 ∈ I`.  Likewise `(r, σ (r-1)) ∈ S`.  If `σ (r-1) < σ r` then the
  left cell of row `r` would be both `(r, σ (r-1))` and `(r, σ r - 1)` (the left neighbour of
  the black cell of column `σ r`), impossible; so `σ (r-1) > σ r` and `(r, σ (r-1))` is the
  right cell of row `r`, i.e. `c = σ (r-1)`.  Now `r - 1 < r' - 1`, and `r' - 1 ∈ I`:
  if `r - 1 ∈ I` then monotonicity of `I` gives `c < c'`; if `r - 1 = r*` then
  `c = c* < c'`; if `r - 1 ∈ J` then `c < c* < c'`.  Each contradicts `c' < c`.
* Hence `r < r*`, and `r` cannot be a `J`-row (those above the cut have `σ > c*`), so
  `r ∈ I`.  Then the predecessor of the black cell of row `r + 1` is in `S`, namely
  `(r, σ (r+1))`, and `σ r < σ (r+1)` because `r ∈ I` is above the cut.  As `z` is the
  unique `S`-cell of row `r` right of `σ r`, we get `c = σ (r+1)`, and the black cell of row
  `r + 1` is a witness: it lies in column `c` and its row is `r + 1 ≥ r`.

Only this file and `Submission/Obl/CrossLoHi__column_c_not_above/` belong to this obligation.
-/

namespace Submission.Obl.CrossLoHi__column_c_not_above

open Imo2025P6

end Submission.Obl.CrossLoHi__column_c_not_above

set_option maxHeartbeats 2000000 in
theorem Submission.CrossLoHi.column_c_not_above : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val < z'.1.val → z.2.val ≠ z'.2.val → ∀ brow : Imo2025P6.Point n, brow ∈ all_black → brow.1 = z.1 → ∀ brow2 : Imo2025P6.Point n, brow2 ∈ all_black → brow2.1 = z'.1 → brow.2.val < min z.2.val z'.2.val → max z.2.val z'.2.val < brow2.2.val → z'.2.val < z.2.val → ∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z.2 ∧ z.1.val ≤ b.1.val := by
  intro n inst h2 B hcard hrowB hcolB L D row col row2 col2
    hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD
    S hScard hSB hleft hright habove hbelow
    z hzS z' hz'S hzz' hz1lt hz2ne brow hbrowB hbrow1 brow2 hbrow2B hbrow21
    hmax1 hmax2 hc'lt
  classical
  -- ## The black-column map `σ`, with graph `B`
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
  -- ## The pivot `(r*, c*)`, the shared cell of the two chains
  obtain ⟨x, hxmem, hxuniq⟩ := Submission.Lib.TightStructure.exists_shared_cell
    (B := B) hcard hrowI hcolI hmem hrow2 hcol2 hmem2 hLD
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hxmem
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp hx1
  obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.mp hx2
  set rstar : Fin n := x.1 with hrstar
  set cstar : Fin n := x.2 with hcstar
  have hrow_i : row i₀ = rstar := by rw [hrstar]; exact congrArg Prod.fst hi₀
  have hcol_i : col i₀ = cstar := by rw [hcstar]; exact congrArg Prod.snd hi₀
  have hrow_j : row2 j₀ = rstar := by rw [hrstar]; exact congrArg Prod.fst hj₀
  have hcol_j : col2 j₀ = cstar := by rw [hcstar]; exact congrArg Prod.snd hj₀
  have hrstar_I : rstar ∈ Submission.Lib.TightStructure.chainRows row :=
    Submission.Lib.TightStructure.mem_chainRows.mpr ⟨i₀, hrow_i⟩
  have hrstar_J : rstar ∈ Submission.Lib.TightStructure.chainRows row2 :=
    Submission.Lib.TightStructure.mem_chainRows.mpr ⟨j₀, hrow_j⟩
  have hσrstar : σ rstar = cstar := by
    have h := Submission.Lib.TightStructure.col_eq_sigma (B := B) hσgraph hmem i₀
    rw [hcol_i, hrow_i] at h
    exact h.symm
  have hrcM : (rstar, cstar) ∈ B := by
    rw [← hrow_i, ← hcol_i]
    exact hmem i₀
  have hiI : ∃ i : Fin L, row i = rstar ∧ col i = cstar := ⟨i₀, hrow_i, hcol_i⟩
  have hjJ : ∃ j : Fin D, row2 j = rstar ∧ col2 j = cstar := ⟨j₀, hrow_j, hcol_j⟩
  have hcover : ∀ r : Fin n, r ∈ Submission.Lib.TightStructure.chainRows row ∨
      r ∈ Submission.Lib.TightStructure.chainRows row2 :=
    fun r => Submission.Lib.TightStructure.tight_row_cover (B := B) hcard hrowB hrowI hcolI
      hmem hrow2 hcol2 hmem2 hLD r
  obtain ⟨hside1, hside2, hside3, hside4⟩ :=
    Submission.Lib.TightStructure.sigma_side (B := B) (σ := σ) hσgraph hmem hrowI hcolI
      hmem2 hrow2 hcol2 hrstar_I hrstar_J hσrstar
  -- ## Uniqueness of the `S`-cell of a row on one side of its black cell
  have left_unique : ∀ (r : Fin n) (u v : Imo2025P6.Point n), u ∈ S → v ∈ S → u.1 = r →
      v.1 = r → u.2.val < (σ r).val → v.2.val < (σ r).val → u = v := by
    intro r u v hu hv hu1 hv1 hu2 hv2
    have hpos : 0 < (σ r).val := by omega
    obtain ⟨w, ⟨-, hw1, hw2⟩, hwu⟩ := hleft r (σ r) (hσ r) hpos
    rw [hwu u ⟨hu, hu1, hu2⟩, hwu v ⟨hv, hv1, hv2⟩]
  have right_unique : ∀ (r : Fin n) (u v : Imo2025P6.Point n), u ∈ S → v ∈ S → u.1 = r →
      v.1 = r → (σ r).val < u.2.val → (σ r).val < v.2.val → u = v := by
    intro r u v hu hv hu1 hv1 hu2 hv2
    have hlt : (σ r).val < n - 1 := by have := u.2.isLt; omega
    obtain ⟨w, ⟨-, hw1, hw2⟩, hwu⟩ := hright r (σ r) (hσ r) hlt
    rw [hwu u ⟨hu, hu1, hu2⟩, hwu v ⟨hv, hv1, hv2⟩]
  -- ## The identification claims of the V-set (from the accepted obligations)
  have ClaimA : ∀ (s : Fin n), 1 ≤ s.val → s.val ≤ rstar.val → ∀ (c : Fin n),
      (s, c) ∈ B → ∃ (r : Fin n), r.val + 1 = s.val ∧ (r, c) ∈ S := by
    intro s hs1 hs2 c hsc
    rcases hcover s with hsI | hsJ
    · exact Submission.ColLt.vert_above_I n h2 B hcard hrowB hcolB L D row col row2 col2
        hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD S hScard hSB hleft hright habove
        hbelow rstar cstar hrcM hiI hjJ s hs1 hs2
        (Submission.Lib.TightStructure.mem_chainRows.mp hsI) c hsc
    · exact Submission.ColLt.vert_above_J n h2 B hcard hrowB hcolB L D row col row2 col2
        hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD S hScard hSB hleft hright habove
        hbelow rstar cstar hrcM hiI hjJ s hs1 hs2
        (Submission.Lib.TightStructure.mem_chainRows.mp hsJ) c hsc
  have ClaimB : ∀ (s : Fin n), rstar.val ≤ s.val → s.val ≤ n - 2 → ∀ (c : Fin n),
      (s, c) ∈ B → ∃ (r : Fin n), r.val = s.val + 1 ∧ (r, c) ∈ S := by
    intro s hs1 hs2 c hsc
    exact Submission.ColLt.vert_below n h2 B hcard hrowB hcolB L D row col row2 col2
      hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD S hScard hSB hleft hright habove
      hbelow rstar cstar hrcM hiI hjJ s hs1 hs2 c hsc
  have ClaimCD := Submission.ColLt.horiz n h2 B hcard hrowB hcolB L D row col row2 col2
    hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD S hScard hSB hleft hright habove
    hbelow rstar cstar hrcM hiI hjJ
  -- ## The black cells of the rows of `z` and `z'`
  have hbrow_eq : brow = (z.1, σ z.1) :=
    Submission.Lib.FoolingStructure.eq_of_mem_row (hσ z.1) hrowB' hbrowB hbrow1
  have hbrow2_eq : brow2 = (z'.1, σ z'.1) :=
    Submission.Lib.FoolingStructure.eq_of_mem_row (hσ z'.1) hrowB' hbrow2B hbrow21
  have hs_lt_c : (σ z.1).val < z.2.val := by
    have h : (σ z.1).val < min z.2.val z'.2.val := by simpa [hbrow_eq] using hmax1
    exact lt_of_lt_of_le h (min_le_left _ _)
  have hs_lt_cp : (σ z.1).val < z'.2.val := by
    have h : (σ z.1).val < min z.2.val z'.2.val := by simpa [hbrow_eq] using hmax1
    exact lt_of_lt_of_le h (min_le_right _ _)
  have hc_lt_sp : z.2.val < (σ z'.1).val := by
    have h : max z.2.val z'.2.val < (σ z'.1).val := by simpa [hbrow2_eq] using hmax2
    exact lt_of_le_of_lt (le_max_left _ _) h
  have hcp_lt_sp : z'.2.val < (σ z'.1).val := by
    have h : max z.2.val z'.2.val < (σ z'.1).val := by simpa [hbrow2_eq] using hmax2
    exact lt_of_le_of_lt (le_max_right _ _) h
  -- ## `σ z.1 < c*`
  have hs_lt_cstar : (σ z.1).val < cstar.val := by
    by_contra hcon
    push_neg at hcon
    have hs_le : (σ z.1).val ≤ n - 2 := by have := z.2.isLt; omega
    obtain ⟨c₀, hc₀val, hc₀S⟩ := ClaimCD.2 (σ z.1) hcon hs_le z.1 (hσ z.1)
    have hc₀_gt : (σ z.1).val < c₀.val := by omega
    have heq : z = (z.1, c₀) :=
      right_unique z.1 z (z.1, c₀) hzS hc₀S rfl rfl hs_lt_c hc₀_gt
    have hz2 : z.2.val = c₀.val := congrArg (fun p => p.2.val) heq
    omega
  -- ## `c* < σ z'.1`
  have hcstar_lt_sp : cstar.val < (σ z'.1).val := by
    by_contra hcon
    push_neg at hcon
    have hsp_ge : 1 ≤ (σ z'.1).val := by omega
    obtain ⟨c₀, hc₀val, hc₀S⟩ := ClaimCD.1 (σ z'.1) hsp_ge hcon z'.1 (hσ z'.1)
    have hc₀_lt : c₀.val < (σ z'.1).val := by omega
    have heq : z' = (z'.1, c₀) :=
      left_unique z'.1 z' (z'.1, c₀) hz'S hc₀S rfl rfl hcp_lt_sp hc₀_lt
    have hz'2 : z'.2.val = c₀.val := congrArg (fun p => p.2.val) heq
    omega
  -- ## `z.1 ≠ r*`
  have hz1_ne_rstar : z.1 ≠ rstar := by
    intro h
    have h1 : σ z.1 = cstar := by rw [h, hσrstar]
    have h2 := congrArg Fin.val h1
    omega
  -- ## `z.1 < r*`
  have hr_lt_rstar : z.1 < rstar := by
    rcases lt_or_gt_of_ne hz1_ne_rstar with h | hgt
    · exact h
    · exfalso
      -- assume `r* < z.1`
      have hz1J : z.1 ∈ Submission.Lib.TightStructure.chainRows row2 := by
        rcases hcover z.1 with hI | hJ
        · have h1 := hside3 z.1 hI hgt
          omega
        · exact hJ
      have hrp_gt : rstar < z'.1 := lt_trans hgt hz1lt
      have hz'1I : z'.1 ∈ Submission.Lib.TightStructure.chainRows row := by
        rcases hcover z'.1 with hI | hJ
        · exact hI
        · have h1 := hside4 z'.1 hJ hrp_gt
          omega
      -- ### the cell below the black cell of row `z'.1 - 1` is `z'`
      have hnp1 : z'.1.val - 1 < n := by have := z'.1.isLt; omega
      set m : Fin n := ⟨z'.1.val - 1, hnp1⟩ with hm
      have hm_val : m.val = z'.1.val - 1 := by simp [hm]
      have hz'1pos : 1 ≤ z'.1.val := by have := hrp_gt; omega
      have hm_lo : rstar.val ≤ m.val := by omega
      have hm_hi : m.val ≤ n - 2 := by have := z'.1.isLt; omega
      obtain ⟨r₀, hr₀val, hr₀S⟩ := ClaimB m hm_lo hm_hi (σ m) (hσ m)
      have hr₀_eq : r₀ = z'.1 := by
        apply Fin.ext
        show r₀.val = z'.1.val
        omega
      rw [hr₀_eq] at hr₀S
      have hm_lt_rp : m < z'.1 := by
        apply Fin.lt_def.mpr
        show m.val < z'.1.val
        omega
      have hσm_lt : (σ m).val < (σ z'.1).val := by
        rcases hcover m with hmI | hmJ
        · have h := Submission.Lib.TightStructure.sigma_lt_of_I_rows hσgraph hmem hrowI hcolI
            hmI hz'1I hm_lt_rp
          exact h
        · have h1 := hside4 m hmJ (by
            apply Fin.lt_def.mpr
            show rstar.val < m.val
            omega)
          have h2 := hside3 z'.1 hz'1I hrp_gt
          omega
      have hzp_eq : z' = (z'.1, σ m) :=
        left_unique z'.1 z' (z'.1, σ m) hz'S hr₀S rfl rfl hcp_lt_sp hσm_lt
      have hcp_eq : z'.2 = σ m := congrArg Prod.snd hzp_eq
      -- ### `z'.1 - 1` is not a `J`-row
      have hm_notJ : m ∉ Submission.Lib.TightStructure.chainRows row2 := by
        intro hmJ
        have hle : z.1.val ≤ m.val := by omega
        rcases lt_or_eq_of_le hle with hlt | heq
        · have h1 := Submission.Lib.TightStructure.sigma_lt_of_J_rows hσgraph hmem2 hrow2
            hcol2 hz1J hmJ (by apply Fin.lt_def.mpr; exact hlt)
          have h1v : (σ m).val < (σ z.1).val := h1
          have h2 : (σ m).val = z'.2.val := by rw [← hcp_eq]
          omega
        · have hzeq : z.1 = m := Fin.ext heq
          rw [← hzeq] at hcp_eq
          have h2 : z'.2.val = (σ z.1).val := congrArg Fin.val hcp_eq
          omega
      have hmI : m ∈ Submission.Lib.TightStructure.chainRows row :=
        (hcover m).resolve_right hm_notJ
      -- ### the cell below the black cell of row `z.1 - 1`
      have hn1 : z.1.val - 1 < n := by have := z.1.isLt; omega
      set m2 : Fin n := ⟨z.1.val - 1, hn1⟩ with hm2
      have hm2_val : m2.val = z.1.val - 1 := by simp [hm2]
      have hz1pos : 1 ≤ z.1.val := by have := hgt; omega
      have hm2_lo : rstar.val ≤ m2.val := by omega
      have hm2_hi : m2.val ≤ n - 2 := by have := z.1.isLt; omega
      obtain ⟨r₁, hr₁val, hr₁S⟩ := ClaimB m2 hm2_lo hm2_hi (σ m2) (hσ m2)
      have hr₁_eq : r₁ = z.1 := by
        apply Fin.ext
        show r₁.val = z.1.val
        omega
      rw [hr₁_eq] at hr₁S
      -- ### `σ (z.1 - 1) > σ z.1`, and `z` is that cell
      have hσm2_ne : σ m2 ≠ σ z.1 := by
        intro hEq
        have h := hσinj hEq
        have hv : m2.val = z.1.val := congrArg Fin.val h
        omega
      have hσm2_gt : (σ z.1).val < (σ m2).val := by
        rcases lt_trichotomy (σ m2).val (σ z.1).val with hlt | heq | hgtv
        · exfalso
          have hge1 : 1 ≤ (σ z.1).val := by omega
          obtain ⟨c₀, hc₀val, hc₀S⟩ := ClaimCD.1 (σ z.1) hge1 (le_of_lt hs_lt_cstar)
            z.1 (hσ z.1)
          have hc₀_lt : c₀.val < (σ z.1).val := by omega
          have hv_eq : (z.1, σ m2) = (z.1, c₀) :=
            left_unique z.1 (z.1, σ m2) (z.1, c₀) hr₁S hc₀S rfl rfl hlt hc₀_lt
          have hσm2_eq : (σ m2).val = c₀.val := congrArg (fun p => p.2.val) hv_eq
          rcases hcover m2 with hm2I | hm2J
          · rcases eq_or_lt_of_le (show rstar.val ≤ m2.val from hm2_lo) with heqr | hltr
            · have hm2_eq : m2 = rstar := Fin.ext heqr.symm
              rw [hm2_eq, hσrstar] at hσm2_eq
              omega
            · have h1 := hside3 m2 hm2I (by apply Fin.lt_def.mpr; exact hltr)
              omega
          · have h1 := Submission.Lib.TightStructure.sigma_lt_of_J_rows hσgraph hmem2 hrow2
              hcol2 hm2J hz1J (by apply Fin.lt_def.mpr; show m2.val < z.1.val; omega)
            have h1v : (σ z.1).val < (σ m2).val := h1
            omega
        · exact absurd (Fin.ext heq) hσm2_ne
        · exact hgtv
      have hvz : z = (z.1, σ m2) :=
        right_unique z.1 z (z.1, σ m2) hzS hr₁S rfl rfl hs_lt_c hσm2_gt
      have hc_eq : z.2 = σ m2 := congrArg Prod.snd hvz
      -- ### the final contradiction: `m2 < m`, both below the cut
      have hm2_lt_m : m2 < m := by
        apply Fin.lt_def.mpr
        show m2.val < m.val
        omega
      rcases eq_or_lt_of_le (show rstar.val ≤ m2.val from hm2_lo) with heqr | hltr
      · -- `m2 = r*`: `z.2 = c*` but `z'.2 = σ m > c*`
        have hm2_eq : m2 = rstar := Fin.ext heqr.symm
        have hrstar_lt_m : rstar < m := by rw [← hm2_eq]; exact hm2_lt_m
        have h1 : cstar.val < (σ m).val := hside3 m hmI hrstar_lt_m
        have h2 : z.2.val = cstar.val := by rw [hc_eq, hm2_eq, hσrstar]
        have h3 : z'.2.val = (σ m).val := by rw [hcp_eq]
        omega
      · have hrstar_lt_m2 : rstar < m2 := Fin.lt_def.mpr hltr
        rcases hcover m2 with hm2I | hm2J
        · -- `m2 ∈ I`: monotonicity of `I` on `m2 < m`
          have h1 := Submission.Lib.TightStructure.sigma_lt_of_I_rows hσgraph hmem hrowI hcolI
            hm2I hmI hm2_lt_m
          have h1v : (σ m2).val < (σ m).val := h1
          have h2 : z.2.val = (σ m2).val := by rw [hc_eq]
          have h3 : z'.2.val = (σ m).val := by rw [hcp_eq]
          omega
        · -- `m2 ∈ J`: `z.2 < c* < z'.2`
          have h1 : (σ m2).val < cstar.val := hside4 m2 hm2J hrstar_lt_m2
          have hm_gt_rstar : rstar < m := lt_trans hrstar_lt_m2 hm2_lt_m
          have h2 : cstar.val < (σ m).val := hside3 m hmI hm_gt_rstar
          have h3 : z.2.val = (σ m2).val := by rw [hc_eq]
          have h4 : z'.2.val = (σ m).val := by rw [hcp_eq]
          omega
  -- ## `z.1` is an `I`-row
  have hz1I : z.1 ∈ Submission.Lib.TightStructure.chainRows row := by
    rcases hcover z.1 with hI | hJ
    · exact hI
    · have h1 := hside2 z.1 hJ hr_lt_rstar
      omega
  -- ## The witness: the black cell of row `z.1 + 1`
  have hrn : z.1.val + 1 < n := by have := rstar.isLt; omega
  set succ : Fin n := ⟨z.1.val + 1, hrn⟩ with hsucc
  have hsl : (σ z.1).val < (σ succ).val :=
    (Submission.Lib.TightStructure.sigma_succ_side (B := B) (σ := σ) hcard hrowB hσgraph
      hmem hrowI hcolI hmem2 hrow2 hcol2 hLD hrstar_I hrstar_J hσrstar (r := z.1) hrn
      hr_lt_rstar).1 hz1I
  have hs_range1 : 1 ≤ succ.val := by simp [hsucc]
  have hs_range2 : succ.val ≤ rstar.val := by
    have h : succ.val = z.1.val + 1 := by simp [hsucc]
    omega
  obtain ⟨r₂, hr₂val, hr₂S⟩ := ClaimA succ hs_range1 hs_range2 (σ succ) (hσ succ)
  have hr₂_eq : r₂ = z.1 := by
    apply Fin.ext
    show r₂.val = z.1.val
    have h : succ.val = z.1.val + 1 := by simp [hsucc]
    omega
  rw [hr₂_eq] at hr₂S
  have hz_eq : z = (z.1, σ succ) :=
    right_unique z.1 z (z.1, σ succ) hzS hr₂S rfl rfl hs_lt_c hsl
  have hz2_eq : z.2 = σ succ := congrArg Prod.snd hz_eq
  exact ⟨(succ, σ succ), hσ succ, by rw [hz2_eq], by simp [hsucc]⟩
