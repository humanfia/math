import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# Thin tiles on the boundary, and the thin-cell lemma

Adapted from: here:o011 (session x0030, branch x0030).

For a valid configuration of the `n × n` board (`n ≥ 2`):

* every row contains exactly one black cell (and every column one);
* the first and last rows each contain a height-1 tile (`x_min = x_max = r`), and the
  first and last columns each contain a width-1 tile (`y_min = y_max = c`);
* consequently some black cell `(r,c)` has `k(r,c) ≥ 1`, where `k` counts the tiles
  contained in row `r` plus those contained in column `c` (the `thin_cell` statement of
  the o013 split).

The argument for the first row: let `c1` be the black column of row 1.  The cell
`(0,c1)` is white (else column `c1` would hold two black cells).  Its tile contains row 0
and column `c1`; it cannot reach row 1, where `(1,c1)` is black, so it is contained in
row 0.  The other three cases are analogous.
-/

namespace Submission.Lib.BoundaryThin

open Imo2025P6

variable {n : ℕ}

/-- Every row contains exactly one black cell. -/
theorem existsUnique_black_row [NeZero n]
    {all_black : Finset (Imo2025P6.Point n)}
    {partition : Finset (Imo2025P6.Matilda n all_black)}
    (hv : Imo2025P6.IsValidConfiguration n all_black partition) (r : Fin n) :
    ∃! c : Fin n, (r, c) ∈ all_black := by
  have hcard : all_black.card = n := hv.1
  have hinj : Set.InjOn (fun p : Imo2025P6.Point n => p.1) (↑all_black : Set _) :=
    fun p hp q hq hpq => hv.2.1 p hp q hq (by simpa using congrArg Fin.val hpq)
  have himg : (all_black.image (fun p : Imo2025P6.Point n => p.1)).card = n := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have huniv : all_black.image (fun p : Imo2025P6.Point n => p.1) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    simpa using himg
  have hmem : r ∈ all_black.image (fun p : Imo2025P6.Point n => p.1) := by
    rw [huniv]
    exact Finset.mem_univ r
  obtain ⟨p, hp, hpr⟩ := Finset.mem_image.mp hmem
  have hpeq : (r, p.2) = p := by
    ext <;> simp [hpr]
  have hp' : (r, p.2) ∈ all_black := hpeq ▸ hp
  refine ⟨p.2, hp', ?_⟩
  intro c' hc'
  exact congrArg Prod.snd (hv.2.1 (r, c') hc' (r, p.2) hp' rfl)

/-- Every column contains exactly one black cell. -/
theorem existsUnique_black_col [NeZero n]
    {all_black : Finset (Imo2025P6.Point n)}
    {partition : Finset (Imo2025P6.Matilda n all_black)}
    (hv : Imo2025P6.IsValidConfiguration n all_black partition) (c : Fin n) :
    ∃! r : Fin n, (r, c) ∈ all_black := by
  have hcard : all_black.card = n := hv.1
  have hinj : Set.InjOn (fun p : Imo2025P6.Point n => p.2) (↑all_black : Set _) :=
    fun p hp q hq hpq => hv.2.2.1 p hp q hq (by simpa using congrArg Fin.val hpq)
  have himg : (all_black.image (fun p : Imo2025P6.Point n => p.2)).card = n := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have huniv : all_black.image (fun p : Imo2025P6.Point n => p.2) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    simpa using himg
  have hmem : c ∈ all_black.image (fun p : Imo2025P6.Point n => p.2) := by
    rw [huniv]
    exact Finset.mem_univ c
  obtain ⟨p, hp, hpc⟩ := Finset.mem_image.mp hmem
  have hpeq : (p.1, c) = p := by
    ext <;> simp [hpc]
  have hp' : (p.1, c) ∈ all_black := hpeq ▸ hp
  refine ⟨p.1, hp', ?_⟩
  intro r' hr'
  exact congrArg Prod.fst (hv.2.2.1 (r', c) hr' (p.1, c) hp' rfl)

/-- `(0 : Fin n) ≠ 1` when `n ≥ 2`. -/
theorem fin_zero_ne_one [NeZero n] (hn : 2 ≤ n) : (0 : Fin n) ≠ (1 : Fin n) := by
  intro h
  have hval : ((0 : Fin n) : ℕ) = ((1 : Fin n) : ℕ) := congrArg Fin.val h
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hval
  have h0 : ((0 : Fin n) : ℕ) = 0 := by simp
  omega

/-- The first row contains a tile of height 1. -/
theorem exists_height_one_tile_row_zero [NeZero n] (hn : 2 ≤ n)
    {all_black : Finset (Imo2025P6.Point n)}
    {partition : Finset (Imo2025P6.Matilda n all_black)}
    (hv : Imo2025P6.IsValidConfiguration n all_black partition) :
    ∃ M ∈ partition, M.x_min = 0 ∧ M.x_max = 0 := by
  obtain ⟨c1, hc1, -⟩ := existsUnique_black_row hv (1 : Fin n)
  have hwhite : ((0 : Fin n), c1) ∉ all_black := by
    intro hb
    have hsame : ((0 : Fin n), c1) = ((1 : Fin n), c1) :=
      hv.2.2.1 _ hb _ hc1 rfl
    exact fin_zero_ne_one hn (congrArg Prod.fst hsame)
  obtain ⟨M, ⟨hM, hmem⟩, -⟩ := hv.2.2.2 ((0 : Fin n), c1) hwhite
  obtain ⟨hx1, hx2, hy1, hy2⟩ :
      M.x_min ≤ ((0 : Fin n) : ℕ) ∧ ((0 : Fin n) : ℕ) ≤ M.x_max ∧
        M.y_min ≤ ((c1 : Fin n) : ℕ) ∧ ((c1 : Fin n) : ℕ) ≤ M.y_max := hmem
  have h0 : ((0 : Fin n) : ℕ) = 0 := by simp
  have h1v : ((1 : Fin n) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hxmin : M.x_min = 0 := by omega
  refine ⟨M, hM, hxmin, ?_⟩
  by_contra hne
  have hle : 1 ≤ M.x_max := by omega
  have hmem1 : M.mem ((1 : Fin n), c1) := by
    refine ⟨?_, ?_, hy1, hy2⟩
    · show M.x_min ≤ ((1 : Fin n) : ℕ)
      rw [h1v]; omega
    · show ((1 : Fin n) : ℕ) ≤ M.x_max
      rw [h1v]; omega
  exact M.h_disjoint _ hc1 hmem1

/-- The last row contains a tile of height 1. -/
theorem exists_height_one_tile_row_last [NeZero n] (hn : 2 ≤ n)
    {all_black : Finset (Imo2025P6.Point n)}
    {partition : Finset (Imo2025P6.Matilda n all_black)}
    (hv : Imo2025P6.IsValidConfiguration n all_black partition) :
    ∃ M ∈ partition, M.x_min = n - 1 ∧ M.x_max = n - 1 := by
  obtain ⟨c1, hc1, -⟩ := existsUnique_black_row hv ⟨n - 2, by omega⟩
  have hne : ((⟨n - 2, by omega⟩ : Fin n) : ℕ) ≠ ((⟨n - 1, by omega⟩ : Fin n) : ℕ) := by
    show n - 2 ≠ n - 1
    omega
  have hwhite : ((⟨n - 1, by omega⟩ : Fin n), c1) ∉ all_black := by
    intro hb
    have hsame : ((⟨n - 1, by omega⟩ : Fin n), c1) = ((⟨n - 2, by omega⟩ : Fin n), c1) :=
      hv.2.2.1 _ hb _ hc1 rfl
    have := congrArg (fun p : Imo2025P6.Point n => (p.1 : ℕ)) hsame
    simp only at this
    exact hne this.symm
  obtain ⟨M, ⟨hM, hmem⟩, -⟩ :=
    hv.2.2.2 ((⟨n - 1, by omega⟩ : Fin n), c1) hwhite
  obtain ⟨hx1, hx2, hy1, hy2⟩ :
      M.x_min ≤ ((⟨n - 1, by omega⟩ : Fin n) : ℕ) ∧
        ((⟨n - 1, by omega⟩ : Fin n) : ℕ) ≤ M.x_max ∧
        M.y_min ≤ ((c1 : Fin n) : ℕ) ∧ ((c1 : Fin n) : ℕ) ≤ M.y_max := hmem
  have hxmax : M.x_max = n - 1 := by
    refine le_antisymm (Nat.le_pred_of_lt M.h_x_bound) ?_
    simpa using hx2
  refine ⟨M, hM, ?_, hxmax⟩
  by_contra hne'
  have hx1' : M.x_min ≤ n - 1 := by simpa using hx1
  have hle : M.x_min ≤ n - 2 := by
    clear hx1 hx2 hy1 hy2
    omega
  have hmem2 : M.mem ((⟨n - 2, by omega⟩ : Fin n), c1) := by
    refine ⟨?_, ?_, hy1, hy2⟩
    · show M.x_min ≤ ((⟨n - 2, by omega⟩ : Fin n) : ℕ)
      simpa using hle
    · show ((⟨n - 2, by omega⟩ : Fin n) : ℕ) ≤ M.x_max
      rw [hxmax]
      have h2 : ((⟨n - 2, by omega⟩ : Fin n) : ℕ) = n - 2 := by simp
      rw [h2]
      clear hx1 hx2 hy1 hy2 hxmax
      omega
  exact M.h_disjoint _ hc1 hmem2

/-- The first column contains a tile of width 1. -/
theorem exists_width_one_tile_col_zero [NeZero n] (hn : 2 ≤ n)
    {all_black : Finset (Imo2025P6.Point n)}
    {partition : Finset (Imo2025P6.Matilda n all_black)}
    (hv : Imo2025P6.IsValidConfiguration n all_black partition) :
    ∃ M ∈ partition, M.y_min = 0 ∧ M.y_max = 0 := by
  obtain ⟨r1, hr1, -⟩ := existsUnique_black_col hv (1 : Fin n)
  have hwhite : (r1, (0 : Fin n)) ∉ all_black := by
    intro hb
    have hsame : (r1, (0 : Fin n)) = (r1, (1 : Fin n)) :=
      hv.2.1 _ hb _ hr1 rfl
    exact fin_zero_ne_one hn (congrArg Prod.snd hsame)
  obtain ⟨M, ⟨hM, hmem⟩, -⟩ := hv.2.2.2 (r1, (0 : Fin n)) hwhite
  obtain ⟨hx1, hx2, hy1, hy2⟩ :
      M.x_min ≤ ((r1 : Fin n) : ℕ) ∧ ((r1 : Fin n) : ℕ) ≤ M.x_max ∧
        M.y_min ≤ ((0 : Fin n) : ℕ) ∧ ((0 : Fin n) : ℕ) ≤ M.y_max := hmem
  have h0 : ((0 : Fin n) : ℕ) = 0 := by simp
  have h1v : ((1 : Fin n) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hymin : M.y_min = 0 := by omega
  refine ⟨M, hM, hymin, ?_⟩
  by_contra hne
  have hle : 1 ≤ M.y_max := by omega
  have hmem1 : M.mem (r1, (1 : Fin n)) := by
    refine ⟨hx1, hx2, ?_, ?_⟩
    · show M.y_min ≤ ((1 : Fin n) : ℕ)
      rw [h1v]; omega
    · show ((1 : Fin n) : ℕ) ≤ M.y_max
      rw [h1v]; omega
  exact M.h_disjoint _ hr1 hmem1

/-- The last column contains a tile of width 1. -/
theorem exists_width_one_tile_col_last [NeZero n] (hn : 2 ≤ n)
    {all_black : Finset (Imo2025P6.Point n)}
    {partition : Finset (Imo2025P6.Matilda n all_black)}
    (hv : Imo2025P6.IsValidConfiguration n all_black partition) :
    ∃ M ∈ partition, M.y_min = n - 1 ∧ M.y_max = n - 1 := by
  obtain ⟨r1, hr1, -⟩ := existsUnique_black_col hv ⟨n - 2, by omega⟩
  have hne : ((⟨n - 2, by omega⟩ : Fin n) : ℕ) ≠ ((⟨n - 1, by omega⟩ : Fin n) : ℕ) := by
    show n - 2 ≠ n - 1
    omega
  have hwhite : (r1, (⟨n - 1, by omega⟩ : Fin n)) ∉ all_black := by
    intro hb
    have hsame : (r1, (⟨n - 1, by omega⟩ : Fin n)) = (r1, (⟨n - 2, by omega⟩ : Fin n)) :=
      hv.2.1 _ hb _ hr1 rfl
    have := congrArg (fun p : Imo2025P6.Point n => (p.2 : ℕ)) hsame
    simp only at this
    exact hne this.symm
  obtain ⟨M, ⟨hM, hmem⟩, -⟩ :=
    hv.2.2.2 (r1, (⟨n - 1, by omega⟩ : Fin n)) hwhite
  obtain ⟨hx1, hx2, hy1, hy2⟩ :
      M.x_min ≤ ((r1 : Fin n) : ℕ) ∧ ((r1 : Fin n) : ℕ) ≤ M.x_max ∧
        M.y_min ≤ ((⟨n - 1, by omega⟩ : Fin n) : ℕ) ∧
        ((⟨n - 1, by omega⟩ : Fin n) : ℕ) ≤ M.y_max := hmem
  have hymax : M.y_max = n - 1 := by
    refine le_antisymm (Nat.le_pred_of_lt M.h_y_bound) ?_
    simpa using hy2
  refine ⟨M, hM, ?_, hymax⟩
  by_contra hne'
  have hy1' : M.y_min ≤ n - 1 := by simpa using hy1
  have hle : M.y_min ≤ n - 2 := by
    clear hx1 hx2 hy1 hy2
    omega
  have hmem2 : M.mem (r1, (⟨n - 2, by omega⟩ : Fin n)) := by
    refine ⟨hx1, hx2, ?_, ?_⟩
    · show M.y_min ≤ ((⟨n - 2, by omega⟩ : Fin n) : ℕ)
      simpa using hle
    · show ((⟨n - 2, by omega⟩ : Fin n) : ℕ) ≤ M.y_max
      rw [hymax]
      have h2 : ((⟨n - 2, by omega⟩ : Fin n) : ℕ) = n - 2 := by simp
      rw [h2]
      clear hx1 hx2 hy1 hy2 hymax
      omega
  exact M.h_disjoint _ hr1 hmem2

/-- Thin-cell lemma (`thin_cell` of the o013 split): some black cell `(r,c)` has at least
one tile contained in row `r` or in column `c`. -/
theorem exists_thin_cell [NeZero n] (hn : 2 ≤ n)
    {all_black : Finset (Imo2025P6.Point n)}
    {partition : Finset (Imo2025P6.Matilda n all_black)}
    (hv : Imo2025P6.IsValidConfiguration n all_black partition) :
    ∃ (r c : Fin n), (r, c) ∈ all_black ∧
      1 ≤ (partition.filter (fun M => M.x_min = r.val ∧ M.x_max = r.val)).card +
          (partition.filter (fun M => M.y_min = c.val ∧ M.y_max = c.val)).card := by
  obtain ⟨M, hM, hx1, hx2⟩ := exists_height_one_tile_row_zero hn hv
  obtain ⟨c0, hc0, -⟩ := existsUnique_black_row hv (0 : Fin n)
  refine ⟨0, c0, hc0, ?_⟩
  have hmem : M ∈ partition.filter (fun M : Imo2025P6.Matilda n all_black =>
      M.x_min = (0 : Fin n).val ∧ M.x_max = (0 : Fin n).val) := by
    rw [Finset.mem_filter]
    exact ⟨hM, hx1, hx2⟩
  have hpos : 0 < (partition.filter (fun M : Imo2025P6.Matilda n all_black =>
      M.x_min = (0 : Fin n).val ∧ M.x_max = (0 : Fin n).val)).card :=
    Finset.card_pos.mpr ⟨M, hmem⟩
  have : 0 < (partition.filter (fun M : Imo2025P6.Matilda n all_black =>
      M.x_min = (0 : Fin n).val ∧ M.x_max = (0 : Fin n).val)).card +
      (partition.filter (fun M : Imo2025P6.Matilda n all_black =>
      M.y_min = (c0 : Fin n).val ∧ M.y_max = (c0 : Fin n).val)).card := by omega
  omega

end Submission.Lib.BoundaryThin
