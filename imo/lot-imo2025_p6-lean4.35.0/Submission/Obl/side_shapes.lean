import Mathlib
import ChallengeDeps
import Submission.Lib.BoundaryThin
import Submission.Obl.boundary_order
set_option linter.unusedVariables false

/-!
# `Submission.side_shapes`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.side_shapes`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/side_shapes/`
belong to this obligation.

The proof follows `.lot/split/PROOF.md`, section 3.  Write `p c` for the row of the black
cell of column `c`.  Then:

* `W_l`, the unique width-1 tile of column `0`, is the tile of `(p 1, 0)`: a tile of
  `(p 1, 0)` reaching column `1` would contain the black cell `(p 1, 1)`.  It avoids
  `(r3, 0)`, so it ends at `r3 - 1`; the opposite end is forced by the count `h(r3) = 0`
  applied to the tile of `(r3 - 1, 0)`.
* `S2`, the tile of `(r3, 1)`, is pinned at `y_min = 1`; its `x_max` is `r3` because the
  tiles of `(j, 0)` for `r3 < j <= x_max` would be width-1 tiles of column `0`; its
  `x_min < r3` because `h(r3) = 0`.
* The other two are the mirror images (`W_r` and `S4`).
-/

namespace Submission.Obl.side_shapes

open Imo2025P6

variable {n : ℕ} [NeZero n]

/-- Pinning: the tile covering the cell right of a black cell `(r,c)` has `y_min = c+1`. -/
theorem pin_right {B : Finset (Imo2025P6.Point n)} {M : Imo2025P6.Matilda n B}
    {r c c' : Fin n} (hB : (r, c) ∈ B) (hc' : c'.val = c.val + 1)
    (hmem : M.mem (r, c')) : M.y_min = c.val + 1 := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hmem
  change M.x_min ≤ r.val at hx1
  change r.val ≤ M.x_max at hx2
  change M.y_min ≤ c'.val at hy1
  change c'.val ≤ M.y_max at hy2
  have hy1' : M.y_min ≤ c.val + 1 := by omega
  have hy2' : c.val + 1 ≤ M.y_max := by omega
  refine le_antisymm hy1' ?_
  by_contra hlt
  have hle : M.y_min ≤ c.val := by omega
  have hge : c.val ≤ M.y_max := by omega
  exact M.h_disjoint (r, c) hB ⟨hx1, hx2, hle, hge⟩

/-- Pinning: the tile covering the cell left of a black cell `(r,c)` has `y_max = c-1`. -/
theorem pin_left {B : Finset (Imo2025P6.Point n)} {M : Imo2025P6.Matilda n B}
    {r c c' : Fin n} (hB : (r, c) ∈ B) (hc' : c'.val + 1 = c.val)
    (hmem : M.mem (r, c')) : M.y_max = c.val - 1 := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hmem
  change M.x_min ≤ r.val at hx1
  change r.val ≤ M.x_max at hx2
  change M.y_min ≤ c'.val at hy1
  change c'.val ≤ M.y_max at hy2
  have h2 : c.val - 1 ≤ M.y_max := by omega
  refine le_antisymm ?_ h2
  by_contra hge
  have hge' : c.val ≤ M.y_max := by omega
  have hle : M.y_min ≤ c.val := by omega
  exact M.h_disjoint (r, c) hB ⟨hx1, hx2, hle, hge'⟩

/-- Pinning: the tile covering the cell above a black cell `(r,c)` has `x_max = r-1`. -/
theorem pin_above {B : Finset (Imo2025P6.Point n)} {M : Imo2025P6.Matilda n B}
    {r r' c : Fin n} (hB : (r, c) ∈ B) (hr' : r'.val + 1 = r.val)
    (hmem : M.mem (r', c)) : M.x_max = r.val - 1 := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hmem
  change M.x_min ≤ r'.val at hx1
  change r'.val ≤ M.x_max at hx2
  change M.y_min ≤ c.val at hy1
  change c.val ≤ M.y_max at hy2
  have h2 : r.val - 1 ≤ M.x_max := by omega
  refine le_antisymm ?_ h2
  by_contra hge
  have hge' : r.val ≤ M.x_max := by omega
  have hle : M.x_min ≤ r.val := by omega
  exact M.h_disjoint (r, c) hB ⟨hle, hge', hy1, hy2⟩

/-- Pinning: the tile covering the cell below a black cell `(r,c)` has `x_min = r+1`. -/
theorem pin_below {B : Finset (Imo2025P6.Point n)} {M : Imo2025P6.Matilda n B}
    {r r' c : Fin n} (hB : (r, c) ∈ B) (hr' : r'.val = r.val + 1)
    (hmem : M.mem (r', c)) : M.x_min = r.val + 1 := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hmem
  change M.x_min ≤ r'.val at hx1
  change r'.val ≤ M.x_max at hx2
  change M.y_min ≤ c.val at hy1
  change c.val ≤ M.y_max at hy2
  have h1 : M.x_min ≤ r.val + 1 := by omega
  refine le_antisymm h1 ?_
  by_contra hlt
  have hle : M.x_min ≤ r.val := by omega
  have hge : r.val ≤ M.x_max := by omega
  exact M.h_disjoint (r, c) hB ⟨hle, hge, hy1, hy2⟩

/-- Two tiles of `P` containing the same white cell are equal. -/
theorem eq_of_mem_of_mem {B : Finset (Imo2025P6.Point n)} {P : Finset (Imo2025P6.Matilda n B)}
    (hv : Imo2025P6.IsValidConfiguration n B P) {p : Imo2025P6.Point n} (hp : p ∉ B)
    {M1 M2 : Imo2025P6.Matilda n B} (h1 : M1 ∈ P) (hm1 : M1.mem p)
    (h2 : M2 ∈ P) (hm2 : M2.mem p) : M1 = M2 := by
  obtain ⟨X, ⟨hXP, hXmem⟩, hXuniq⟩ := hv.2.2.2 p hp
  have e1 : M1 = X := hXuniq M1 ⟨h1, hm1⟩
  have e2 : M2 = X := hXuniq M2 ⟨h2, hm2⟩
  rw [e1, e2]

end Submission.Obl.side_shapes

open Submission.Obl.side_shapes

theorem Submission.side_shapes : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)) (P : Finset (Imo2025P6.Matilda n B)), Imo2025P6.IsValidConfiguration n B P → ∀ (L : ℕ) (row col : Fin L → Fin n), (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → ∀ (D : ℕ) (row2 col2 : Fin D → Fin n), (∀ i : Fin D, (row2 i, col2 i) ∈ B) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → ∀ (r1 r2 r3 r4 c1 c2 c3 c4 : Fin n), r1.val = 0 → r2.val = n - 1 → c3.val = 0 → c4.val = n - 1 → (r1, c1) ∈ B → (r2, c2) ∈ B → (r3, c3) ∈ B → (r4, c4) ∈ B → (∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ B) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → ∃ i : Fin L, row' i = r1 ∧ col' i = c1) → (∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ B) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → ∃ i : Fin L, row' i = r2 ∧ col' i = c2) → (∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ B) → (∀ i j : Fin D, i < j → row' i < row' j) → (∀ i j : Fin D, i < j → col' j < col' i) → ∃ i : Fin D, row' i = r3 ∧ col' i = c3) → (∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ B) → (∀ i j : Fin D, i < j → row' i < row' j) → (∀ i j : Fin D, i < j → col' j < col' i) → ∃ i : Fin D, row' i = r4 ∧ col' i = c4) → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.x_min = r1.val ∧ M.x_max = r1.val) (Classical.decPred _) P).card = 1 → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.y_min = c1.val ∧ M.y_max = c1.val) (Classical.decPred _) P).card = 0 → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.x_min = r2.val ∧ M.x_max = r2.val) (Classical.decPred _) P).card = 1 → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.y_min = c2.val ∧ M.y_max = c2.val) (Classical.decPred _) P).card = 0 → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.x_min = r3.val ∧ M.x_max = r3.val) (Classical.decPred _) P).card = 0 → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.y_min = c3.val ∧ M.y_max = c3.val) (Classical.decPred _) P).card = 1 → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.x_min = r4.val ∧ M.x_max = r4.val) (Classical.decPred _) P).card = 0 → (@Finset.filter (Imo2025P6.Matilda n B) (fun M => M.y_min = c4.val ∧ M.y_max = c4.val) (Classical.decPred _) P).card = 1 → (∃ M : Imo2025P6.Matilda n B, M ∈ P ∧ M.y_min = 0 ∧ M.y_max = 0 ∧ M.x_max = r3.val - 1 ∧ (∀ (r c : Fin n), (r, c) ∈ B → c.val = 1 → M.x_min ≤ r.val)) ∧ (∃ M : Imo2025P6.Matilda n B, M ∈ P ∧ M.x_max = r3.val ∧ M.y_min = 1 ∧ M.x_min < r3.val ∧ (∀ (r c : Fin n), (r, c) ∈ B → c.val = 1 → r.val < M.x_min)) ∧ (∃ M : Imo2025P6.Matilda n B, M ∈ P ∧ M.y_min = n - 1 ∧ M.y_max = n - 1 ∧ M.x_min = r4.val + 1 ∧ (∀ (r c : Fin n), (r, c) ∈ B → c.val = n - 2 → M.x_max ≥ r.val)) ∧ (∃ M : Imo2025P6.Matilda n B, M ∈ P ∧ M.y_max = n - 2 ∧ M.x_min = r4.val ∧ r4.val < M.x_max ∧ (∀ (r c : Fin n), (r, c) ∈ B → c.val = n - 2 → M.x_max < r.val)) := by
  intro n _inst hn B P hv L row col hrow hrowmono hcolmono D row2 col2 hrow2 hrow2mono hcol2dec r1 r2 r3 r4 c1 c2 c3 c4 hr1 hr2 hc3 hc4 hx1 hx2 hx3 hx4 hi1 hi2 hd3 hd4 hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8
  -- Consequences of the four essentialities (the dependency o042).
  have hbo := Submission.boundary_order n hn B P hv L row col hrow hrowmono hcolmono D row2 col2 hrow2 hrow2mono hcol2dec r1 r2 r3 r4 c1 c2 c3 c4 hr1 hr2 hc3 hc4 hx1 hx2 hx3 hx4 hi1 hi2 hd3 hd4
  obtain ⟨h2L, h2D, hc1c2, hr4r3, hc1ne0, hc1neN, hc2ne0, hc2neN, hr3ne0, hr3neN, hr4ne0, hr4neN, hb1, hb2, hb3, hb4⟩ := hbo
  -- The counts, with the filter decidability instance normalised.
  have hC5' : (P.filter (fun M => M.x_min = r3.val ∧ M.x_max = r3.val)).card = 0 := by
    have h := hC5
    rwa [show @Finset.filter (Imo2025P6.Matilda n B)
          (fun M => M.x_min = r3.val ∧ M.x_max = r3.val) (Classical.decPred _) P
        = P.filter (fun M => M.x_min = r3.val ∧ M.x_max = r3.val) from
      Finset.filter_congr_decidable P _ (Classical.decPred _)] at h
  have hC6' : (P.filter (fun M => M.y_min = c3.val ∧ M.y_max = c3.val)).card = 1 := by
    have h := hC6
    rwa [show @Finset.filter (Imo2025P6.Matilda n B)
          (fun M => M.y_min = c3.val ∧ M.y_max = c3.val) (Classical.decPred _) P
        = P.filter (fun M => M.y_min = c3.val ∧ M.y_max = c3.val) from
      Finset.filter_congr_decidable P _ (Classical.decPred _)] at h
  have hC7' : (P.filter (fun M => M.x_min = r4.val ∧ M.x_max = r4.val)).card = 0 := by
    have h := hC7
    rwa [show @Finset.filter (Imo2025P6.Matilda n B)
          (fun M => M.x_min = r4.val ∧ M.x_max = r4.val) (Classical.decPred _) P
        = P.filter (fun M => M.x_min = r4.val ∧ M.x_max = r4.val) from
      Finset.filter_congr_decidable P _ (Classical.decPred _)] at h
  have hC8' : (P.filter (fun M => M.y_min = c4.val ∧ M.y_max = c4.val)).card = 1 := by
    have h := hC8
    rwa [show @Finset.filter (Imo2025P6.Matilda n B)
          (fun M => M.y_min = c4.val ∧ M.y_max = c4.val) (Classical.decPred _) P
        = P.filter (fun M => M.y_min = c4.val ∧ M.y_max = c4.val) from
      Finset.filter_congr_decidable P _ (Classical.decPred _)] at h
  -- The black cells of columns `1` and `n-2`.
  have h1v : ((1 : Fin n)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  obtain ⟨p1, hp1B, hp1uniq⟩ := Submission.Lib.BoundaryThin.existsUnique_black_col hv (1 : Fin n)
  have hp1lt : p1.val < r3.val := hb3 p1 (1 : Fin n) hp1B h1v
  let cN2 : Fin n := ⟨n - 2, by omega⟩
  have hcN2v : cN2.val = n - 2 := rfl
  obtain ⟨p2, hp2B, hp2uniq⟩ := Submission.Lib.BoundaryThin.existsUnique_black_col hv cN2
  have hp2gt : r4.val < p2.val := hb4 p2 cN2 hp2B hcN2v
  -- ## `W_l`: the unique width-1 tile of column `0`, which is the tile of `(p 1, 0)`.
  have hwhite_p1c0 : (p1, (0 : Fin n)) ∉ B := by
    intro hb
    have hpy : Imo2025P6.py (p1, (0 : Fin n)) = Imo2025P6.py (r3, c3) := by
      show ((0 : Fin n)).val = c3.val
      rw [hc3]
      rfl
    have heq : (p1, (0 : Fin n)) = (r3, c3) := hv.2.2.1 _ hb _ hx3 hpy
    have hval := congrArg (fun p : Imo2025P6.Point n => p.1.val) heq
    simp only at hval
    omega
  obtain ⟨Wl, ⟨hWlP, hWlmem⟩, hWluniq⟩ := hv.2.2.2 (p1, (0 : Fin n)) hwhite_p1c0
  obtain ⟨hWlx1, hWlx2, hWly1, hWly2⟩ := hWlmem
  change Wl.x_min ≤ p1.val at hWlx1
  change p1.val ≤ Wl.x_max at hWlx2
  change Wl.y_min ≤ 0 at hWly1
  change 0 ≤ Wl.y_max at hWly2
  have hWl_ymin : Wl.y_min = 0 := by omega
  have hWl_ymax : Wl.y_max = 0 := by
    by_contra hne
    have hge : 1 ≤ Wl.y_max := by omega
    have hmem : Wl.mem (p1, (1 : Fin n)) := by
      refine ⟨hWlx1, hWlx2, ?_, ?_⟩
      · change Wl.y_min ≤ ((1 : Fin n)).val; rw [h1v]; omega
      · change ((1 : Fin n)).val ≤ Wl.y_max; rw [h1v]; omega
    exact Wl.h_disjoint (p1, (1 : Fin n)) hp1B hmem
  -- `W_l` is the unique width-1 tile of column `0` (count `v(0) = 1`).
  have hWl_unique : ∀ M ∈ P, M.y_min = 0 → M.y_max = 0 → M = Wl := by
    intro M hMP h1 h2
    obtain ⟨X, hX⟩ := Finset.card_eq_one.mp hC6'
    have hWin : Wl ∈ P.filter (fun M => M.y_min = c3.val ∧ M.y_max = c3.val) :=
      Finset.mem_filter.mpr ⟨hWlP, by omega, by omega⟩
    rw [hX] at hWin
    have hWlX : Wl = X := Finset.eq_of_mem_singleton hWin
    have hMin : M ∈ P.filter (fun M => M.y_min = c3.val ∧ M.y_max = c3.val) :=
      Finset.mem_filter.mpr ⟨hMP, by omega, by omega⟩
    rw [hX] at hMin
    have hMX : M = X := Finset.eq_of_mem_singleton hMin
    rw [hMX, hWlX]
  -- `W_l` avoids `(r3, c3)`, so it lies above row `r3`.
  have hWl_xmax_le : Wl.x_max ≤ r3.val - 1 := by
    have hlt : Wl.x_max < r3.val := by
      by_contra hge
      have hge' : r3.val ≤ Wl.x_max := by omega
      have hmem : Wl.mem (r3, c3) := by
        refine ⟨?_, hge', ?_, ?_⟩
        · change Wl.x_min ≤ r3.val; omega
        · change Wl.y_min ≤ c3.val; omega
        · change c3.val ≤ Wl.y_max; omega
      exact Wl.h_disjoint (r3, c3) hx3 hmem
    omega
  -- ## `S2`: the tile of `(r3, 1)`, right of `x3`.
  have hwhite_r3_1 : (r3, (1 : Fin n)) ∉ B := by
    intro hb
    have heq : (r3, (1 : Fin n)) = (p1, (1 : Fin n)) := hv.2.2.1 _ hb _ hp1B rfl
    have hval := congrArg (fun p : Imo2025P6.Point n => p.1.val) heq
    simp only at hval
    omega
  obtain ⟨S2, ⟨hS2P, hS2mem⟩, hS2uniq⟩ := hv.2.2.2 (r3, (1 : Fin n)) hwhite_r3_1
  obtain ⟨hS2x1, hS2x2, hS2y1, hS2y2⟩ := hS2mem
  change S2.x_min ≤ r3.val at hS2x1
  change r3.val ≤ S2.x_max at hS2x2
  change S2.y_min ≤ ((1 : Fin n)).val at hS2y1
  change ((1 : Fin n)).val ≤ S2.y_max at hS2y2
  have hS2_ymin : S2.y_min = 1 := by
    have h := pin_right (B := B) (M := S2) (r := r3) (c := c3) (c' := (1 : Fin n))
      hx3 (by rw [h1v]; omega) ⟨hS2x1, hS2x2, hS2y1, hS2y2⟩
    omega
  -- `S2.x_max = r3`: otherwise the tiles of `(j,0)` for `r3 < j <= x_max` are width-1
  -- tiles of column `0` lying below `r3`.
  have hS2_xmax : S2.x_max = r3.val := by
    refine le_antisymm ?_ hS2x2
    by_contra hle
    have hgt : r3.val < S2.x_max := by omega
    let j : Fin n := ⟨r3.val + 1, by omega⟩
    have hjv : j.val = r3.val + 1 := rfl
    have hjS2 : S2.mem (j, (1 : Fin n)) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change S2.x_min ≤ j.val; omega
      · change j.val ≤ S2.x_max; omega
      · change S2.y_min ≤ ((1 : Fin n)).val; rw [h1v]; omega
      · change ((1 : Fin n)).val ≤ S2.y_max; rw [h1v]; omega
    have hwhite_j0 : (j, (0 : Fin n)) ∉ B := by
      intro hb
      have hpy : Imo2025P6.py (j, (0 : Fin n)) = Imo2025P6.py (r3, c3) := by
        show ((0 : Fin n)).val = c3.val
        rw [hc3]
        rfl
      have heq : (j, (0 : Fin n)) = (r3, c3) := hv.2.2.1 _ hb _ hx3 hpy
      have hval := congrArg (fun p : Imo2025P6.Point n => p.1.val) heq
      simp only at hval
      omega
    obtain ⟨Tj, ⟨hTjP, hTjmem⟩, -⟩ := hv.2.2.2 (j, (0 : Fin n)) hwhite_j0
    obtain ⟨hTjx1, hTjx2, hTjy1, hTjy2⟩ := hTjmem
    change Tj.x_min ≤ j.val at hTjx1
    change j.val ≤ Tj.x_max at hTjx2
    change Tj.y_min ≤ 0 at hTjy1
    change 0 ≤ Tj.y_max at hTjy2
    have hTj_ymin : Tj.y_min = 0 := by omega
    have hTj_ymax : Tj.y_max = 0 := by
      by_contra hne
      have hge : 1 ≤ Tj.y_max := by omega
      have hmem1 : Tj.mem (j, (1 : Fin n)) := by
        refine ⟨hTjx1, hTjx2, ?_, ?_⟩
        · change Tj.y_min ≤ ((1 : Fin n)).val; rw [h1v]; omega
        · change ((1 : Fin n)).val ≤ Tj.y_max; rw [h1v]; omega
      have hwhite_j1 : (j, (1 : Fin n)) ∉ B := by
        intro hb
        have heq : (j, (1 : Fin n)) = (p1, (1 : Fin n)) := hv.2.2.1 _ hb _ hp1B rfl
        have hval := congrArg (fun p : Imo2025P6.Point n => p.1.val) heq
        simp only at hval
        omega
      have heqTS : Tj = S2 := eq_of_mem_of_mem hv hwhite_j1 hTjP hmem1 hS2P hjS2
      rw [heqTS] at hTj_ymin
      omega
    have hTjW : Tj = Wl := hWl_unique Tj hTjP hTj_ymin hTj_ymax
    have hle' : j.val ≤ Wl.x_max := by
      rw [← hTjW]
      exact hTjx2
    omega
  -- `S2.x_min < r3`: else `S2` is a height-1 tile of row `r3`, contradicting `h(r3) = 0`.
  have hS2_xmin_lt : S2.x_min < r3.val := by
    by_contra hge
    have hxmin : S2.x_min = r3.val := by omega
    have hmem : S2 ∈ P.filter (fun M => M.x_min = r3.val ∧ M.x_max = r3.val) :=
      Finset.mem_filter.mpr ⟨hS2P, hxmin, hS2_xmax⟩
    have hpos : 0 < (P.filter (fun M => M.x_min = r3.val ∧ M.x_max = r3.val)).card :=
      Finset.card_pos.mpr ⟨S2, hmem⟩
    omega
  -- `W_l.x_max = r3 - 1`: else the tile `Q` of `(r3-1, c3)` is a non-width-1 tile above
  -- `x3`, and it meets `S2`.
  have hWl_xmax : Wl.x_max = r3.val - 1 := by
    refine le_antisymm hWl_xmax_le ?_
    by_contra hlt
    have hlt' : Wl.x_max < r3.val - 1 := by omega
    have hr3pos : 1 ≤ r3.val := by omega
    let r3p : Fin n := ⟨r3.val - 1, by omega⟩
    have hr3pv : r3p.val = r3.val - 1 := rfl
    have hwhite_q : (r3p, c3) ∉ B := by
      intro hb
      have heq : (r3p, c3) = (r3, c3) := hv.2.2.1 _ hb _ hx3 rfl
      have hval := congrArg (fun p : Imo2025P6.Point n => p.1.val) heq
      simp only at hval
      omega
    obtain ⟨Q, ⟨hQP, hQmem⟩, -⟩ := hv.2.2.2 (r3p, c3) hwhite_q
    obtain ⟨hQx1, hQx2, hQy1, hQy2⟩ := hQmem
    change Q.x_min ≤ r3p.val at hQx1
    change r3p.val ≤ Q.x_max at hQx2
    change Q.y_min ≤ c3.val at hQy1
    change c3.val ≤ Q.y_max at hQy2
    have hQxmax : Q.x_max = r3.val - 1 :=
      pin_above (B := B) (M := Q) (r := r3) (r' := r3p) (c := c3) hx3 (by omega)
        ⟨hQx1, hQx2, hQy1, hQy2⟩
    have hQymin : Q.y_min = 0 := by omega
    have hQne : Q ≠ Wl := by
      intro heq
      have hx : Q.x_max = Wl.x_max := by rw [heq]
      omega
    have hQymax_ne : Q.y_max ≠ 0 := by
      intro h0
      exact hQne (hWl_unique Q hQP hQymin h0)
    have hQymax_ge : 1 ≤ Q.y_max := by omega
    have hQmem1 : Q.mem (r3p, (1 : Fin n)) := by
      refine ⟨hQx1, hQx2, ?_, ?_⟩
      · change Q.y_min ≤ ((1 : Fin n)).val; rw [h1v]; omega
      · change ((1 : Fin n)).val ≤ Q.y_max; rw [h1v]; omega
    have hwhite_cell : (r3p, (1 : Fin n)) ∉ B := by
      intro hb
      have heq : (r3p, (1 : Fin n)) = (p1, (1 : Fin n)) := hv.2.2.1 _ hb _ hp1B rfl
      have hval := congrArg (fun p : Imo2025P6.Point n => p.1.val) heq
      simp only at hval
      omega
    have hS2_mem1 : S2.mem (r3p, (1 : Fin n)) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change S2.x_min ≤ r3p.val; omega
      · change r3p.val ≤ S2.x_max; omega
      · change S2.y_min ≤ ((1 : Fin n)).val; rw [h1v]; omega
      · change ((1 : Fin n)).val ≤ S2.y_max; rw [h1v]; omega
    have heqQS : Q = S2 := eq_of_mem_of_mem hv hwhite_cell hQP hQmem1 hS2P hS2_mem1
    have hx : Q.x_max = S2.x_max := by rw [heqQS]
    omega
  -- ## `W_r`: the unique width-1 tile of column `n-1`, which is the tile of `(p (n-2), c4)`.
  have hwhite_p2c4 : (p2, c4) ∉ B := by
    intro hb
    have heq : (p2, c4) = (r4, c4) := hv.2.2.1 _ hb _ hx4 rfl
    have hval := congrArg (fun p : Imo2025P6.Point n => p.1.val) heq
    simp only at hval
    omega
  obtain ⟨Wr, ⟨hWrP, hWrmem⟩, hWruniq⟩ := hv.2.2.2 (p2, c4) hwhite_p2c4
  obtain ⟨hWrx1, hWrx2, hWry1, hWry2⟩ := hWrmem
  change Wr.x_min ≤ p2.val at hWrx1
  change p2.val ≤ Wr.x_max at hWrx2
  change Wr.y_min ≤ c4.val at hWry1
  change c4.val ≤ Wr.y_max at hWry2
  have hWr_ymax : Wr.y_max = n - 1 := by
    have := Wr.h_y_bound
    omega
  have hWr_ymin : Wr.y_min = n - 1 := by
    by_contra hne
    have hy := Wr.h_y_le
    have hle : Wr.y_min ≤ n - 2 := by omega
    have hmem : Wr.mem (p2, cN2) := by
      refine ⟨hWrx1, hWrx2, ?_, ?_⟩
      · change Wr.y_min ≤ cN2.val; rw [hcN2v]; omega
      · change cN2.val ≤ Wr.y_max; rw [hcN2v]; omega
    exact Wr.h_disjoint (p2, cN2) hp2B hmem
  have hWr_unique : ∀ M ∈ P, M.y_min = n - 1 → M.y_max = n - 1 → M = Wr := by
    intro M hMP h1 h2
    obtain ⟨X, hX⟩ := Finset.card_eq_one.mp hC8'
    have hWin : Wr ∈ P.filter (fun M => M.y_min = c4.val ∧ M.y_max = c4.val) :=
      Finset.mem_filter.mpr ⟨hWrP, by omega, by omega⟩
    rw [hX] at hWin
    have hWrX : Wr = X := Finset.eq_of_mem_singleton hWin
    have hMin : M ∈ P.filter (fun M => M.y_min = c4.val ∧ M.y_max = c4.val) :=
      Finset.mem_filter.mpr ⟨hMP, by omega, by omega⟩
    rw [hX] at hMin
    have hMX : M = X := Finset.eq_of_mem_singleton hMin
    rw [hMX, hWrX]
  -- `W_r` avoids `(r4, c4)`, so it lies below row `r4`.
  have hWr_xmin_ge : r4.val + 1 ≤ Wr.x_min := by
    by_contra hlt
    have hle : Wr.x_min ≤ r4.val := by omega
    have hmem : Wr.mem (r4, c4) := by
      refine ⟨hle, ?_, ?_, ?_⟩
      · change r4.val ≤ Wr.x_max; omega
      · change Wr.y_min ≤ c4.val; omega
      · change c4.val ≤ Wr.y_max; omega
    exact Wr.h_disjoint (r4, c4) hx4 hmem
  -- ## `S4`: the tile of `(r4, cN2)`, left of `x4`.
  have hwhite_r4cN2 : (r4, cN2) ∉ B := by
    intro hb
    have heq : (r4, cN2) = (p2, cN2) := hv.2.2.1 _ hb _ hp2B rfl
    have hval := congrArg (fun p : Imo2025P6.Point n => p.1.val) heq
    simp only at hval
    omega
  obtain ⟨S4, ⟨hS4P, hS4mem⟩, hS4uniq⟩ := hv.2.2.2 (r4, cN2) hwhite_r4cN2
  obtain ⟨hS4x1, hS4x2, hS4y1, hS4y2⟩ := hS4mem
  change S4.x_min ≤ r4.val at hS4x1
  change r4.val ≤ S4.x_max at hS4x2
  change S4.y_min ≤ cN2.val at hS4y1
  change cN2.val ≤ S4.y_max at hS4y2
  have hS4_ymax : S4.y_max = n - 2 := by
    have h := pin_left (B := B) (M := S4) (r := r4) (c := c4) (c' := cN2)
      hx4 (by rw [hcN2v]; omega) ⟨hS4x1, hS4x2, hS4y1, hS4y2⟩
    omega
  -- `S4.x_min = r4`: else the tile of `(j, c4)` with `j = S4.x_min` is a width-1 tile
  -- of column `n-1` above `r4`.
  have hS4_xmin : S4.x_min = r4.val := by
    refine le_antisymm hS4x1 ?_
    by_contra hlt
    have hlt' : S4.x_min < r4.val := by omega
    let a : Fin n := ⟨S4.x_min, by omega⟩
    have hav : a.val = S4.x_min := rfl
    have hS4a : S4.mem (a, cN2) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change S4.x_min ≤ a.val; omega
      · change a.val ≤ S4.x_max; omega
      · change S4.y_min ≤ cN2.val; rw [hcN2v]; omega
      · change cN2.val ≤ S4.y_max; rw [hcN2v]; omega
    have hwhite_a4 : (a, c4) ∉ B := by
      intro hb
      have heq : (a, c4) = (r4, c4) := hv.2.2.1 _ hb _ hx4 rfl
      have hval := congrArg (fun p : Imo2025P6.Point n => p.1.val) heq
      simp only at hval
      omega
    obtain ⟨T, ⟨hTP, hTmem⟩, -⟩ := hv.2.2.2 (a, c4) hwhite_a4
    obtain ⟨hTx1, hTx2, hTy1, hTy2⟩ := hTmem
    change T.x_min ≤ a.val at hTx1
    change a.val ≤ T.x_max at hTx2
    change T.y_min ≤ c4.val at hTy1
    change c4.val ≤ T.y_max at hTy2
    have hT_ymax : T.y_max = n - 1 := by
      have := T.h_y_bound
      omega
    have hT_ymin_ge : n - 1 ≤ T.y_min := by
      by_contra hlt2
      have hy := T.h_y_le
      have hle : T.y_min ≤ n - 2 := by omega
      have hTa : T.mem (a, cN2) := by
        refine ⟨hTx1, hTx2, ?_, ?_⟩
        · change T.y_min ≤ cN2.val; rw [hcN2v]; omega
        · change cN2.val ≤ T.y_max; rw [hcN2v]; omega
      have hne : T ≠ S4 := by
        intro heq
        rw [heq] at hT_ymax
        omega
      by_cases hblack : (a, cN2) ∈ B
      · exact T.h_disjoint (a, cN2) hblack hTa
      · exact hne (eq_of_mem_of_mem hv hblack hTP hTa hS4P hS4a)
    have hT_ymin : T.y_min = n - 1 := by
      have := T.h_y_le
      omega
    have hTW : T = Wr := hWr_unique T hTP hT_ymin hT_ymax
    have hle : Wr.x_min ≤ a.val := by
      rw [← hTW]
      exact hTx1
    omega
  have hS4_xmax_gt : r4.val < S4.x_max := by
    by_contra hle
    have hx := S4.h_x_le
    have hxmax : S4.x_max = r4.val := by omega
    have hmem : S4 ∈ P.filter (fun M => M.x_min = r4.val ∧ M.x_max = r4.val) :=
      Finset.mem_filter.mpr ⟨hS4P, hS4_xmin, hxmax⟩
    have hpos : 0 < (P.filter (fun M => M.x_min = r4.val ∧ M.x_max = r4.val)).card :=
      Finset.card_pos.mpr ⟨S4, hmem⟩
    omega
  -- `W_r.x_min = r4 + 1`: else the tile `Q` of `(r4+1, c4)` is a non-width-1 tile below
  -- `x4`, and it meets `S4`.
  have hWr_xmin : Wr.x_min = r4.val + 1 := by
    refine le_antisymm ?_ hWr_xmin_ge
    by_contra hgt
    have hgt' : r4.val + 1 < Wr.x_min := by omega
    let r4s : Fin n := ⟨r4.val + 1, by omega⟩
    have hr4sv : r4s.val = r4.val + 1 := rfl
    have hwhite_q : (r4s, c4) ∉ B := by
      intro hb
      have heq : (r4s, c4) = (r4, c4) := hv.2.2.1 _ hb _ hx4 rfl
      have hval := congrArg (fun p : Imo2025P6.Point n => p.1.val) heq
      simp only at hval
      omega
    obtain ⟨Q, ⟨hQP, hQmem⟩, -⟩ := hv.2.2.2 (r4s, c4) hwhite_q
    obtain ⟨hQx1, hQx2, hQy1, hQy2⟩ := hQmem
    change Q.x_min ≤ r4s.val at hQx1
    change r4s.val ≤ Q.x_max at hQx2
    change Q.y_min ≤ c4.val at hQy1
    change c4.val ≤ Q.y_max at hQy2
    have hQxmin : Q.x_min = r4.val + 1 :=
      pin_below (B := B) (M := Q) (r := r4) (r' := r4s) (c := c4) hx4 (by omega)
        ⟨hQx1, hQx2, hQy1, hQy2⟩
    have hQymax : Q.y_max = n - 1 := by
      have := Q.h_y_bound
      omega
    have hQne : Q ≠ Wr := by
      intro heq
      have hx : Q.x_min = Wr.x_min := by rw [heq]
      omega
    have hQymin_le : Q.y_min ≤ n - 2 := by
      by_contra hlt2
      have hy := Q.h_y_le
      have hy' : Q.y_min = n - 1 := by omega
      exact hQne (hWr_unique Q hQP hy' hQymax)
    have hQmem_cN2 : Q.mem (r4s, cN2) := by
      refine ⟨hQx1, hQx2, ?_, ?_⟩
      · change Q.y_min ≤ cN2.val; rw [hcN2v]; omega
      · change cN2.val ≤ Q.y_max; rw [hcN2v]; omega
    have hS4xmax_le : S4.x_max ≤ r4.val := by
      by_contra hge
      have hge' : r4s.val ≤ S4.x_max := by omega
      have hS4mem_cN2 : S4.mem (r4s, cN2) := by
        refine ⟨?_, hge', ?_, ?_⟩
        · change S4.x_min ≤ r4s.val; omega
        · change S4.y_min ≤ cN2.val; rw [hcN2v]; omega
        · change cN2.val ≤ S4.y_max; rw [hcN2v]; omega
      by_cases hblack : (r4s, cN2) ∈ B
      · exact Q.h_disjoint (r4s, cN2) hblack hQmem_cN2
      · have heq : Q = S4 := eq_of_mem_of_mem hv hblack hQP hQmem_cN2 hS4P hS4mem_cN2
        have hx : Q.x_min = S4.x_min := by rw [heq]
        omega
    omega
  -- The four cross conditions.
  have hW1cross : ∀ (r c : Fin n), (r, c) ∈ B → c.val = 1 → Wl.x_min ≤ r.val := by
    intro r c hbc hcv
    have hc : c = (1 : Fin n) := Fin.ext (by rw [hcv, h1v])
    rw [hc] at hbc
    have heq : (r, (1 : Fin n)) = (p1, (1 : Fin n)) := hv.2.2.1 _ hbc _ hp1B rfl
    have hr : r = p1 := congrArg Prod.fst heq
    rw [hr]
    exact hWlx1
  have hW2cross : ∀ (r c : Fin n), (r, c) ∈ B → c.val = 1 → r.val < S2.x_min := by
    intro r c hbc hcv
    have hc : c = (1 : Fin n) := Fin.ext (by rw [hcv, h1v])
    rw [hc] at hbc
    have heq : (r, (1 : Fin n)) = (p1, (1 : Fin n)) := hv.2.2.1 _ hbc _ hp1B rfl
    have hr : r = p1 := congrArg Prod.fst heq
    rw [hr]
    by_contra hle
    have hle' : S2.x_min ≤ p1.val := by omega
    have hmem : S2.mem (p1, (1 : Fin n)) := by
      refine ⟨hle', ?_, ?_, ?_⟩
      · change p1.val ≤ S2.x_max; omega
      · change S2.y_min ≤ ((1 : Fin n)).val; rw [h1v]; omega
      · change ((1 : Fin n)).val ≤ S2.y_max; rw [h1v]; omega
    exact S2.h_disjoint (p1, (1 : Fin n)) hp1B hmem
  have hW3cross : ∀ (r c : Fin n), (r, c) ∈ B → c.val = n - 2 → Wr.x_max ≥ r.val := by
    intro r c hbc hcv
    have hc : c = cN2 := Fin.ext (by rw [hcv, hcN2v])
    rw [hc] at hbc
    have heq : (r, cN2) = (p2, cN2) := hv.2.2.1 _ hbc _ hp2B rfl
    have hr : r = p2 := congrArg Prod.fst heq
    rw [hr]
    exact hWrx2
  have hW4cross : ∀ (r c : Fin n), (r, c) ∈ B → c.val = n - 2 → S4.x_max < r.val := by
    intro r c hbc hcv
    have hc : c = cN2 := Fin.ext (by rw [hcv, hcN2v])
    rw [hc] at hbc
    have heq : (r, cN2) = (p2, cN2) := hv.2.2.1 _ hbc _ hp2B rfl
    have hr : r = p2 := congrArg Prod.fst heq
    rw [hr]
    by_contra hle
    have hle' : p2.val ≤ S4.x_max := by omega
    have hmem : S4.mem (p2, cN2) := by
      refine ⟨?_, hle', ?_, ?_⟩
      · change S4.x_min ≤ p2.val; omega
      · change S4.y_min ≤ cN2.val; rw [hcN2v]; omega
      · change cN2.val ≤ S4.y_max; rw [hcN2v]; omega
    exact S4.h_disjoint (p2, cN2) hp2B hmem
  exact ⟨⟨Wl, hWlP, hWl_ymin, hWl_ymax, hWl_xmax, hW1cross⟩,
    ⟨S2, hS2P, hS2_xmax, hS2_ymin, hS2_xmin_lt, hW2cross⟩,
    ⟨Wr, hWrP, hWr_ymin, hWr_ymax, hWr_xmin, hW3cross⟩,
    ⟨S4, hS4P, hS4_ymax, hS4_xmin, hS4_xmax_gt, hW4cross⟩⟩
