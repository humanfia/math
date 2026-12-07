import Mathlib
import Submission.Lib.BR3Incidence

/-! Adapted from: here:o161

Cell representatives and bounded ball overlap from accepted o077,
`Submission/Obl/br3_rw_critical_endpoint/Cells.lean` and `Light.lean`.
-/

namespace Submission.Lib.BR3TwoSided.Cells

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane plane_dist_le plane_dist_sq)

/-- The grid cell of side `h` containing a point. -/
noncomputable def cell (h : ℝ) (x : Plane) : ℤ × ℤ := (⌊x 0 / h⌋, ⌊x 1 / h⌋)

lemma abs_sub_lt_of_floor_div_eq {h a b : ℝ} (hh : 0 < h) (hab : ⌊a / h⌋ = ⌊b / h⌋) :
    |a - b| < h := by
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hab
  have h2 : a - b = h * (a / h - b / h) := by field_simp
  rw [h2, abs_mul, abs_of_pos hh]
  nlinarith [abs_nonneg (a / h - b / h)]

lemma coord_close_of_cell_eq {h : ℝ} (hh : 0 < h) {x y : Plane}
    (hxy : cell h x = cell h y) : |x 0 - y 0| < h ∧ |x 1 - y 1| < h := by
  simp only [cell, Prod.mk.injEq] at hxy
  exact ⟨abs_sub_lt_of_floor_div_eq hh hxy.1, abs_sub_lt_of_floor_div_eq hh hxy.2⟩

lemma dist_lt_of_cell_eq {h : ℝ} (hh : 0 < h) {x y : Plane}
    (hxy : cell h x = cell h y) : dist x y < 2 * h := by
  have hc := coord_close_of_cell_eq hh hxy
  linarith [plane_dist_le x y]

lemma abs_coord0_le_dist (x y : Plane) : |x 0 - y 0| ≤ dist x y := by
  have hsq := plane_dist_sq x y
  apply abs_le_of_sq_le_sq' _ dist_nonneg |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)
  nlinarith [sq_nonneg (x 1 - y 1)]

lemma abs_coord1_le_dist (x y : Plane) : |x 1 - y 1| ≤ dist x y := by
  have hsq := plane_dist_sq x y
  apply abs_le_of_sq_le_sq' _ dist_nonneg |>.elim (fun h1 h2 => abs_le.mpr ⟨h1, h2⟩)
  nlinarith [sq_nonneg (x 0 - y 0)]

/-- Canonical representative of an occupied cell. -/
noncomputable def cellRep (V : Finset Plane) (h : ℝ) (c : ℤ × ℤ) : Plane := by
  classical
  exact if hc : ∃ l ∈ V, cell h l = c then hc.choose else 0

lemma cellRep_spec {V : Finset Plane} {h : ℝ} {c : ℤ × ℤ}
    (hc : ∃ l ∈ V, cell h l = c) : cellRep V h c ∈ V ∧ cell h (cellRep V h c) = c := by
  classical
  have h1 : cellRep V h c = hc.choose := by simp [cellRep, hc]
  rw [h1]
  exact hc.choose_spec

lemma cellRep_mem_image {V : Finset Plane} {h : ℝ} {c : ℤ × ℤ}
    (hc : c ∈ V.image (cell h)) : cellRep V h c ∈ V ∧ cell h (cellRep V h c) = c := by
  classical
  obtain ⟨l, hl, hlc⟩ := Finset.mem_image.mp hc
  exact cellRep_spec ⟨l, hl, hlc⟩

lemma floor_div_close {h u v : ℝ} (hh : 0 < h) (huv : |u - v| ≤ h) :
    ⌊v / h⌋ - 1 ≤ ⌊u / h⌋ ∧ ⌊u / h⌋ ≤ ⌊v / h⌋ + 1 := by
  have hq : |u / h - v / h| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos hh, div_le_one hh]
    exact huv
  have hq' := abs_le.mp hq
  have hu1 := Int.floor_le (u / h)
  have hu2 := Int.lt_floor_add_one (u / h)
  have hv1 := Int.floor_le (v / h)
  have hv2 := Int.lt_floor_add_one (v / h)
  constructor
  · have : ((⌊v / h⌋ : ℤ) : ℝ) - 1 < (⌊u / h⌋ : ℝ) + 1 := by linarith
    have : (⌊v / h⌋ : ℤ) - 1 < ⌊u / h⌋ + 1 := by exact_mod_cast this
    omega
  · have : ((⌊u / h⌋ : ℤ) : ℝ) < (⌊v / h⌋ : ℝ) + 1 + 1 := by linarith
    have : (⌊u / h⌋ : ℤ) < ⌊v / h⌋ + 1 + 1 := by exact_mod_cast this
    omega

/-- A ball of radius `h` meets at most nine cells of side `h`. -/
lemma cells_of_ball_card {h : ℝ} (hh : 0 < h) (S : Finset Plane) (x : Plane)
    (hS : ∀ y ∈ S, dist y x ≤ h) : (S.image (cell h)).card ≤ 9 := by
  classical
  let c := cell h x
  have hsub : S.image (cell h) ⊆
      Finset.Icc (c.1 - 1) (c.1 + 1) ×ˢ Finset.Icc (c.2 - 1) (c.2 + 1) := by
    intro d hd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
    have h0 := floor_div_close hh ((abs_coord0_le_dist y x).trans (hS y hy))
    have h1 := floor_div_close hh ((abs_coord1_le_dist y x).trans (hS y hy))
    simp only [Finset.mem_product, Finset.mem_Icc, cell, c]
    exact ⟨⟨h0.1, h0.2⟩, ⟨h1.1, h1.2⟩⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at this
  have e1 : (c.1 + 1 + 1 - (c.1 - 1)).toNat = 3 := by omega
  have e2 : (c.2 + 1 + 1 - (c.2 - 1)).toNat = 3 := by omega
  rw [e1, e2] at this
  simpa using this

end Submission.Lib.BR3TwoSided.Cells
