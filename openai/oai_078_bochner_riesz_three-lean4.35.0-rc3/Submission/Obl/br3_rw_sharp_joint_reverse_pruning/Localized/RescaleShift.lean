/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/Localized/RescaleShift.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Mathlib
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized.Rescale

/-!
# Sheared point-cell charts

To use bin grids shifted by `(a, b)` in the rescaled line parameters, lines are translated
by `-(a, b)` and points sheared by `p ↦ (p₀, p₁ - a p₀ - b)`. This preserves the incidence
residual exactly. The standard grid cells of the translated lines are the shifted bins of
the original rescaled lines.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized

open Submission.Lib.BR3Incidence (Plane plane_dist_sq plane_dist_le)

/-- Sheared rescaled point. -/
noncomputable def ptMapS (z : Plane) (w a b : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 ![ptMap z w x 0, ptMap z w x 1 - a * ptMap z w x 0 - b]

/-- Translated rescaled line. -/
noncomputable def lnMapS (z : Plane) (w a b : ℝ) (l : Plane) : Plane :=
  WithLp.toLp 2 ![lnMap z w l 0 - a, lnMap z w l 1 - b]

@[simp] theorem ptMapS_zero (z : Plane) (w a b : ℝ) (x : Plane) :
    ptMapS z w a b x 0 = ptMap z w x 0 := by simp [ptMapS]

@[simp] theorem ptMapS_one (z : Plane) (w a b : ℝ) (x : Plane) :
    ptMapS z w a b x 1 = ptMap z w x 1 - a * ptMap z w x 0 - b := by simp [ptMapS]

@[simp] theorem lnMapS_zero (z : Plane) (w a b : ℝ) (l : Plane) :
    lnMapS z w a b l 0 = lnMap z w l 0 - a := by simp [lnMapS]

@[simp] theorem lnMapS_one (z : Plane) (w a b : ℝ) (l : Plane) :
    lnMapS z w a b l 1 = lnMap z w l 1 - b := by simp [lnMapS]

theorem residual_mapS {z : Plane} {w : ℝ} (a b : ℝ) (hw : 0 < w) (x l : Plane) :
    ptMapS z w a b x 1 - lnMapS z w a b l 0 * ptMapS z w a b x 0 - lnMapS z w a b l 1 =
      (x 1 - l 0 * x 0 - l 1) / (2 * w) := by
  simp only [ptMapS_zero, ptMapS_one, lnMapS_zero, lnMapS_one]
  rw [← residual_map hw x l]
  ring

theorem abs_residual_mapS {z : Plane} {w ρ : ℝ} (a b : ℝ) (hw : 0 < w) {x l : Plane}
    (hinc : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |ptMapS z w a b x 1 - lnMapS z w a b l 0 * ptMapS z w a b x 0 - lnMapS z w a b l 1| ≤
      ρ / (2 * w) := by
  rw [residual_mapS a b hw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * w)]
  exact div_le_div_of_nonneg_right hinc (by positivity)

theorem lnMapS_injective {z : Plane} {w : ℝ} (a b : ℝ) (hw : 0 < w) :
    Function.Injective (lnMapS z w a b) := by
  intro l l' h
  apply lnMap_injective hw
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  simp only [lnMapS_zero, lnMapS_one] at h0 h1
  apply plane_ext <;> linarith

theorem ptMapS_injective {z : Plane} {w : ℝ} (a b : ℝ) (hw : 0 < w) :
    Function.Injective (ptMapS z w a b) := by
  intro x y h
  apply ptMap_injective hw
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  simp only [ptMapS_zero, ptMapS_one] at h0 h1
  apply plane_ext
  · exact h0
  · rw [h0] at h1; linarith

/-- Translation does not change line distances. -/
theorem dist_lnMapS (z : Plane) (w a b : ℝ) (l l' : Plane) :
    dist (lnMapS z w a b l) (lnMapS z w a b l') = dist (lnMap z w l) (lnMap z w l') := by
  have h1 := plane_dist_sq (lnMapS z w a b l) (lnMapS z w a b l')
  have h2 := plane_dist_sq (lnMap z w l) (lnMap z w l')
  simp only [lnMapS_zero, lnMapS_one] at h1
  have e : dist (lnMapS z w a b l) (lnMapS z w a b l') ^ 2 = dist (lnMap z w l) (lnMap z w l') ^ 2 := by
    rw [h1, h2]; ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp e

/-- The shear distorts point distances by at most `3` when `|a| ≤ 1`. -/
theorem dist_ptMapS_le {z : Plane} {w a b : ℝ} (ha : |a| ≤ 1) (x y : Plane) :
    dist (ptMapS z w a b x) (ptMapS z w a b y) ≤ 3 * dist (ptMap z w x) (ptMap z w y) := by
  have hd := plane_dist_le (ptMapS z w a b x) (ptMapS z w a b y)
  simp only [ptMapS_zero, ptMapS_one] at hd
  have h0 := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_coord0_le_dist
    (ptMap z w x) (ptMap z w y)
  have h1 := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_coord1_le_dist
    (ptMap z w x) (ptMap z w y)
  have e : ptMap z w x 1 - a * ptMap z w x 0 - b - (ptMap z w y 1 - a * ptMap z w y 0 - b) =
      (ptMap z w x 1 - ptMap z w y 1) - a * (ptMap z w x 0 - ptMap z w y 0) := by ring
  rw [e] at hd
  have hprod : |a * (ptMap z w x 0 - ptMap z w y 0)| ≤ dist (ptMap z w x) (ptMap z w y) := by
    rw [abs_mul]
    calc |a| * |ptMap z w x 0 - ptMap z w y 0| ≤ 1 * dist (ptMap z w x) (ptMap z w y) :=
          mul_le_mul ha h0 (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have := abs_sub (ptMap z w x 1 - ptMap z w y 1) (a * (ptMap z w x 0 - ptMap z w y 0))
  linarith

theorem dist_ptMapS_ge {z : Plane} {w a b : ℝ} (ha : |a| ≤ 1) (x y : Plane) :
    dist (ptMap z w x) (ptMap z w y) ≤ 3 * dist (ptMapS z w a b x) (ptMapS z w a b y) := by
  -- the inverse shear has the same form with `-a`
  have hd := plane_dist_le (ptMap z w x) (ptMap z w y)
  have h0 := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_coord0_le_dist
    (ptMapS z w a b x) (ptMapS z w a b y)
  have h1 := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_coord1_le_dist
    (ptMapS z w a b x) (ptMapS z w a b y)
  simp only [ptMapS_zero, ptMapS_one] at h0 h1
  have e : ptMap z w x 1 - ptMap z w y 1 =
      (ptMap z w x 1 - a * ptMap z w x 0 - b - (ptMap z w y 1 - a * ptMap z w y 0 - b)) +
        a * (ptMap z w x 0 - ptMap z w y 0) := by ring
  have hprod : |a * (ptMap z w x 0 - ptMap z w y 0)| ≤
      dist (ptMapS z w a b x) (ptMapS z w a b y) := by
    rw [abs_mul]
    calc |a| * |ptMap z w x 0 - ptMap z w y 0| ≤ 1 * dist (ptMapS z w a b x) (ptMapS z w a b y) :=
          mul_le_mul ha h0 (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have h1' : |ptMap z w x 1 - ptMap z w y 1| ≤
      dist (ptMapS z w a b x) (ptMapS z w a b y) + dist (ptMapS z w a b x) (ptMapS z w a b y) := by
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add h1 hprod)
  linarith

/-- A point of the cell lands in the box after the shear, for small shifts. -/
theorem ptMapS_box {z x : Plane} {w a b : ℝ} (hw : 0 < w) (ha : |a| ≤ 1 / 4) (hb : |b| ≤ 1 / 4)
    (hx : |x 0 - z 0| ≤ w / 2 ∧ |x 1 - z 1| ≤ w / 2) :
    |ptMapS z w a b x 0| ≤ 1 ∧ |ptMapS z w a b x 1| ≤ 1 := by
  have hb0 := ptMap_box (z := z) hw hx
  simp only [ptMapS_zero, ptMapS_one]
  have h0 : |ptMap z w x 0| ≤ 1 / 2 := by
    simp only [ptMap_zero, abs_div, abs_of_pos hw]
    rw [div_le_iff₀ hw]; linarith [hx.1]
  have h1 : |ptMap z w x 1| ≤ 1 / 4 := by
    simp only [ptMap_one, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * w)]
    rw [div_le_iff₀ (by positivity)]; linarith [hx.2]
  refine ⟨by linarith, ?_⟩
  have hprod : |a * ptMap z w x 0| ≤ 1 / 8 := by
    rw [abs_mul]
    calc |a| * |ptMap z w x 0| ≤ (1 / 4) * (1 / 2) := mul_le_mul ha h0 (abs_nonneg _) (by norm_num)
      _ = 1 / 8 := by norm_num
  have := abs_sub (ptMap z w x 1 - a * ptMap z w x 0) b
  have := abs_sub (ptMap z w x 1) (a * ptMap z w x 0)
  linarith

/-- A line incident to a point of the cell lands in the box after translation. -/
theorem lnMapS_box {z x l : Plane} {w ρ a b : ℝ} (hw : 0 < w) (hρw : ρ ≤ w / 2)
    (ha : |a| ≤ 1 / 4) (hb : |b| ≤ 1 / 4)
    (hx : |x 0 - z 0| ≤ w / 2 ∧ |x 1 - z 1| ≤ w / 2) (hl : |l 0| ≤ 1)
    (hinc : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |lnMapS z w a b l 0| ≤ 1 ∧ |lnMapS z w a b l 1| ≤ 1 := by
  simp only [lnMapS_zero, lnMapS_one, lnMap_zero, lnMap_one]
  constructor
  · have : |l 0 / 2| ≤ 1 / 2 := by rw [abs_div]; norm_num; linarith
    have := abs_sub (l 0 / 2) a
    linarith
  · have hw2 : 0 < 2 * w := by positivity
    have e : l 1 + l 0 * z 0 - z 1 =
        (x 1 - z 1) - l 0 * (x 0 - z 0) - (x 1 - l 0 * x 0 - l 1) := by ring
    have hprod : |l 0 * (x 0 - z 0)| ≤ w / 2 := by
      rw [abs_mul]
      calc |l 0| * |x 0 - z 0| ≤ 1 * (w / 2) :=
            mul_le_mul hl hx.1 (abs_nonneg _) (by norm_num)
        _ = w / 2 := one_mul _
    have hnum : |l 1 + l 0 * z 0 - z 1| ≤ 3 * w / 2 := by
      rw [e]
      have := abs_sub (x 1 - z 1 - l 0 * (x 0 - z 0)) (x 1 - l 0 * x 0 - l 1)
      have := abs_sub (x 1 - z 1) (l 0 * (x 0 - z 0))
      linarith [hx.2]
    have hq : |(l 1 + l 0 * z 0 - z 1) / (2 * w)| ≤ 3 / 4 := by
      rw [abs_div, abs_of_pos hw2, div_le_iff₀ hw2]; linarith
    have := abs_sub ((l 1 + l 0 * z 0 - z 1) / (2 * w)) b
    linarith

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized
