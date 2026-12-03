/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/Localized/Rescale.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Mathlib
import Submission.Lib.BR3Incidence
import Submission.Obl.br3_rw_critical_endpoint.Cells

/-!
# Rescaling a point cell

The square cell of side `w` centred at `z` is sent to `[-1/2,1/2] × [-1/4,1/4]` by
`ptMap z w x = ((x₀ - z₀)/w, (x₁ - z₁)/(2w))`, and a line `l` (the graph
`y = l₀ x + l₁`) to `lnMap z w l = (l₀/2, (l₁ + l₀ z₀ - z₁)/(2w))`.
The incidence residual `x₁ - l₀ x₀ - l₁` is divided by `2w`, distances between
points are divided by a factor between `w` and `2w`, and a ball of radius `r` of
rescaled lines comes from a set of original lines of diameter at most `13 r`.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized

open Submission.Lib.BR3Incidence (Plane plane_dist_sq plane_dist_le)

/-- The rescaled point. -/
noncomputable def ptMap (z : Plane) (w : ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 ![(x 0 - z 0) / w, (x 1 - z 1) / (2 * w)]

/-- The rescaled line. -/
noncomputable def lnMap (z : Plane) (w : ℝ) (l : Plane) : Plane :=
  WithLp.toLp 2 ![l 0 / 2, (l 1 + l 0 * z 0 - z 1) / (2 * w)]

/-- The inverse of `ptMap`. -/
noncomputable def ptInv (z : Plane) (w : ℝ) (p : Plane) : Plane :=
  WithLp.toLp 2 ![z 0 + w * p 0, z 1 + 2 * w * p 1]

@[simp] theorem ptMap_zero (z : Plane) (w : ℝ) (x : Plane) :
    ptMap z w x 0 = (x 0 - z 0) / w := by
  simp [ptMap]

@[simp] theorem ptMap_one (z : Plane) (w : ℝ) (x : Plane) :
    ptMap z w x 1 = (x 1 - z 1) / (2 * w) := by
  simp [ptMap]

@[simp] theorem lnMap_zero (z : Plane) (w : ℝ) (l : Plane) :
    lnMap z w l 0 = l 0 / 2 := by
  simp [lnMap]

@[simp] theorem lnMap_one (z : Plane) (w : ℝ) (l : Plane) :
    lnMap z w l 1 = (l 1 + l 0 * z 0 - z 1) / (2 * w) := by
  simp [lnMap]

@[simp] theorem ptInv_zero (z : Plane) (w : ℝ) (p : Plane) :
    ptInv z w p 0 = z 0 + w * p 0 := by
  simp [ptInv]

@[simp] theorem ptInv_one (z : Plane) (w : ℝ) (p : Plane) :
    ptInv z w p 1 = z 1 + 2 * w * p 1 := by
  simp [ptInv]

theorem plane_ext {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem ptInv_ptMap {z : Plane} {w : ℝ} (hw : 0 < w) (x : Plane) :
    ptInv z w (ptMap z w x) = x := by
  apply plane_ext
  · simp only [ptInv_zero, ptMap_zero]; field_simp; ring
  · simp only [ptInv_one, ptMap_one]; field_simp; ring

theorem ptMap_injective {z : Plane} {w : ℝ} (hw : 0 < w) :
    Function.Injective (ptMap z w) := by
  intro x y hxy
  have h := congrArg (ptInv z w) hxy
  rwa [ptInv_ptMap hw, ptInv_ptMap hw] at h

theorem lnMap_injective {z : Plane} {w : ℝ} (hw : 0 < w) :
    Function.Injective (lnMap z w) := by
  intro l l' hll
  have h0 := congrArg (fun p : Plane => p 0) hll
  have h1 := congrArg (fun p : Plane => p 1) hll
  simp only [lnMap_zero, lnMap_one] at h0 h1
  have e0 : l 0 = l' 0 := by linarith
  have hw2 : (2 * w) ≠ 0 := by positivity
  have e1 : l 1 + l 0 * z 0 - z 1 = l' 1 + l' 0 * z 0 - z 1 := by
    field_simp at h1; linarith
  apply plane_ext e0
  rw [e0] at e1
  linarith

/-- The incidence residual is divided by `2 w`. -/
theorem residual_map {z : Plane} {w : ℝ} (hw : 0 < w) (x l : Plane) :
    ptMap z w x 1 - lnMap z w l 0 * ptMap z w x 0 - lnMap z w l 1 =
      (x 1 - l 0 * x 0 - l 1) / (2 * w) := by
  simp only [ptMap_zero, ptMap_one, lnMap_zero, lnMap_one]
  field_simp
  ring

theorem abs_residual_map {z : Plane} {w ρ : ℝ} (hw : 0 < w) {x l : Plane}
    (hinc : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |ptMap z w x 1 - lnMap z w l 0 * ptMap z w x 0 - lnMap z w l 1| ≤ ρ / (2 * w) := by
  rw [residual_map hw, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * w)]
  exact div_le_div_of_nonneg_right hinc (by positivity)

/-- Rescaled points are at least `dist / (2 w)` apart. -/
theorem dist_ptMap_ge {z : Plane} {w : ℝ} (hw : 0 < w) (x y : Plane) :
    dist x y / (2 * w) ≤ dist (ptMap z w x) (ptMap z w y) := by
  have h1 := plane_dist_sq x y
  have h2 := plane_dist_sq (ptMap z w x) (ptMap z w y)
  simp only [ptMap_zero, ptMap_one] at h2
  have hw2 : 0 < 2 * w := by positivity
  have hsq : (dist x y / (2 * w)) ^ 2 ≤ dist (ptMap z w x) (ptMap z w y) ^ 2 := by
    rw [h2, div_pow, h1]
    have e0 : ((x 0 - z 0) / w - (y 0 - z 0) / w) = (x 0 - y 0) / w := by ring
    have e1 : ((x 1 - z 1) / (2 * w) - (y 1 - z 1) / (2 * w)) = (x 1 - y 1) / (2 * w) := by
      ring
    rw [e0, e1, div_pow, div_pow]
    have hA : (x 0 - y 0) ^ 2 / (2 * w) ^ 2 ≤ (x 0 - y 0) ^ 2 / w ^ 2 := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      nlinarith
    calc ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / (2 * w) ^ 2 =
        (x 0 - y 0) ^ 2 / (2 * w) ^ 2 + (x 1 - y 1) ^ 2 / (2 * w) ^ 2 := by ring
      _ ≤ (x 0 - y 0) ^ 2 / w ^ 2 + (x 1 - y 1) ^ 2 / (2 * w) ^ 2 := by linarith
  have ha : 0 ≤ dist x y / (2 * w) := by positivity
  have hb : 0 ≤ dist (ptMap z w x) (ptMap z w y) := dist_nonneg
  nlinarith

/-- Original points are at most `2 w` times their rescaled distance apart. -/
theorem dist_le_of_ptMap {z : Plane} {w : ℝ} (hw : 0 < w) (x y : Plane) :
    dist x y ≤ 2 * w * dist (ptMap z w x) (ptMap z w y) := by
  have h := dist_ptMap_ge (z := z) hw x y
  have hw2 : 0 < 2 * w := by positivity
  rw [div_le_iff₀ hw2] at h
  linarith

theorem dist_ptInv_le {z : Plane} {w : ℝ} (hw : 0 < w) (x p : Plane) :
    dist x (ptInv z w p) ≤ 2 * w * dist (ptMap z w x) p := by
  have h := dist_le_of_ptMap (z := z) hw x (ptInv z w p)
  have hp : ptMap z w (ptInv z w p) = p := by
    apply plane_ext
    · simp only [ptMap_zero, ptInv_zero]; field_simp; ring
    · simp only [ptMap_one, ptInv_one]; field_simp; ring
  rwa [hp] at h

/-- A point of the cell lands in the box. -/
theorem ptMap_box {z x : Plane} {w : ℝ} (hw : 0 < w)
    (hx : |x 0 - z 0| ≤ w / 2 ∧ |x 1 - z 1| ≤ w / 2) :
    |ptMap z w x 0| ≤ 1 ∧ |ptMap z w x 1| ≤ 1 := by
  simp only [ptMap_zero, ptMap_one, abs_div, abs_of_pos hw,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * w)]
  constructor
  · rw [div_le_one hw]; linarith [hx.1]
  · rw [div_le_one (by positivity)]; linarith [hx.2]

/-- A line incident to a point of the cell lands in the box. -/
theorem lnMap_box {z x l : Plane} {w ρ : ℝ} (hw : 0 < w) (hρw : ρ ≤ w)
    (hx : |x 0 - z 0| ≤ w / 2 ∧ |x 1 - z 1| ≤ w / 2) (hl : |l 0| ≤ 1)
    (hinc : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |lnMap z w l 0| ≤ 1 ∧ |lnMap z w l 1| ≤ 1 := by
  simp only [lnMap_zero, lnMap_one]
  constructor
  · rw [abs_div]; norm_num; linarith
  · have hw2 : 0 < 2 * w := by positivity
    rw [abs_div, abs_of_pos hw2, div_le_one hw2]
    have e : l 1 + l 0 * z 0 - z 1 =
        (x 1 - z 1) - l 0 * (x 0 - z 0) - (x 1 - l 0 * x 0 - l 1) := by ring
    rw [e]
    have hprod : |l 0 * (x 0 - z 0)| ≤ w / 2 := by
      rw [abs_mul]
      calc |l 0| * |x 0 - z 0| ≤ 1 * (w / 2) :=
            mul_le_mul hl hx.1 (abs_nonneg _) (by norm_num)
        _ = w / 2 := one_mul _
    calc |(x 1 - z 1) - l 0 * (x 0 - z 0) - (x 1 - l 0 * x 0 - l 1)| ≤
        |x 1 - z 1| + |l 0 * (x 0 - z 0)| + |x 1 - l 0 * x 0 - l 1| := by
          have := abs_sub (x 1 - z 1 - l 0 * (x 0 - z 0)) (x 1 - l 0 * x 0 - l 1)
          have := abs_sub (x 1 - z 1) (l 0 * (x 0 - z 0))
          linarith
      _ ≤ w / 2 + w / 2 + ρ := by linarith [hx.2]
      _ ≤ 2 * w := by linarith

/-- Rescaled lines in a ball of radius `r` come from original lines at mutual
distance at most `13 r`, provided `w ≤ 1/4` and `|z₀| ≤ 2`. -/
theorem dist_le_of_lnMap {z : Plane} {w r : ℝ} (hw : 0 < w) (hw4 : w ≤ 1 / 4)
    (hz : |z 0| ≤ 2) {l l' c : Plane}
    (hl : dist (lnMap z w l) c ≤ r) (hl' : dist (lnMap z w l') c ≤ r) :
    dist l l' ≤ 13 * r := by
  have hr : 0 ≤ r := dist_nonneg.trans hl
  have hd : dist (lnMap z w l) (lnMap z w l') ≤ 2 * r := by
    calc dist (lnMap z w l) (lnMap z w l') ≤
        dist (lnMap z w l) c + dist c (lnMap z w l') := dist_triangle _ _ _
      _ = dist (lnMap z w l) c + dist (lnMap z w l') c := by rw [dist_comm c]
      _ ≤ 2 * r := by linarith
  have h0 : |l 0 / 2 - l' 0 / 2| ≤ 2 * r := by
    have := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_coord0_le_dist
      (lnMap z w l) (lnMap z w l')
    simp only [lnMap_zero] at this
    linarith
  have h1 : |(l 1 + l 0 * z 0 - z 1) / (2 * w) - (l' 1 + l' 0 * z 0 - z 1) / (2 * w)| ≤
      2 * r := by
    have := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_coord1_le_dist
      (lnMap z w l) (lnMap z w l')
    simp only [lnMap_one] at this
    linarith
  have hw2 : 0 < 2 * w := by positivity
  have h0' : |l 0 - l' 0| ≤ 4 * r := by
    have e : l 0 / 2 - l' 0 / 2 = (l 0 - l' 0) / 2 := by ring
    rw [e, abs_div] at h0
    norm_num at h0
    linarith
  have h1' : |(l 1 - l' 1) + (l 0 - l' 0) * z 0| ≤ 4 * w * r := by
    have e : (l 1 + l 0 * z 0 - z 1) / (2 * w) - (l' 1 + l' 0 * z 0 - z 1) / (2 * w) =
        ((l 1 - l' 1) + (l 0 - l' 0) * z 0) / (2 * w) := by ring
    rw [e, abs_div, abs_of_pos hw2, div_le_iff₀ hw2] at h1
    linarith
  have hprod : |(l 0 - l' 0) * z 0| ≤ 8 * r := by
    rw [abs_mul]
    calc |l 0 - l' 0| * |z 0| ≤ (4 * r) * 2 :=
          mul_le_mul h0' hz (abs_nonneg _) (by linarith)
      _ = 8 * r := by ring
  have h1'' : |l 1 - l' 1| ≤ 4 * w * r + 8 * r := by
    have := abs_sub ((l 1 - l' 1) + (l 0 - l' 0) * z 0) ((l 0 - l' 0) * z 0)
    have e : (l 1 - l' 1) + (l 0 - l' 0) * z 0 - (l 0 - l' 0) * z 0 = l 1 - l' 1 := by ring
    rw [e] at this
    linarith
  have hwr : 4 * w * r ≤ r := by nlinarith
  calc dist l l' ≤ |l 0 - l' 0| + |l 1 - l' 1| := plane_dist_le l l'
    _ ≤ 4 * r + (4 * w * r + 8 * r) := by linarith
    _ ≤ 13 * r := by linarith

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized
