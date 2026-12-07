/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/CanonicalRealization.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.CanonicalCells
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Fragmentation

/-!
# Realizing canonical cells in the bounded incidence chart

The normalizing factors leave slopes and intercepts in the unit box. The
incident width after the chart change is `3R/4`, and one modulo-four color
of canonical cells gives separated line parameters at that width.
-/

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open Submission.Lib.BR3Incidence (Plane residual plane_dist_le)

/-- Sixteen colors for the canonical grid. -/
def canonicalColor (c : ℤ × ℤ) : Fin 16 :=
  ⟨(c.1 % 4).toNat * 4 + (c.2 % 4).toNat, by
    have h1 := Int.emod_nonneg c.1 (by norm_num : (4 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos c.1 (by norm_num : (0 : ℤ) < 4)
    have h3 := Int.emod_nonneg c.2 (by norm_num : (4 : ℤ) ≠ 0)
    have h4 := Int.emod_lt_of_pos c.2 (by norm_num : (0 : ℤ) < 4)
    omega⟩

/-- The bounded line chart of a canonical cell. -/
noncomputable def canonicalLine (R : ℝ) (c : ℤ × ℤ) : Plane :=
  !₂[R * c.1 / 2, R * c.2 / 4]

/-- The matching chart of a point in the spatial cell. -/
noncomputable def localPoint (r : ℝ) (q x : Plane) : Plane :=
  !₂[(x 0 - q 0) / (2 * r), (x 1 - q 1) / (4 * r)]

/-- Inverse affine chart for line parameters. -/
noncomputable def sourceLine (r : ℝ) (q z : Plane) : Plane :=
  !₂[2 * z 0, 4 * r * z 1 - 2 * z 0 * q 0 + q 1]

theorem canonicalColor_eq {c d : ℤ × ℤ} (h : canonicalColor c = canonicalColor d) :
    c.1 % 4 = d.1 % 4 ∧ c.2 % 4 = d.2 % 4 := by
  have he := congrArg Fin.val h
  change (c.1 % 4).toNat * 4 + (c.2 % 4).toNat =
    (d.1 % 4).toNat * 4 + (d.2 % 4).toNat at he
  have h1 := Int.emod_nonneg c.1 (by norm_num : (4 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos c.1 (by norm_num : (0 : ℤ) < 4)
  have h3 := Int.emod_nonneg c.2 (by norm_num : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos c.2 (by norm_num : (0 : ℤ) < 4)
  have h5 := Int.emod_nonneg d.1 (by norm_num : (4 : ℤ) ≠ 0)
  have h6 := Int.emod_lt_of_pos d.1 (by norm_num : (0 : ℤ) < 4)
  have h7 := Int.emod_nonneg d.2 (by norm_num : (4 : ℤ) ≠ 0)
  have h8 := Int.emod_lt_of_pos d.2 (by norm_num : (0 : ℤ) < 4)
  omega

theorem canonicalLine_injective {R : ℝ} (hR : R ≠ 0) :
    Function.Injective (canonicalLine R) := by
  intro c d h
  have h0 := congrArg (fun l : Plane => l 0) h
  have h1 := congrArg (fun l : Plane => l 1) h
  simp only [canonicalLine, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have h0' : R * (c.1 : ℝ) = R * (d.1 : ℝ) := by linarith
  have h1' : R * (c.2 : ℝ) = R * (d.2 : ℝ) := by linarith
  apply Prod.ext
  · exact_mod_cast mul_left_cancel₀ hR h0'
  · exact_mod_cast mul_left_cancel₀ hR h1'

/-- One canonical color is separated at scale `R`, hence at `3R/4`. -/
theorem canonicalLine_separated {R : ℝ} (hR : 0 < R) {c d : ℤ × ℤ}
    (hne : c ≠ d) (hcolor : canonicalColor c = canonicalColor d) :
    R ≤ dist (canonicalLine R c) (canonicalLine R d) := by
  have hmod := canonicalColor_eq hcolor
  have hne' : c.1 ≠ d.1 ∨ c.2 ≠ d.2 := by
    by_contra hn
    push Not at hn
    exact hne (Prod.ext hn.1 hn.2)
  rcases hne' with hn | hn
  · have hgap : (4 : ℤ) ≤ |c.1 - d.1| := by
      rcases lt_or_gt_of_ne hn with hh | hh
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have hgap' : (4 : ℝ) ≤ |(c.1 : ℝ) - d.1| := by exact_mod_cast hgap
    have hdist := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_coord0_le_dist
      (canonicalLine R c) (canonicalLine R d)
    have he : |canonicalLine R c 0 - canonicalLine R d 0| =
        R / 2 * |(c.1 : ℝ) - d.1| := by
      simp only [canonicalLine, Matrix.cons_val_zero]
      rw [show R * (c.1 : ℝ) / 2 - R * (d.1 : ℝ) / 2 =
        (R / 2) * ((c.1 : ℝ) - d.1) by ring, abs_mul,
        abs_of_pos (by positivity : 0 < R / 2)]
    rw [he] at hdist
    nlinarith
  · have hgap : (4 : ℤ) ≤ |c.2 - d.2| := by
      rcases lt_or_gt_of_ne hn with hh | hh
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have hgap' : (4 : ℝ) ≤ |(c.2 : ℝ) - d.2| := by exact_mod_cast hgap
    have hdist := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_coord1_le_dist
      (canonicalLine R c) (canonicalLine R d)
    have he : |canonicalLine R c 1 - canonicalLine R d 1| =
        R / 4 * |(c.2 : ℝ) - d.2| := by
      simp only [canonicalLine, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show R * (c.2 : ℝ) / 4 - R * (d.2 : ℝ) / 4 =
        (R / 4) * ((c.2 : ℝ) - d.2) by ring, abs_mul,
        abs_of_pos (by positivity : 0 < R / 4)]
    rw [he] at hdist
    nlinarith

/-- Quantization errors in the two canonical coordinates. -/
theorem canonical_coordinate_errors {δ R r : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hscale : R * r = δ) (q l : Plane) :
    |l 0 - 2 * canonicalLine R (canonicalCell δ R q l) 0| ≤ R ∧
      |localIntercept q l - 4 * r * canonicalLine R (canonicalCell δ R q l) 1| ≤ δ := by
  have h0 := Submission.Obl.br3_heavy_transverse_projection_grid.floorGrid_error hR (l 0)
  have h1 := Submission.Obl.br3_heavy_transverse_projection_grid.floorGrid_error hδ
    (localIntercept q l)
  simp only [Submission.Obl.br3_heavy_transverse_projection_grid.floorGrid] at h0 h1
  have ha : 2 * canonicalLine R (canonicalCell δ R q l) 0 = R * ⌊l 0 / R⌋ := by
    simp only [canonicalLine, canonicalCell, Matrix.cons_val_zero]
    ring
  have hb : 4 * r * canonicalLine R (canonicalCell δ R q l) 1 =
      δ * ⌊localIntercept q l / δ⌋ := by
    simp only [canonicalLine, canonicalCell, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← hscale]
    ring
  exact ⟨by rw [ha]; exact h0, by rw [hb]; exact h1⟩

/-- The local spatial box remains in the unit box. -/
theorem localPoint_bound {r : ℝ} (hr : 0 < r) {q x : Plane}
    (hx0 : |x 0 - q 0| ≤ r) (hx1 : |x 1 - q 1| ≤ r) :
    |localPoint r q x 0| ≤ 1 / 2 ∧ |localPoint r q x 1| ≤ 1 / 4 := by
  simp only [localPoint, Matrix.cons_val_zero, Matrix.cons_val_one, abs_div,
    abs_of_pos (by positivity : 0 < 2 * r), abs_of_pos (by positivity : 0 < 4 * r)]
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 2 * r)).mpr; nlinarith
  · apply (div_le_iff₀ (by positivity : 0 < 4 * r)).mpr; nlinarith

/-- Canonical representatives of incident lines remain bounded. -/
theorem canonicalLine_bound {δ R r : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hR1 : R ≤ 1) (hr : 0 < r) (hscale : R * r = δ) {q x l : Plane}
    (hx0 : |x 0 - q 0| ≤ r) (hx1 : |x 1 - q 1| ≤ r)
    (ha : |l 0| ≤ 1) (hi : |residual x l| ≤ δ) :
    |canonicalLine R (canonicalCell δ R q l) 0| ≤ 1 ∧
      |canonicalLine R (canonicalCell δ R q l) 1| ≤ 1 := by
  have herr := canonical_coordinate_errors hδ hR hscale q l
  have hI : |localIntercept q l| ≤ 2 * r + δ := by
    have hid : localIntercept q l = (x 1 - q 1) + l 0 * (q 0 - x 0) - residual x l := by
      simp only [localIntercept, Submission.Lib.BR3Incidence.residual]; ring
    rw [hid]
    calc
      _ ≤ |x 1 - q 1| + |l 0 * (q 0 - x 0)| + |residual x l| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ r + 1 * r + δ := by
        apply add_le_add (add_le_add hx1 ?_) hi
        rw [abs_mul, abs_sub_comm (q 0) (x 0)]
        exact mul_le_mul ha hx0 (abs_nonneg _) zero_le_one
      _ = _ := by ring
  have hδr : δ ≤ r := by nlinarith
  constructor
  · have hh := abs_sub (l 0) (l 0 - 2 * canonicalLine R (canonicalCell δ R q l) 0)
    rw [show l 0 - (l 0 - 2 * canonicalLine R (canonicalCell δ R q l) 0) =
      2 * canonicalLine R (canonicalCell δ R q l) 0 by ring, abs_mul] at hh
    norm_num at hh
    linarith [herr.1]
  · have hh := abs_sub (localIntercept q l)
      (localIntercept q l - 4 * r * canonicalLine R (canonicalCell δ R q l) 1)
    rw [show localIntercept q l -
      (localIntercept q l - 4 * r * canonicalLine R (canonicalCell δ R q l) 1) =
      4 * r * canonicalLine R (canonicalCell δ R q l) 1 by ring,
      abs_mul, abs_of_pos (by positivity : 0 < 4 * r)] at hh
    nlinarith [herr.2]

/-- Incidence in the canonical chart has width at most `3R/4`. -/
theorem canonicalLine_incident {δ R r : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hr : 0 < r) (hscale : R * r = δ) {q x l : Plane}
    (hx0 : |x 0 - q 0| ≤ r) (hi : |residual x l| ≤ δ) :
    |residual (localPoint r q x) (canonicalLine R (canonicalCell δ R q l))| ≤ 3 * R / 4 := by
  have herr := canonical_coordinate_errors hδ hR hscale q l
  let L := canonicalLine R (canonicalCell δ R q l)
  have hid : residual (localPoint r q x) L =
      (residual x l + (l 0 - 2 * L 0) * (x 0 - q 0) +
        (localIntercept q l - 4 * r * L 1)) / (4 * r) := by
    simp only [Submission.Lib.BR3Incidence.residual, localPoint, localIntercept,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; ring
  change |residual (localPoint r q x) L| ≤ _
  rw [hid, abs_div, abs_of_pos (by positivity : 0 < 4 * r)]
  apply (div_le_iff₀ (by positivity : 0 < 4 * r)).mpr
  have hnum : |residual x l + (l 0 - 2 * L 0) * (x 0 - q 0) +
      (localIntercept q l - 4 * r * L 1)| ≤ 3 * δ := by
    calc
      _ ≤ |residual x l| + |(l 0 - 2 * L 0) * (x 0 - q 0)| +
          |localIntercept q l - 4 * r * L 1| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ δ + R * r + δ := by
        apply add_le_add (add_le_add hi ?_) herr.2
        rw [abs_mul]
        exact mul_le_mul herr.1 hx0 (abs_nonneg _) hR.le
      _ = _ := by rw [hscale]; ring
  nlinarith

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
