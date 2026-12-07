/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/PointChart.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.CanonicalRealization

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open Submission.Lib.BR3Incidence (Plane Nonconcentrated plane_dist_le)

/-- Inverse chart for the rescaled point coordinates. -/
noncomputable def sourcePoint (r : ℝ) (q y : Plane) : Plane :=
  !₂[2 * r * y 0 + q 0, 4 * r * y 1 + q 1]

theorem sourcePoint_localPoint {r : ℝ} (hr : r ≠ 0) (q x : Plane) :
    sourcePoint r q (localPoint r q x) = x := by
  ext i
  fin_cases i <;> simp [sourcePoint, localPoint] <;> field_simp <;> ring

theorem localPoint_sourcePoint {r : ℝ} (hr : r ≠ 0) (q y : Plane) :
    localPoint r q (sourcePoint r q y) = y := by
  ext i
  fin_cases i <;> simp [sourcePoint, localPoint, hr]

theorem localPoint_injective {r : ℝ} (hr : r ≠ 0) (q : Plane) :
    Function.Injective (localPoint r q) := by
  intro x y hxy
  have h := congrArg (sourcePoint r q) hxy
  simpa only [sourcePoint_localPoint hr] using h

/-- A fixed metric comparison for the point chart. -/
theorem sourcePoint_dist_le {r : ℝ} (hr : 0 ≤ r) (q y z : Plane) :
    dist (sourcePoint r q y) (sourcePoint r q z) ≤ 6 * r * dist y z := by
  have h0 := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_coord0_le_dist y z
  have h1 := Submission.Obl.br3_rw_critical_endpoint.Boot.abs_coord1_le_dist y z
  have hc0 : |sourcePoint r q y 0 - sourcePoint r q z 0| = 2 * r * |y 0 - z 0| := by
    simp only [sourcePoint, Matrix.cons_val_zero]
    rw [show (2 * r * y 0 + q 0) - (2 * r * z 0 + q 0) =
      2 * r * (y 0 - z 0) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * r)]
  have hc1 : |sourcePoint r q y 1 - sourcePoint r q z 1| = 4 * r * |y 1 - z 1| := by
    simp only [sourcePoint, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (4 * r * y 1 + q 1) - (4 * r * z 1 + q 1) =
      4 * r * (y 1 - z 1) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * r)]
  calc
    _ ≤ |sourcePoint r q y 0 - sourcePoint r q z 0| +
        |sourcePoint r q y 1 - sourcePoint r q z 1| := plane_dist_le _ _
    _ = 2 * r * |y 0 - z 0| + 4 * r * |y 1 - z 1| := by rw [hc0, hc1]
    _ ≤ 2 * r * dist y z + 4 * r * dist y z :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (by positivity))
        (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = _ := by ring

/-- Fixed separation thinning before rescaling suffices for the chart's
incident width. -/
theorem localPoint_separated {δ R r : ℝ} (hr : 0 < r)
    (hscale : R * r = δ) {q x y : Plane} (hsep : 6 * δ ≤ dist x y) :
    R ≤ dist (localPoint r q x) (localPoint r q y) := by
  have h := sourcePoint_dist_le hr.le q (localPoint r q x) (localPoint r q y)
  rw [sourcePoint_localPoint hr.ne', sourcePoint_localPoint hr.ne'] at h
  nlinarith

/-- Point ball counts transport with their exact scaling cost. A source
population restricted to a cell must supply its own normalized constant. -/
theorem localPoint_nonconcentrated {δ R r d C : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hr : 0 < r) (hscale : R * r = δ)
    (hd : 0 ≤ d) (hC : 1 ≤ C) (P : Finset Plane) (q : Plane)
    (hP : Nonconcentrated δ d C P) :
    Nonconcentrated (3 * R / 4) d (C * (6 * r) ^ d) (P.image (localPoint r q)) := by
  classical
  intro z u hu hu1
  have hu0 : 0 < u := (by positivity : 0 < 3 * R / 4).trans_le hu
  have hδu : δ ≤ 6 * r * u := by nlinarith
  have hsub : P.filter (fun x => dist (localPoint r q x) z ≤ u) ⊆
      P.filter (fun x => dist x (sourcePoint r q z) ≤ 6 * r * u) := by
    intro x hx
    obtain ⟨hxP, hxz⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxP, ?_⟩
    have h := sourcePoint_dist_le hr.le q (localPoint r q x) z
    rw [sourcePoint_localPoint hr.ne'] at h
    exact h.trans (mul_le_mul_of_nonneg_left hxz (by positivity))
  rw [Finset.filter_image,
    Finset.card_image_of_injective _ (localPoint_injective hr.ne' q),
    Finset.card_image_of_injective _ (localPoint_injective hr.ne' q)]
  calc
    _ ≤ ((P.filter (fun x => dist x (sourcePoint r q z) ≤ 6 * r * u)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ C * (6 * r * u) ^ d * P.card := hP.count_le hC hd _ _ hδu
    _ = C * (6 * r) ^ d * u ^ d * P.card := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 6 * r) hu0.le]
      ring

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
