-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/Concrete.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.Zoomed
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.ChartBound
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.WindowGeometry

/-!
# The concrete chart of a zoomed tube

Own code of session x0827. For a spatial cell of side `r₀` with origin `q₀` and a canonical
tag `t = (j₁, j₂)` at slope mesh `R` and local intercept mesh `δ₀ = R r₀`, the zoomed tube is
the set of lines `l` with `canonicalCell δ₀ R q₀ l = t`. Its base line `anchorOf q₀ t` has slope
`j₁ R` and local intercept `j₂ δ₀` at `q₀`. The chart maps are `zpt` (points, `Zoomed.lean`)
and `zln` (lines); the chart residual is the original residual divided by `4 δ₀`. Rounded to a
grid of mesh `σ ≥ ρ/(4 δ₀)`, chart points and chart lines lie in the unit box, are
`σ`-separated, and incident chart pairs have residual at most `8 σ`.
-/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (residual)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
  (roundGrid roundGrid_coordinate_close roundGrid_separated)

/-- The base line of a canonical tag: slope `j₁ R`, local intercept `j₂ δ₀` at `q₀`. -/
noncomputable def anchorOf (R δ₀ : ℝ) (q₀ : Plane) (t : ℤ × ℤ) : Plane :=
  WithLp.toLp 2 ![(t.1 : ℝ) * R, q₀ 1 + (t.2 : ℝ) * δ₀ - (t.1 : ℝ) * R * q₀ 0]

@[simp] theorem anchorOf_zero (R δ₀ : ℝ) (q₀ : Plane) (t : ℤ × ℤ) :
    anchorOf R δ₀ q₀ t 0 = (t.1 : ℝ) * R := rfl

@[simp] theorem anchorOf_one (R δ₀ : ℝ) (q₀ : Plane) (t : ℤ × ℤ) :
    anchorOf R δ₀ q₀ t 1 = q₀ 1 + (t.2 : ℝ) * δ₀ - (t.1 : ℝ) * R * q₀ 0 := rfl

/-- The chart line of the zoomed tube. -/
noncomputable def zln (R δ₀ : ℝ) (q₀ anchor l : Plane) : Plane :=
  WithLp.toLp 2 ![(l 0 - anchor 0) / R, ((l 1 - anchor 1) + (l 0 - anchor 0) * q₀ 0) / (4 * δ₀)]

@[simp] theorem zln_zero (R δ₀ : ℝ) (q₀ anchor l : Plane) :
    zln R δ₀ q₀ anchor l 0 = (l 0 - anchor 0) / R := rfl

@[simp] theorem zln_one (R δ₀ : ℝ) (q₀ anchor l : Plane) :
    zln R δ₀ q₀ anchor l 1 = ((l 1 - anchor 1) + (l 0 - anchor 0) * q₀ 0) / (4 * δ₀) := rfl

/-- The chart residual is the original residual divided by `4 δ₀`. -/
theorem zchart_residual {r₀ R δ₀ : ℝ} (hr : 0 < r₀) (hR : 0 < R) (hδ : δ₀ = R * r₀)
    (q₀ anchor x l : Plane) :
    zpt r₀ δ₀ q₀ anchor x 1 - zln R δ₀ q₀ anchor l 0 * zpt r₀ δ₀ q₀ anchor x 0 -
        zln R δ₀ q₀ anchor l 1 = residual x l / (4 * δ₀) := by
  subst hδ
  simp only [zpt_zero, zpt_one, zln_zero, zln_one, Submission.Lib.BR3Incidence.residual]
  field_simp
  ring

/-- The two coordinates of a line of the tag measured from its base line. -/
theorem tag_offsets {R δ₀ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ₀) {q₀ l : Plane} {t : ℤ × ℤ}
    (ht : canonicalCell δ₀ R q₀ l = t) :
    0 ≤ l 0 - anchorOf R δ₀ q₀ t 0 ∧ l 0 - anchorOf R δ₀ q₀ t 0 < R ∧
      0 ≤ (l 1 - anchorOf R δ₀ q₀ t 1) + (l 0 - anchorOf R δ₀ q₀ t 0) * q₀ 0 ∧
      (l 1 - anchorOf R δ₀ q₀ t 1) + (l 0 - anchorOf R δ₀ q₀ t 0) * q₀ 0 < δ₀ := by
  have h1 : ⌊l 0 / R⌋ = t.1 := congrArg Prod.fst ht
  have h2 : ⌊localIntercept q₀ l / δ₀⌋ = t.2 := congrArg Prod.snd ht
  have hl1 := Int.floor_le (l 0 / R)
  have hu1 := Int.lt_floor_add_one (l 0 / R)
  have hl2 := Int.floor_le (localIntercept q₀ l / δ₀)
  have hu2 := Int.lt_floor_add_one (localIntercept q₀ l / δ₀)
  rw [h1] at hl1 hu1
  rw [h2] at hl2 hu2
  have e1 : (t.1 : ℝ) * R ≤ l 0 := by
    have := mul_le_mul_of_nonneg_right hl1 hR.le
    rwa [div_mul_cancel₀ _ hR.ne'] at this
  have e2 : l 0 < ((t.1 : ℝ) + 1) * R := by
    have := mul_lt_mul_of_pos_right hu1 hR
    rwa [div_mul_cancel₀ _ hR.ne'] at this
  have e3 : (t.2 : ℝ) * δ₀ ≤ localIntercept q₀ l := by
    have := mul_le_mul_of_nonneg_right hl2 hδ0.le
    rwa [div_mul_cancel₀ _ hδ0.ne'] at this
  have e4 : localIntercept q₀ l < ((t.2 : ℝ) + 1) * δ₀ := by
    have := mul_lt_mul_of_pos_right hu2 hδ0
    rwa [div_mul_cancel₀ _ hδ0.ne'] at this
  have hid : (l 1 - anchorOf R δ₀ q₀ t 1) + (l 0 - anchorOf R δ₀ q₀ t 0) * q₀ 0 =
      localIntercept q₀ l - (t.2 : ℝ) * δ₀ := by
    simp only [anchorOf_zero, anchorOf_one, localIntercept]
    ring
  rw [hid, anchorOf_zero]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A line of the tag has its chart line in `[0,1) × [0,1/4)`. -/
theorem zln_mem_box {R δ₀ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ₀) {q₀ l : Plane} {t : ℤ × ℤ}
    (ht : canonicalCell δ₀ R q₀ l = t) :
    0 ≤ zln R δ₀ q₀ (anchorOf R δ₀ q₀ t) l 0 ∧ zln R δ₀ q₀ (anchorOf R δ₀ q₀ t) l 0 < 1 ∧
      0 ≤ zln R δ₀ q₀ (anchorOf R δ₀ q₀ t) l 1 ∧
      zln R δ₀ q₀ (anchorOf R δ₀ q₀ t) l 1 < 1 / 4 := by
  obtain ⟨a1, a2, a3, a4⟩ := tag_offsets hR hδ0 ht
  simp only [zln_zero, zln_one]
  refine ⟨div_nonneg a1 hR.le, (div_lt_one hR).mpr a2, div_nonneg a3 (by positivity), ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- A point of the cell incident to a line of the tag has its chart point in
`[-1/4,1/4] × [-3/4,3/4]`, as long as the incidence width is at most `δ₀`. -/
theorem zpt_mem_box {r₀ R δ₀ ρ : ℝ} (hr : 0 < r₀) (hR : 0 < R) (hδ : δ₀ = R * r₀)
    (hρ : ρ ≤ δ₀) {q₀ x l : Plane} {t : ℤ × ℤ}
    (ht : canonicalCell δ₀ R q₀ l = t) (hx : |x 0 - q₀ 0| ≤ r₀)
    (hinc : |residual x l| ≤ ρ) :
    |zpt r₀ δ₀ q₀ (anchorOf R δ₀ q₀ t) x 0| ≤ 1 / 4 ∧
      |zpt r₀ δ₀ q₀ (anchorOf R δ₀ q₀ t) x 1| ≤ 3 / 4 := by
  have hδ0 : 0 < δ₀ := by rw [hδ]; positivity
  obtain ⟨a1, a2, a3, a4⟩ := tag_offsets hR hδ0 ht
  set α := anchorOf R δ₀ q₀ t
  constructor
  · simp only [zpt_zero]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * r₀), div_le_iff₀ (by positivity)]
    linarith
  · simp only [zpt_one]
    have hid : residual x α = residual x l + (l 0 - α 0) * (x 0 - q₀ 0) +
        ((l 1 - α 1) + (l 0 - α 0) * q₀ 0) := by
      simp only [Submission.Lib.BR3Incidence.residual]; ring
    have hb1 : |(l 0 - α 0) * (x 0 - q₀ 0)| ≤ δ₀ := by
      rw [abs_mul, abs_of_nonneg a1, hδ]
      exact mul_le_mul a2.le hx (abs_nonneg _) hR.le
    have hb2 : |(l 1 - α 1) + (l 0 - α 0) * q₀ 0| ≤ δ₀ := by
      rw [abs_of_nonneg a3]; exact a4.le
    have hres : |residual x α| ≤ 3 * δ₀ := by
      rw [hid]
      calc _ ≤ |residual x l + (l 0 - α 0) * (x 0 - q₀ 0)| +
            |(l 1 - α 1) + (l 0 - α 0) * q₀ 0| := abs_add_le _ _
        _ ≤ (|residual x l| + |(l 0 - α 0) * (x 0 - q₀ 0)|) +
            |(l 1 - α 1) + (l 0 - α 0) * q₀ 0| := by gcongr; exact abs_add_le _ _
        _ ≤ (ρ + δ₀) + δ₀ := by gcongr
        _ ≤ 3 * δ₀ := by linarith
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * δ₀), div_le_iff₀ (by positivity)]
    linarith

/-- Rounding moves each coordinate by at most `σ`; a rounded point of the box
`[-3/4,3/4]²` stays in the unit box when `σ ≤ 1/4`. -/
theorem roundGrid_unit_box {σ : ℝ} (hσ : 0 < σ) (hσ4 : σ ≤ 1 / 4) {v : Plane}
    (hv0 : |v 0| ≤ 3 / 4) (hv1 : |v 1| ≤ 3 / 4) :
    |roundGrid σ v 0| ≤ 1 ∧ |roundGrid σ v 1| ≤ 1 := by
  have h0 := roundGrid_coordinate_close hσ v 0
  have h1 := roundGrid_coordinate_close hσ v 1
  constructor
  · calc |roundGrid σ v 0| = |(roundGrid σ v 0 - v 0) + v 0| := by ring_nf
      _ ≤ |roundGrid σ v 0 - v 0| + |v 0| := abs_add_le _ _
      _ ≤ 1 := by linarith
  · calc |roundGrid σ v 1| = |(roundGrid σ v 1 - v 1) + v 1| := by ring_nf
      _ ≤ |roundGrid σ v 1 - v 1| + |v 1| := abs_add_le _ _
      _ ≤ 1 := by linarith

/-- The rounded chart incidence. -/
theorem rounded_zchart_incident {r₀ R δ₀ ρ σ : ℝ} (hr : 0 < r₀) (hR : 0 < R)
    (hδ : δ₀ = R * r₀) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hρσ : ρ / (4 * δ₀) ≤ σ)
    {q₀ anchor x l : Plane} (hinc : |residual x l| ≤ ρ)
    (hx0 : |zpt r₀ δ₀ q₀ anchor x 0| ≤ 1) (hl0 : |zln R δ₀ q₀ anchor l 0| ≤ 1) :
    |roundGrid σ (zpt r₀ δ₀ q₀ anchor x) 1 -
        roundGrid σ (zln R δ₀ q₀ anchor l) 0 * roundGrid σ (zpt r₀ δ₀ q₀ anchor x) 0 -
        roundGrid σ (zln R δ₀ q₀ anchor l) 1| ≤ 8 * σ := by
  have hδ0 : 0 < δ₀ := by rw [hδ]; positivity
  set u := zpt r₀ δ₀ q₀ anchor x
  set w := zln R δ₀ q₀ anchor l
  have hres := zchart_residual hr hR hδ q₀ anchor x l
  have e0 := roundGrid_coordinate_close hσ u 0
  have e1 := roundGrid_coordinate_close hσ u 1
  have f0 := roundGrid_coordinate_close hσ w 0
  have f1 := roundGrid_coordinate_close hσ w 1
  have hr0 : |residual x l / (4 * δ₀)| ≤ σ := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * δ₀)]
    exact (div_le_div_of_nonneg_right hinc (by positivity)).trans hρσ
  set U0 := roundGrid σ u 0
  set U1 := roundGrid σ u 1
  set W0 := roundGrid σ w 0
  set W1 := roundGrid σ w 1
  have hid : U1 - W0 * U0 - W1 = (u 1 - w 0 * u 0 - w 1) + (U1 - u 1) - (W1 - w 1) -
      w 0 * (U0 - u 0) - (W0 - w 0) * u 0 - (W0 - w 0) * (U0 - u 0) := by ring
  rw [hid, hres]
  have b1 : |w 0 * (U0 - u 0)| ≤ σ := by
    rw [abs_mul]; calc _ ≤ 1 * σ := mul_le_mul hl0 e0 (abs_nonneg _) zero_le_one
      _ = σ := one_mul σ
  have b2 : |(W0 - w 0) * u 0| ≤ σ := by
    rw [abs_mul]; calc _ ≤ σ * 1 := mul_le_mul f0 hx0 (abs_nonneg _) hσ.le
      _ = σ := mul_one σ
  have b3 : |(W0 - w 0) * (U0 - u 0)| ≤ σ := by
    rw [abs_mul]; calc _ ≤ σ * σ := mul_le_mul f0 e0 (abs_nonneg _) hσ.le
      _ ≤ σ * 1 := mul_le_mul_of_nonneg_left hσ1 hσ.le
      _ = σ := mul_one σ
  have t1 := abs_add_le (residual x l / (4 * δ₀) + (U1 - u 1) - (W1 - w 1) - w 0 * (U0 - u 0) -
    (W0 - w 0) * u 0) (-((W0 - w 0) * (U0 - u 0)))
  have t2 := abs_add_le (residual x l / (4 * δ₀) + (U1 - u 1) - (W1 - w 1) - w 0 * (U0 - u 0))
    (-((W0 - w 0) * u 0))
  have t3 := abs_add_le (residual x l / (4 * δ₀) + (U1 - u 1) - (W1 - w 1))
    (-(w 0 * (U0 - u 0)))
  have t4 := abs_add_le (residual x l / (4 * δ₀) + (U1 - u 1)) (-(W1 - w 1))
  have t5 := abs_add_le (residual x l / (4 * δ₀)) (U1 - u 1)
  simp only [abs_neg, ← sub_eq_add_neg] at t1 t2 t3 t4
  linarith

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart
