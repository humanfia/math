/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/UnitSlopeCharts.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit4cedd07.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/UnitSlopeCharts.lean. Written in this workspace by x0559.
Original attributions retained below; relocated to o134 by x0483.
-/

import Mathlib
import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped Classical

/-- Two fixed physical rotations cover every projective unit frame by
a real slope in [-1,1]. Its sign requires no additional chart. -/
noncomputable def unitChartTag (r : ℂ) : Bool := decide (|r.im| ≤ |r.re|)

def unitChartRotation (q : Bool) : ℂ := if q then 1 else Complex.I

noncomputable def unitChartFrame (q : Bool) (r : ℂ) : ℂ := r / unitChartRotation q

noncomputable def unitChartSlope (q : Bool) (r : ℂ) : ℝ :=
  -(unitChartFrame q r).im / (unitChartFrame q r).re

theorem unitChartRotation_norm (q : Bool) : ‖unitChartRotation q‖ = 1 := by
  cases q <;> simp [unitChartRotation]

theorem unitChartFrame_norm (q : Bool) {r : ℂ} (hr : ‖r‖ = 1) :
    ‖unitChartFrame q r‖ = 1 := by
  simp only [unitChartFrame, norm_div, hr, unitChartRotation_norm, div_one]

theorem unitChartFrame_dominance {r : ℂ} :
    |(unitChartFrame (unitChartTag r) r).im| ≤ |(unitChartFrame (unitChartTag r) r).re| := by
  by_cases h : |r.im| ≤ |r.re|
  · simpa [unitChartTag, h, unitChartFrame, unitChartRotation] using h
  · have hh : |r.re| ≤ |r.im| := (lt_of_not_ge h).le
    simpa [unitChartTag, h, unitChartFrame, unitChartRotation, Complex.div_I] using hh

theorem unitChartFrame_re_lower {r : ℂ} (hr : ‖r‖ = 1) {q : Bool}
    (hq : unitChartTag r = q) : 1 / 2 ≤ |(unitChartFrame q r).re| := by
  have hdom := unitChartFrame_dominance (r := r)
  rw [hq] at hdom
  have hnorm := Complex.norm_le_abs_re_add_abs_im (unitChartFrame q r)
  rw [unitChartFrame_norm q hr] at hnorm
  linarith only [hdom, hnorm]

theorem unitChartSlope_abs {r : ℂ} (hr : ‖r‖ = 1) {q : Bool}
    (hq : unitChartTag r = q) : |unitChartSlope q r| ≤ 1 := by
  have hdom := unitChartFrame_dominance (r := r)
  rw [hq] at hdom
  have hpos : 0 < |(unitChartFrame q r).re| := by
    linarith only [unitChartFrame_re_lower hr hq]
  rw [unitChartSlope, abs_div, abs_neg]
  exact (div_le_one₀ hpos).mpr hdom

/-- The slope coordinate is exactly transverse to the original chart
frame, regardless of the sign of its real component. -/
theorem unitChartSlope_identity (q : Bool) {r : ℂ} (hr : ‖r‖ = 1)
    (hq : unitChartTag r = q) (v : ℂ) :
    (v * unitChartFrame q r).im = (unitChartFrame q r).re *
      (v.im - unitChartSlope q r * v.re) := by
  have hre : (unitChartFrame q r).re ≠ 0 := by
    have hh := unitChartFrame_re_lower hr hq
    intro hz
    rw [hz, abs_zero] at hh
    norm_num at hh
  unfold unitChartSlope
  simp only [Complex.mul_im]
  field_simp [hre]
  ring

/-- A fixed chart rotates the physical coordinates and the aperture
frame inversely; the actual rotated coordinates are unchanged. -/
theorem unitChartRotation_product (q : Bool) (v r : ℂ) :
    (v * unitChartRotation q) * unitChartFrame q r = v * r := by
  have hq : unitChartRotation q ≠ 0 := by
    intro hz
    have hh := unitChartRotation_norm q
    rw [hz, norm_zero] at hh
    exact zero_ne_one hh
  unfold unitChartFrame
  field_simp [hq]

end Submission.Obl.br3_selected_profile_affine_block_laws
