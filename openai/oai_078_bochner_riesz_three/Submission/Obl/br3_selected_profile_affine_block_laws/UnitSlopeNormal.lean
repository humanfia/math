/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/UnitSlopeNormal.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/UnitSlopeNormal.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.UnitSlopeCharts
import Submission.Obl.br3_selected_profile_affine_block_laws.SlopeFrameGeometry

namespace Submission.Obl.br3_selected_profile_affine_block_laws

/-- Values outside the retained chart occur only on unused original
samples. Clipping makes the normal globally bounded on that whole alphabet. -/
noncomputable def boundedUnitSlope (r : ℂ) : ℝ :=
  max (-1) (min 1 (unitChartSlope true r))

theorem boundedUnitSlope_abs (r : ℂ) : |boundedUnitSlope r| ≤ 1 := by
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem boundedUnitSlope_eq {r : ℂ} (hr : ‖r‖ = 1) (hchart : |r.im| ≤ |r.re|) :
    boundedUnitSlope r = unitChartSlope true r := by
  have htag : unitChartTag r = true := by simp [unitChartTag, hchart]
  have hh := abs_le.mp (unitChartSlope_abs hr htag)
  exact (max_eq_right (hh.1.trans_eq (min_eq_right hh.2).symm)).trans (min_eq_right hh.2)

theorem boundedUnitSlope_identity {r : ℂ} (hr : ‖r‖ = 1) (hchart : |r.im| ≤ |r.re|) (v : ℂ) :
    (v * r).im = r.re * (v.im - boundedUnitSlope r * v.re) := by
  rw [boundedUnitSlope_eq hr hchart]
  have htag : unitChartTag r = true := by simp [unitChartTag, hchart]
  simpa only [unitChartFrame, unitChartRotation, ↓reduceIte, div_one] using
    unitChartSlope_identity true hr htag v

/-- The canonical slope frame represents exactly the same projective
direction as the retained actual unit frame. -/
theorem boundedUnitSlope_sine_zero {r : ℂ} (hr : ‖r‖ = 1) (hchart : |r.im| ≤ |r.re|) :
    (r * star (PhysicalProfile.slopeFrame (boundedUnitSlope r))).im = 0 := by
  have htag : unitChartTag r = true := by simp [unitChartTag, hchart]
  have hre : r.re ≠ 0 := by
    have hh := unitChartFrame_re_lower hr htag
    simp only [unitChartFrame, unitChartRotation, ↓reduceIte, div_one] at hh
    intro hz
    rw [hz, abs_zero] at hh
    norm_num at hh
  rw [boundedUnitSlope_eq hr hchart]
  simp only [PhysicalProfile.slopeFrame, unitChartSlope, unitChartFrame, unitChartRotation,
    ↓reduceIte, div_one, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  field_simp [hre]
  ring

end Submission.Obl.br3_selected_profile_affine_block_laws
