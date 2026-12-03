/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/BoundedSlopePrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/BoundedSlopePrediction.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.UnitSlopeNormal

namespace Submission.Obl.br3_selected_profile_affine_block_laws

theorem clamp_unit_sub_le {x y : ℝ} (hx : |x| ≤ 1) :
    |x - max (-1) (min 1 y)| ≤ |x - y| := by
  obtain ⟨hx0, hx1⟩ := abs_le.mp hx
  by_cases hlo : y ≤ -1
  · rw [min_eq_right (hlo.trans (by norm_num)), max_eq_left hlo,
      abs_of_nonneg (by linarith : 0 ≤ x - -1),
      abs_of_nonneg (by linarith : 0 ≤ x - y)]
    linarith only [hlo]
  by_cases hhi : 1 ≤ y
  · rw [min_eq_left hhi, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      abs_of_nonpos (by linarith : x - 1 ≤ 0), abs_of_nonpos (by linarith : x - y ≤ 0)]
    linarith only [hhi]
  · rw [min_eq_right (le_of_not_ge hhi), max_eq_right (le_of_not_ge hlo)]

/-- A bounded source chart can be predicted from ANY unit frame.
Clipping the predictor costs only a fixed projective-sine constant,
including predictors outside the source chart or with zero real part. -/
theorem boundedUnitSlope_difference_le_sine {r v : ℂ}
    (hr : ‖r‖ = 1) (hv : ‖v‖ = 1) (hchart : |r.im| ≤ |r.re|) :
    |boundedUnitSlope r - boundedUnitSlope v| ≤ 8 * |(r * star v).im| := by
  let sine := r.im * v.re - r.re * v.im
  have hsine : |(r * star v).im| = |sine| := by
    congr 1
    dsimp only [sine]
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hsine]
  have htag : unitChartTag r = true := by simp [unitChartTag, hchart]
  have hre : 1 / 2 ≤ |r.re| := by
    simpa only [unitChartFrame, unitChartRotation, ↓reduceIte, div_one] using unitChartFrame_re_lower hr htag
  have htri : |r.re| * |v.im| - |r.im| * |v.re| ≤ |sine| := by
    have hh := abs_sub_abs_le_abs_sub (r.re * v.im) (r.im * v.re)
    rw [abs_mul, abs_mul] at hh
    have heq : r.re * v.im - r.im * v.re = -sine := by dsimp only [sine]; ring
    rwa [heq, abs_neg] at hh
  by_cases hsmall : |v.re| < 1 / 4
  · have hn := Complex.norm_le_abs_re_add_abs_im v
    rw [hv] at hn
    have h₁ := mul_le_mul_of_nonneg_left hn (abs_nonneg r.re)
    have h₂ := mul_le_mul_of_nonneg_right hchart (abs_nonneg v.re)
    have h₃ := mul_le_mul_of_nonneg_left hsmall.le (abs_nonneg r.re)
    have hsin : 1 / 4 ≤ |sine| := by nlinarith only [htri, h₁, h₂, h₃, hre]
    have hdiff : |boundedUnitSlope r - boundedUnitSlope v| ≤ 2 :=
      (abs_sub _ _).trans (by linarith only [boundedUnitSlope_abs r, boundedUnitSlope_abs v])
    linarith only [hdiff, hsin]
  · have hlarge : 1 / 4 ≤ |v.re| := le_of_not_gt hsmall
    have hden : 1 / 8 ≤ |r.re| * |v.re| := by
      calc
        (1 / 8 : ℝ) = (1 / 2) * (1 / 4) := by ring
        _ ≤ |r.re| * |v.re| := mul_le_mul hre hlarge (by norm_num) (abs_nonneg _)
    have hr0 : r.re ≠ 0 := by intro hh; rw [hh, abs_zero] at hre; norm_num at hre
    have hv0 : v.re ≠ 0 := by intro hh; rw [hh, abs_zero] at hlarge; norm_num at hlarge
    have hraw : |unitChartSlope true r - unitChartSlope true v| =
        |sine| / (|r.re| * |v.re|) := by
      simp only [unitChartSlope, unitChartFrame, unitChartRotation, ↓reduceIte, div_one]
      have heq : -r.im / r.re - -v.im / v.re = -sine / (r.re * v.re) := by
        dsimp only [sine]
        field_simp [hr0, hv0]
        ring
      rw [heq, abs_div, abs_neg, abs_mul]
    rw [boundedUnitSlope_eq hr hchart]
    apply (clamp_unit_sub_le (y := unitChartSlope true v) (unitChartSlope_abs hr htag)).trans
    rw [hraw]
    apply (div_le_iff₀ (show 0 < |r.re| * |v.re| by linarith only [hden])).mpr
    have hh := mul_nonneg (abs_nonneg sine) (show 0 ≤ 8 * (|r.re| * |v.re|) - 1 by linarith only [hden])
    nlinarith only [hh]

end Submission.Obl.br3_selected_profile_affine_block_laws
