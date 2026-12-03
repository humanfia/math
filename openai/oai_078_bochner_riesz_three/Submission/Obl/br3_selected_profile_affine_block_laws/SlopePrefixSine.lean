/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/SlopePrefixSine.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/SlopePrefixSine.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.UnitSlopeNormal
import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarRepresentatives

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open PhysicalProfile

/-- Quantizing the real normal in the retained unit chart changes its
projective sine by at most the scalar quantization error. -/
theorem boundedUnitSlope_sine_le_distance {r : ℂ}
    (hr : ‖r‖ = 1) (hchart : |r.im| ≤ |r.re|) (R : ℝ) :
    |(r * star (slopeFrame R)).im| ≤ |R - boundedUnitSlope r| := by
  have him : r.im = -(boundedUnitSlope r * r.re) := by
    simpa only [one_mul, Complex.one_re, Complex.one_im, mul_one, sub_zero, zero_sub,
      mul_neg, mul_comm] using boundedUnitSlope_identity hr hchart (1 : ℂ)
  have hpos : 0 < ‖Complex.mk 1 (-R)‖ :=
    zero_lt_one.trans_le (slopeFrame_normalizer_ge_one R)
  have hinv : (‖Complex.mk 1 (-R)‖)⁻¹ ≤ 1 := by
    simpa only [one_div, inv_one] using
      one_div_le_one_div_of_le zero_lt_one (slopeFrame_normalizer_ge_one R)
  have hform : (r * star (slopeFrame R)).im =
      (‖Complex.mk 1 (-R)‖)⁻¹ * r.re * (R - boundedUnitSlope r) := by
    simp only [slopeFrame, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    rw [him]
    ring
  rw [hform, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  have hre : |r.re| ≤ 1 := (Complex.abs_re_le_norm r).trans_eq hr
  calc
    _ ≤ (1 : ℝ) * 1 * |R - boundedUnitSlope r| := by gcongr
    _ = _ := by ring

theorem boundedUnitSlope_prefix_sine_le {r : ℂ} {ρ d : ℝ}
    (hr : ‖r‖ = 1) (hchart : |r.im| ≤ |r.re|)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d) :
    |(r * star (slopeFrame (scalarDepthRepresentative ρ d (boundedUnitSlope r)))).im| ≤ ρ ^ d := by
  apply (boundedUnitSlope_sine_le_distance hr hchart _).trans
  rw [abs_sub_comm, abs_of_nonneg (scalarDepthRepresentative_error ρ d _).1]
  exact (scalarDepthRepresentative_error ρ d _).2.le.trans
    (parameterDepthLevel_mesh_le hρ hρ1 hd)

end Submission.Obl.br3_selected_profile_affine_block_laws
