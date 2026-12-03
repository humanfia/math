/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/SlopeFrameRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/SlopeFrameRecovery.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/SlopeFrameRecovery.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SlopeFrameGeometry
import Submission.Obl.br3_selected_profile_affine_block_laws.AnisotropicCoarseRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Submission.Lib.BR3Transport
open Submission.Obl.br3_fixed_shape_cap_standardization (rectangle_norm_le)
open Submission.Obl.br3_particle_predictable_angle_localization

lemma slopeFrame_normalizer_le_two {R : ℝ} (hR : |R| ≤ 1) : ‖Complex.mk 1 (-R)‖ ≤ 2 := by
  have h := Complex.norm_le_abs_re_add_abs_im (Complex.mk 1 (-R))
  simp only [abs_one, abs_neg] at h
  linarith only [h, hR]

/-- An actual aperture in a nearby unit frame predicts the tangent and
normal shear coordinates. The narrow error keeps its angular factor. -/
theorem slopeFrame_recovery_bounds {R δ X Y : ℝ} {r v z : ℂ}
    (hR : |R| ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hr : ‖r‖ = 1)
    (hangle : |(r * star (slopeFrame R)).im| ≤ 48 * δ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hYX : Y ≤ X * δ)
    (hv : InRectangle v z r X Y) :
    |v.re - z.re| ≤ 2 * X ∧
      |(v.im - R * v.re) - (z.im - R * z.re)| ≤ 256 * X * δ := by
  have hYX' : Y ≤ X := hYX.trans (by nlinarith only [mul_le_mul_of_nonneg_left hδ1 hX])
  have htan : |v.re - z.re| ≤ 2 * X := by
    calc
      _ ≤ ‖v - z‖ := by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (v - z)
      _ ≤ X + Y := rectangle_norm_le hr hv
      _ ≤ _ := by linarith only [hYX']
  have hstretch := anisotropicCoordinates_difference_norm_le
    (s := 1) (Q := slopeFrame R) (R := r) (o := 0) (v := v) (z := z)
    (by norm_num) hδ hδ1 (slopeFrame_norm R) hr hangle hX hY hYX hv
  have hcompress : ‖compress δ⁻¹ ((v - z) * slopeFrame R)‖ ≤ 128 * X := by
    simpa only [anisotropicCoordinates, inv_one, one_smul, stretch_sub, div_one] using hstretch
  have him := (Complex.abs_im_le_norm (compress δ⁻¹ ((v - z) * slopeFrame R))).trans hcompress
  simp only [compress, abs_mul, abs_of_pos (inv_pos.mpr hδ)] at him
  have hnormal : |((v - z) * slopeFrame R).im| ≤ 128 * X * δ := by
    have h := (inv_mul_le_iff₀ hδ).mp him
    simpa only [mul_comm δ (128 * X)] using h
  have hs : 0 < ‖Complex.mk 1 (-R)‖ := zero_lt_one.trans_le (slopeFrame_normalizer_ge_one R)
  have heq : ((v - z) * slopeFrame R).im = (‖Complex.mk 1 (-R)‖)⁻¹ *
      ((v.im - R * v.re) - (z.im - R * z.re)) := by
    simp only [slopeFrame, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im]
    ring
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hs)] at hnormal
  have hraw := (inv_mul_le_iff₀ hs).mp hnormal
  have hnorm := slopeFrame_normalizer_le_two hR
  refine ⟨htan, ?_⟩
  calc
    _ ≤ ‖Complex.mk 1 (-R)‖ * (128 * X * δ) := hraw
    _ ≤ 2 * (128 * X * δ) := mul_le_mul_of_nonneg_right hnorm (by positivity)
    _ = _ := by ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
