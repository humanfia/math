/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedFrameGridRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedFrameGridRecovery.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedFrameGridRecovery.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SlopeFrameRecovery
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedGridObservation
import Submission.Obl.br3_selected_profile_affine_block_laws.GridRecoveryRadius

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Submission.Lib.BR3Transport

def matchedFramePrediction (R : ℝ) (z w : ℂ) : Fin 4 → ℝ :=
  ![z.re, w.re, z.im - R * z.re, w.im - R * w.re]

def matchedRecoveryDepths (b d v : ℝ) : Fin 4 → ℝ := ![b, b + v, b + d, b + d + v]

/-- An actual fine aperture predicts every canonical matched-frame data
bin. The integer list radius depends only on the two depth mismatches,
and preserves the normal angular scale. -/
theorem matched_frame_grid_prediction {ρ m i v b a d D c R : ℝ} {V A z w r : ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (hd : 0 ≤ d) (hda : b + d ≤ a)
    (htangent : i - b ≤ D) (hnarrow : i + m * v - (b + d) ≤ D)
    (hR : |R| ≤ 1) (hr : ‖r‖ = 1)
    (hangle : |(r * star (slopeFrame R)).im| ≤ 48 * ρ ^ d)
    (hvel : InRectangle V z r (ρ ^ b) (ρ ^ a))
    (hpos : InRectangle (A + c • V) w r (ρ ^ (b + v)) (ρ ^ (a + v))) :
    ∀ k : Fin 4,
      |scalarDepthBin ρ (matchedApertureDepths m i v k) (particleFrame c R V A k) -
        scalarDepthBin ρ (matchedApertureDepths m i v k) (matchedFramePrediction R z w k)| ≤
        (gridRecoveryRadius ρ 256 D : ℤ) := by
  have hmv : 0 ≤ m * v := mul_nonneg hm hv
  have hδ : 0 < ρ ^ d := Real.rpow_pos_of_pos hρ d
  have hδ1 : ρ ^ d ≤ 1 := Real.rpow_le_one hρ.le hρ1.le hd
  have hYX : ρ ^ a ≤ ρ ^ b * ρ ^ d := by
    rw [← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hda
  have hYXpos : ρ ^ (a + v) ≤ ρ ^ (b + v) * ρ ^ d := by
    rw [← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hda])
  have hV := slopeFrame_recovery_bounds hR hδ hδ1 hr hangle
    (Real.rpow_pos_of_pos hρ b).le (Real.rpow_pos_of_pos hρ a).le hYX hvel
  have hA := slopeFrame_recovery_bounds hR hδ hδ1 hr hangle
    (Real.rpow_pos_of_pos hρ (b + v)).le (Real.rpow_pos_of_pos hρ (a + v)).le hYXpos hpos
  have hL (k : Fin 4) : 0 ≤ matchedApertureDepths m i v k := by
    fin_cases k
    · change 0 ≤ i
      exact hi
    · change 0 ≤ i + v
      exact add_nonneg hi hv
    · change 0 ≤ i + m * v
      exact add_nonneg hi hmv
    · change 0 ≤ i + (1 + m) * v
      exact add_nonneg hi (mul_nonneg (by linarith only [hm]) hv)
  have hgap (k : Fin 4) : matchedApertureDepths m i v k - matchedRecoveryDepths b d v k ≤ D := by
    fin_cases k
    · change i - b ≤ D
      exact htangent
    · change i + v - (b + v) ≤ D
      linarith only [htangent]
    · change i + m * v - (b + d) ≤ D
      exact hnarrow
    · change i + (1 + m) * v - (b + d + v) ≤ D
      nlinarith only [hnarrow]
  have hraw (k : Fin 4) : |particleFrame c R V A k - matchedFramePrediction R z w k| ≤
      256 * ρ ^ matchedRecoveryDepths b d v k := by
    fin_cases k
    · change |V.re - z.re| ≤ 256 * ρ ^ b
      exact hV.1.trans (by nlinarith only [Real.rpow_pos_of_pos hρ b])
    · change |A.re + c * V.re - w.re| ≤ 256 * ρ ^ (b + v)
      have h := hA.1.trans (show 2 * ρ ^ (b + v) ≤ 256 * ρ ^ (b + v) by
        nlinarith only [Real.rpow_pos_of_pos hρ (b + v)])
      simpa only [Complex.add_re, Complex.smul_re, smul_eq_mul] using h
    · change |(V.im - R * V.re) - (z.im - R * z.re)| ≤ 256 * ρ ^ (b + d)
      refine hV.2.trans_eq ?_
      rw [Real.rpow_add hρ]
      ring
    · change |(A.im + c * V.im - R * (A.re + c * V.re)) - (w.im - R * w.re)| ≤
        256 * ρ ^ (b + d + v)
      have h := hA.2
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at h
      refine h.trans_eq ?_
      simp only [Real.rpow_add hρ]
      ring
  intro k
  exact scalarDepthBin_error_of_rpow_bound hρ hρ1 (by norm_num : (0 : ℝ) ≤ 256)
    (hL k) (hgap k) (hraw k)

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
