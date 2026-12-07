/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/GridRecoveryRadius.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/GridRecoveryRadius.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/GridRecoveryRadius.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarPrefixes
import Submission.Lib.BR3PacketFinite.Prediction

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

/-- An explicit integer error radius for a subpower physical grid error. -/
noncomputable def gridRecoveryRadius (ρ C D : ℝ) : ℕ := ⌈2 * C * ρ ^ (-D)⌉₊ + 1

lemma scalarDepthBin_error_of_rpow_bound {ρ C D L b x y : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hgap : L - b ≤ D) (hxy : |x - y| ≤ C * ρ ^ b) :
    |scalarDepthBin ρ L x - scalarDepthBin ρ L y| ≤ (gridRecoveryRadius ρ C D : ℤ) := by
  have hs : 0 ≤ (2 : ℝ) ^ parameterDepthLevel ρ L := by positivity
  have hb : 0 ≤ C * ρ ^ b := mul_nonneg hC (Real.rpow_pos_of_pos hρ b).le
  have hscale := (parameterDepthLevel_precision_comparison hρ hρ1.le hL).2
  have hexp : ρ ^ (b - L) ≤ ρ ^ (-D) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hgap])
  have hnormalized : |(2 : ℝ) ^ parameterDepthLevel ρ L * x -
      (2 : ℝ) ^ parameterDepthLevel ρ L * y| ≤ 2 * C * ρ ^ (-D) := by
    calc
      _ = (2 : ℝ) ^ parameterDepthLevel ρ L * |x - y| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hs]
      _ ≤ (2 : ℝ) ^ parameterDepthLevel ρ L * (C * ρ ^ b) := mul_le_mul_of_nonneg_left hxy hs
      _ ≤ (2 * ρ ^ (-L)) * (C * ρ ^ b) := mul_le_mul_of_nonneg_right hscale hb
      _ = 2 * C * ρ ^ (b - L) := by rw [Real.rpow_sub hρ, Real.rpow_neg hρ.le]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hceil : |(2 : ℝ) ^ parameterDepthLevel ρ L * x -
      (2 : ℝ) ^ parameterDepthLevel ρ L * y| ≤ (⌈2 * C * ρ ^ (-D)⌉₊ : ℝ) :=
    hnormalized.trans (Nat.le_ceil _)
  have h := Submission.Lib.BR3PacketFinite.floor_prediction_error hceil
  simpa only [scalarDepthBin, gridRecoveryRadius, Nat.cast_add, Nat.cast_one] using h

/-- The decoder's logarithmic grid cost has exactly the depth error as
leading coefficient and a precision-independent additive constant. -/
lemma gridRecoveryRadius_log_bound {ρ C D : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (d : ℕ) :
    Real.log (((2 * gridRecoveryRadius ρ C D + 1) ^ d : ℕ) : ℝ) ≤
      (d : ℝ) * (D * Real.log (1 / ρ) + Real.log (4 * C + 5)) := by
  have hpow : 1 ≤ ρ ^ (-D) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (neg_nonpos.mpr hD)
  have hceil : (⌈2 * C * ρ ^ (-D)⌉₊ : ℝ) < 2 * C * ρ ^ (-D) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hsize : ((2 * gridRecoveryRadius ρ C D + 1 : ℕ) : ℝ) ≤ (4 * C + 5) * ρ ^ (-D) := by
    simp only [gridRecoveryRadius, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    nlinarith only [hceil, hpow]
  calc
    _ = (d : ℝ) * Real.log ((2 * gridRecoveryRadius ρ C D + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    _ ≤ (d : ℝ) * Real.log ((4 * C + 5) * ρ ^ (-D)) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hsize) (Nat.cast_nonneg _)
    _ = _ := by
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hρ _).ne', Real.log_rpow hρ,
        one_div, Real.log_inv]
      ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
