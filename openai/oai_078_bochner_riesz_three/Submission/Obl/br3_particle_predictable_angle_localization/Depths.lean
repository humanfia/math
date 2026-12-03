/-
Adapted from: here:o062
Written by session x0238, branch x0238 through commit 5268922.
Original: Submission/Obl/br3_bounded_aspect_detects_rate_improvement/Depths.lean
-/

import Submission.Obl.br3_particle_predictable_angle_localization.Anisotropic

namespace Submission.Obl.br3_particle_predictable_angle_localization

open Submission.Lib.BR3Transport

/-- Recover the depth of any positive width at a precision below one. -/
theorem width_of_log_depth {ρ X : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hX : 0 < X) :
    ρ ^ (Real.log X / Real.log ρ) = X := by
  rw [Real.rpow_def_of_pos hρ, mul_comm (Real.log ρ),
    div_mul_cancel₀ _ (ne_of_lt (Real.log_neg hρ hρ1)), Real.exp_log hX]

/-- Compression adds `d` to the sum of the two depths, and can only
increase the smaller depth. The frame and the depths work for every center. -/
theorem compress_rectangle_depths {ρ d B A : ℝ} {r : ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 ≤ d) (hBA : B ≤ A) (hr : ‖r‖ = 1) :
    ∃ B' A' : ℝ, ∃ R : ℂ,
      B ≤ B' ∧ B' ≤ A' ∧ A' ≤ A + d ∧ B' + A' = B + A + d ∧ ‖R‖ = 1 ∧
      ∀ z : ℂ, InRectangle z 0 r (ρ ^ B) (ρ ^ A) →
        InRectangle (compress (ρ ^ d) z) 0 R (2 * ρ ^ B') (2 * ρ ^ A') := by
  have hs : 0 < ρ ^ d := Real.rpow_pos_of_pos hρ d
  have hX : 0 < ρ ^ B := Real.rpow_pos_of_pos hρ B
  have hY : 0 < ρ ^ A := Real.rpow_pos_of_pos hρ A
  obtain ⟨M, N, R, hM, hN, hR, hMX, hXM, hNM, hMN, hrect⟩ :=
    compress_rectangle_shape hs (Real.rpow_le_one hρ.le hρ1.le hd) hX hY
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hBA) hr
  let B' := Real.log M / Real.log ρ
  let A' := Real.log N / Real.log ρ
  have hB' : ρ ^ B' = M := width_of_log_depth hρ hρ1 hM
  have hA' : ρ ^ A' = N := width_of_log_depth hρ hρ1 hN
  have hBB' : B ≤ B' := by
    apply (Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1).mp
    rwa [hB']
  have hB'A' : B' ≤ A' := by
    apply (Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1).mp
    rwa [hB', hA']
  have hAN : ρ ^ A * ρ ^ d ≤ N := by
    apply (mul_le_mul_iff_right₀ hX).mp
    calc
      ρ ^ B * (ρ ^ A * ρ ^ d) = M * N := by rw [hMN]; ring
      _ ≤ ρ ^ B * N := mul_le_mul_of_nonneg_right hMX hN.le
  have hA'Ad : A' ≤ A + d := by
    apply (Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1).mp
    rwa [hA', Real.rpow_add hρ]
  have hsum : B' + A' = B + A + d := by
    have hh := congrArg Real.log hMN
    rw [Real.log_mul hM.ne' hN.ne', Real.log_mul (mul_pos hX hY).ne' hs.ne',
      Real.log_mul hX.ne' hY.ne', Real.log_rpow hρ,
      Real.log_rpow hρ, Real.log_rpow hρ] at hh
    dsimp only [B', A']
    rw [← add_div, hh]
    field_simp [(Real.log_neg hρ hρ1).ne]
    <;> ring
  refine ⟨B', A', R, hBB', hB'A', hA'Ad, hsum, hR, ?_⟩
  intro z hz
  rw [hB', hA']
  exact hrect z hz

/-- The cap weight gains at least the normal-depth shift under compression. -/
theorem compressed_weight_le {γ d B A B' A' : ℝ}
    (hγ : 0 ≤ γ) (hB : B ≤ B') (hsum : B' + A' = B + A + d) :
    apertureWeight γ B A + (1 - γ) * d ≤ apertureWeight γ B' A' := by
  have hh := mul_nonneg hγ (sub_nonneg.mpr hB)
  have heq : apertureWeight γ B' A' - apertureWeight γ B A - (1 - γ) * d =
      2 * (γ * (B' - B)) := by
    unfold apertureWeight
    linear_combination (1 - γ) * hsum
  linarith only [hh, heq]

end Submission.Obl.br3_particle_predictable_angle_localization
