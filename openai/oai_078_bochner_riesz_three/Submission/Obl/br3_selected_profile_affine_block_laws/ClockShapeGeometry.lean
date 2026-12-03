/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ClockShapeGeometry.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o063, branch x0237, commit bdcfae2.
Source: Submission/Obl/br3_compact_positive_aspect_rate_improvement/ClockShapeGeometry.lean. Written in this workspace by x0237.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_particle_predictable_angle_localization.AngleGrid
import Submission.Obl.br3_fixed_shape_cap_standardization.Geometry

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Submission.Lib.BR3Transport
open Submission.Obl.br3_fixed_shape_cap_standardization (rectangle_norm_le gridIndex)
open Submission.Obl.br3_particle_predictable_angle_localization

/-- Rotating to a nearby frame preserves the tangent uncertainty and adds
only the tangent width times the angular error to the normal uncertainty. -/
theorem rectangle_in_near_frame {v z r Q : ℂ} {X Y s : ℝ}
    (hr : ‖r‖ = 1) (hQ : ‖Q‖ = 1) (hclose : ‖Q - r‖ ≤ 32 * s)
    (hYX : Y ≤ X) (hv : InRectangle v z r X Y) :
    InRectangle v z Q (2 * X) (Y + 64 * s * X) := by
  have hX : 0 ≤ X := (abs_nonneg _).trans hv.1
  have hnorm : ‖v - z‖ ≤ 2 * X := by linarith [rectangle_norm_le hr hv]
  have herror : |((v - z) * (Q - r)).im| ≤ 64 * s * X := by
    calc
      _ ≤ ‖(v - z) * (Q - r)‖ := Complex.abs_im_le_norm _
      _ = ‖v - z‖ * ‖Q - r‖ := norm_mul _ _
      _ ≤ (2 * X) * (32 * s) := mul_le_mul hnorm hclose (norm_nonneg _) (by linarith)
      _ = _ := by ring
  have heq : (v - z) * Q = (v - z) * r + (v - z) * (Q - r) := by ring
  constructor
  · have hh := Complex.abs_re_le_norm ((v - z) * Q)
    rw [norm_mul, hQ, mul_one] at hh
    exact hh.trans hnorm
  · rw [heq, Complex.add_im]
    exact (abs_add_le _ _).trans (add_le_add hv.2 herror)

/-- Move the position anchor to an earlier clock, and then rotate both
physical vectors to the same nearby target frame. -/
theorem shifted_position_in_near_frame {V A₀ z w r Q : ℂ} {c c' X Y Pt Pr s : ℝ}
    (hr : ‖r‖ = 1) (hQ : ‖Q‖ = 1) (hclose : ‖Q - r‖ ≤ 32 * s)
    (hYX : Y ≤ X) (hPtPr : Pt ≤ Pr) (hshift : |c' - c| ≤ Pr)
    (hv : InRectangle V z r X Y)
    (hp : InRectangle (A₀ + c • V) w r (X * Pt) (Y * Pt)) :
    InRectangle (A₀ + c' • V) (w + (c' - c) • z) Q
      (4 * X * Pr) (2 * Y * Pr + 128 * s * X * Pr) := by
  have hX : 0 ≤ X := (abs_nonneg _).trans hv.1
  have hY : 0 ≤ Y := (abs_nonneg _).trans hv.2
  have hPr : 0 ≤ Pr := (abs_nonneg _).trans hshift
  have hp' : InRectangle (A₀ + c • V) w r (X * Pr) (Y * Pr) :=
    ⟨hp.1.trans (mul_le_mul_of_nonneg_left hPtPr hX),
      hp.2.trans (mul_le_mul_of_nonneg_left hPtPr hY)⟩
  have hrect := rectangle_shift_time hshift hv hp'
  have hYX' : 2 * (Y * Pr) ≤ 2 * (X * Pr) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYX hPr) (by norm_num)
  have hh := rectangle_in_near_frame hr hQ hclose hYX' hrect
  convert hh using 1 <;> ring

/-- Rounding a recorded frame at the target eccentricity is deterministic
from the old label and has the accepted absolute angular error. -/
noncomputable def targetFrame {m : ℕ} (ρ br ar : ℝ) (r : Fin m → ℂ) (j : Fin m) : ℂ :=
  angleFrame (ρ ^ (ar - br)) r (gridIndex (16 * ρ ^ (ar - br)) (r j))

theorem targetFrame_norm {m : ℕ} (ρ br ar : ℝ) (r : Fin m → ℂ) (hr : ∀ j, ‖r j‖ = 1) (j : Fin m) :
    ‖targetFrame ρ br ar r j‖ = 1 := angleFrame_norm _ r hr _

theorem targetFrame_close {m : ℕ} {ρ br ar : ℝ} (hρ : 0 < ρ) (r : Fin m → ℂ) (j : Fin m) :
    ‖targetFrame ρ br ar r j - r j‖ ≤ 32 * ρ ^ (ar - br) :=
  angleFrame_close (Real.rpow_pos_of_pos hρ _) r j

/-- All four target coordinates have one uniform uncertainty factor.
It depends on the two depth changes, and not on the alphabets or any
conditional cell mass. The position center moves with the velocity center. -/
theorem clock_shape_uncertainty {ρ bt aₜ br ar t r c c' : ℝ} {V A₀ z w R Q : ℂ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hba : bt ≤ aₜ) (hrt : r ≤ t)
    (hR : ‖R‖ = 1) (hQ : ‖Q‖ = 1) (hclose : ‖Q - R‖ ≤ 32 * ρ ^ (ar - br))
    (hshift : |c' - c| ≤ ρ ^ r)
    (hv : InRectangle V z R (ρ ^ bt) (ρ ^ aₜ))
    (hp : InRectangle (A₀ + c • V) w R (ρ ^ (bt + t)) (ρ ^ (aₜ + t))) :
    let D := |br - bt| + |ar - aₜ|
    InRectangle V z Q (130 * ρ ^ (-D) * ρ ^ br) (130 * ρ ^ (-D) * ρ ^ ar) ∧
      InRectangle (A₀ + c' • V) (w + (c' - c) • z) Q
        (130 * ρ ^ (-D) * ρ ^ (br + r)) (130 * ρ ^ (-D) * ρ ^ (ar + r)) := by
  let D := |br - bt| + |ar - aₜ|
  have hDbr : br - bt ≤ D := by dsimp [D]; linarith [le_abs_self (br - bt), abs_nonneg (ar - aₜ)]
  have hDar : ar - aₜ ≤ D := by dsimp [D]; linarith [le_abs_self (ar - aₜ), abs_nonneg (br - bt)]
  have hX : ρ ^ bt ≤ ρ ^ (-D) * ρ ^ br := by
    rw [← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have hY : ρ ^ aₜ ≤ ρ ^ (-D) * ρ ^ ar := by
    rw [← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have hrot : ρ ^ (ar - br) * ρ ^ bt ≤ ρ ^ (-D) * ρ ^ ar := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have hYX := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hba
  have hPtPr := Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hrt
  have hvel := rectangle_in_near_frame hR hQ hclose hYX hv
  have hpos := shifted_position_in_near_frame hR hQ hclose hYX hPtPr hshift hv
    (by simpa only [Real.rpow_add hρ] using hp)
  have hXpos : 0 < ρ ^ (-D) * ρ ^ br := mul_pos (Real.rpow_pos_of_pos hρ _) (Real.rpow_pos_of_pos hρ _)
  have hYpos : 0 < ρ ^ (-D) * ρ ^ ar := mul_pos (Real.rpow_pos_of_pos hρ _) (Real.rpow_pos_of_pos hρ _)
  have hPr : 0 < ρ ^ r := Real.rpow_pos_of_pos hρ _
  have hXr := mul_le_mul_of_nonneg_right hX hPr.le
  have hYr := mul_le_mul_of_nonneg_right hY hPr.le
  have hrotr := mul_le_mul_of_nonneg_right hrot hPr.le
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · nlinarith only [hvel.1, hX, hXpos]
  · nlinarith only [hvel.2, hY, hrot, hYpos]
  · rw [Real.rpow_add hρ]
    nlinarith only [hpos.1, hXr, mul_pos hXpos hPr]
  · rw [Real.rpow_add hρ]
    nlinarith only [hpos.2, hYr, hrotr]

end Submission.Obl.br3_selected_profile_affine_block_laws
