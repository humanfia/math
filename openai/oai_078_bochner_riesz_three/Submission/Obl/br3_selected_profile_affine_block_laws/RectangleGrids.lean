/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/RectangleGrids.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o059, branch x0501, commit c62f226.
Source: Submission/Obl/br3_positive_aspect_rate_improvement/RectangleGrids.lean. Written in this workspace by x0501; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Lib.BR3PacketFinite.Prediction
import Submission.Obl.br3_particle_predictable_angle_localization.AngleGrid

/-!
Exact rectangular floor cells in a chosen unit frame, with finite decoding
lists for enlarged rectangles. Common aperture observations use these cells
at the coarsened aspect, on the same finite particle and time samples.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.RectangleGrids

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
  (realGridIndex realGridIndex_error)

noncomputable def index (B A : ℝ) (R v : ℂ) : ℤ × ℤ :=
  (realGridIndex B (v * R).re, realGridIndex A (v * R).im)

noncomputable def origin (B A : ℝ) (R : ℂ) (k : ℤ × ℤ) : ℂ :=
  Complex.mk (B * k.1) (A * k.2) / R

theorem rectangle_index (B A : ℝ) (R v : ℂ)
    (hB : 0 < B) (hA : 0 < A) (hR : R ≠ 0) :
    InRectangle v (origin B A R (index B A R v)) R B A := by
  have hr := realGridIndex_error hB (v * R).re
  have hi := realGridIndex_error hA (v * R).im
  have heq : (v - origin B A R (index B A R v)) * R =
      v * R - Complex.mk (B * realGridIndex B (v * R).re)
        (A * realGridIndex A (v * R).im) := by
    unfold origin index
    rw [sub_mul, div_mul_cancel₀ _ hR]
  unfold InRectangle
  rw [heq]
  simp only [Complex.sub_re, Complex.sub_im]
  exact ⟨by rw [abs_of_nonneg hr.1]; exact hr.2.le,
    by rw [abs_of_nonneg hi.1]; exact hi.2.le⟩

noncomputable def menu (K : ℕ) (B A : ℝ) (R z : ℂ) : Finset (ℤ × ℤ) :=
  Icc ((index B A R z).1 - (K + 1)) ((index B A R z).1 + (K + 1)) ×ˢ
    Icc ((index B A R z).2 - (K + 1)) ((index B A R z).2 + (K + 1))

theorem menu_card (K : ℕ) (B A : ℝ) (R z : ℂ) :
    (menu K B A R z).card = (2 * K + 3) ^ 2 := by
  simp only [menu, card_product, Int.card_Icc]
  have hc (x : ℤ) : (x + ((K : ℤ) + 1) + 1 - (x - ((K : ℤ) + 1))).toNat = 2 * K + 3 := by
    rw [show x + ((K : ℤ) + 1) + 1 - (x - ((K : ℤ) + 1)) =
      ((2 * K + 3 : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  rw [hc, hc, pow_two]

theorem index_mem_menu (K : ℕ) {B A : ℝ} {R v z : ℂ}
    (hB : 0 < B) (hA : 0 < A)
    (hv : InRectangle v z R (K * B) (K * A)) :
    index B A R v ∈ menu K B A R z := by
  have hr : |(v * R).re - (z * R).re| ≤ (K : ℝ) * B := by
    simpa only [sub_mul, Complex.sub_re] using hv.1
  have hi : |(v * R).im - (z * R).im| ≤ (K : ℝ) * A := by
    simpa only [sub_mul, Complex.sub_im] using hv.2
  have hr' := Submission.Lib.BR3PacketFinite.scaled_floor_prediction_error hB hr
  have hi' := Submission.Lib.BR3PacketFinite.scaled_floor_prediction_error hA hi
  unfold index menu
  simp only [index, realGridIndex, mem_product, mem_Icc]
  rcases abs_le.mp hr' with ⟨hrl, hru⟩
  rcases abs_le.mp hi' with ⟨hil, hiu⟩
  constructor <;> constructor <;> omega

/-- A frame close at aspect `s` coarsens both columns with one fixed
enlargement. This is a direct application of the accepted rotation bound. -/
theorem coarsen_frame {s B A : ℝ} {R Q v z : ℂ}
    (_hs : 0 < s) (hs1 : s ≤ 1) (hR : ‖R‖ = 1) (hQ : ‖Q‖ = 1)
    (hangle : |(R * star Q).im| ≤ 48 * s) (hB : 0 ≤ B) (_hA : 0 ≤ A)
    (hminor : A ≤ B * s) (hv : InRectangle v z R B A) :
    InRectangle v z Q (49 * B) (49 * (B * s)) := by
  let U : ℂ := Q * star R
  have hU : ‖U‖ = 1 := by simp only [U, norm_mul, norm_star, hQ, hR, one_mul]
  have hcross : U.im = -(R * star Q).im := by
    simp only [U, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hsin : |U.im| ≤ 48 * s := by rwa [hcross, abs_neg]
  have hrot := rotated_rectangle_bounds
    ((Complex.abs_re_le_norm U).trans_eq hU)
    ((Complex.abs_im_le_norm U).trans_eq hU) hsin hv.1 hv.2
  have hRR : R * star R = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hR]
    norm_num
  have heq : ((v - z) * R) * U = (v - z) * Q := by
    calc
      _ = (v - z) * Q * (R * star R) := by dsimp only [U]; ring
      _ = _ := by rw [hRR, mul_one]
  rw [heq] at hrot
  have hAB : A ≤ B := hminor.trans (by nlinarith only [mul_le_mul_of_nonneg_left hs1 hB])
  exact ⟨hrot.1.trans (by nlinarith only [hAB, hB]),
    hrot.2.trans (by nlinarith only [hminor])⟩

end Submission.Obl.br3_selected_profile_affine_block_laws.RectangleGrids
