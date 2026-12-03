/-
Adapted from: here:o062
Written by session x0238, branch x0238 through commit 5268922.
Original: Submission/Obl/br3_bounded_aspect_detects_rate_improvement/StretchGeometry.lean
-/

import Submission.Obl.br3_particle_predictable_angle_localization.CapPullback

namespace Submission.Obl.br3_particle_predictable_angle_localization

open Submission.Lib.BR3Transport

theorem compress_inv_norm_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (z : ℂ) :
    ‖compress s⁻¹ z‖ ≤ s⁻¹ * ‖z‖ := by
  have hh := mul_norm_le_compress hs.le hs1 (compress s⁻¹ z)
  rw [compress_comp, mul_inv_cancel₀ hs.ne', compress_one] at hh
  calc
    ‖compress s⁻¹ z‖ ≤ ‖z‖ / s := (le_div_iff₀ hs).mpr (by simpa [mul_comm] using hh)
    _ = s⁻¹ * ‖z‖ := by ring

theorem norm_le_compress_inv {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (z : ℂ) :
    ‖z‖ ≤ ‖compress s⁻¹ z‖ := by
  have hh := compress_norm_le hs.le hs1 (compress s⁻¹ z)
  rwa [compress_comp, mul_inv_cancel₀ hs.ne', compress_one] at hh

theorem compress_inv_norm_le_two {s : ℝ} {z : ℂ} (hs : 0 < s)
    (hz : ‖z‖ = 1) (him : |z.im| ≤ s) :
    ‖compress s⁻¹ z‖ ≤ 2 := by
  have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans_eq hz
  have hi : s⁻¹ * |z.im| ≤ 1 := (inv_mul_le_iff₀ hs).mpr (by simpa using him)
  calc
    ‖compress s⁻¹ z‖ ≤ |(compress s⁻¹ z).re| + |(compress s⁻¹ z).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = |z.re| + s⁻¹ * |z.im| := by simp [abs_mul, abs_of_pos hs]
    _ ≤ 2 := by linarith only [hre, hi]

/-- A frame close to the stretched direction remains a unit frame after
stretching. One choice works for every compatible pair of widths. -/
theorem stretch_rectangle_frame {s : ℝ} {r : ℂ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hr : ‖r‖ = 1) (hangle : |r.im| ≤ s) :
    ∃ R : ℂ, ‖R‖ = 1 ∧
      ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → Y ≤ X * s → ∀ z : ℂ,
        InRectangle z 0 r X Y →
          InRectangle (compress s⁻¹ z) 0 R (4 * X) (Y / s) := by
  let u := compress s⁻¹ (star r)
  let v := compress s⁻¹ (Complex.I * star r)
  have hru : ‖star r‖ = 1 := by simpa using hr
  have hrv : ‖Complex.I * star r‖ = 1 := by simp [hr]
  have hu1 : 1 ≤ ‖u‖ := by
    simpa only [hru] using norm_le_compress_inv hs hs1 (star r)
  have hu2 : ‖u‖ ≤ 2 := compress_inv_norm_le_two hs hru
    (by simpa only [Complex.star_def, Complex.conj_im, abs_neg] using hangle)
  have hvU : ‖v‖ ≤ s⁻¹ := by
    simpa only [hrv, mul_one] using compress_inv_norm_le hs hs1 (Complex.I * star r)
  have hu0 : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hu1)
  have hdet : (v * star u).im = s⁻¹ := compress_frame_det hr s⁻¹
  refine ⟨unitFrame u, unitFrame_norm hu0, ?_⟩
  intro X Y hX hY hYX z hz
  have hdom : Y * ‖v‖ ≤ X * ‖u‖ := by
    calc
      Y * ‖v‖ ≤ Y * s⁻¹ := mul_le_mul_of_nonneg_left hvU hY
      _ = Y / s := by ring
      _ ≤ X := (div_le_iff₀ hs).mpr hYX
      _ ≤ X * ‖u‖ := by nlinarith only [mul_le_mul_of_nonneg_left hu1 hX]
  have hb := parallelogram_frame_bounds hu0 hX hY hdom
    (by simpa only [InRectangle, sub_zero] using hz.1)
    (by simpa only [InRectangle, sub_zero] using hz.2)
  change InRectangle (compress s⁻¹ z) 0 (unitFrame u) (4 * X) (Y / s)
  unfold InRectangle
  simp only [sub_zero]
  rw [compress_decomposition hr]
  change |(((z * r).re • u + (z * r).im • v) * unitFrame u).re| ≤ 4 * X ∧
    |(((z * r).re • u + (z * r).im • v) * unitFrame u).im| ≤ Y / s
  constructor
  · exact hb.1.trans (by nlinarith only [mul_le_mul_of_nonneg_left hu2 hX])
  · apply hb.2.trans
    rw [hdet, abs_of_pos (inv_pos.mpr hs)]
    calc
      Y * s⁻¹ / ‖u‖ ≤ Y * s⁻¹ := div_le_self (by positivity) hu1
      _ = Y / s := by ring

theorem stretch_sub (s : ℝ) (Q o v z : ℂ) :
    stretch s Q o v - stretch s Q o z = compress s⁻¹ ((v - z) * Q) := by
  simp only [stretch, ← compress_sub]
  congr 1
  ring

theorem stretch_transport (s c : ℝ) (Q v₀ a₀ V A w : ℂ) :
    stretch s Q a₀ A + c • stretch s Q v₀ V - stretch s Q (a₀ + c • v₀) w =
      compress s⁻¹ ((A + c • V - w) * Q) := by
  simp only [stretch]
  rw [← compress_smul, ← compress_add, ← compress_sub]
  congr 1
  simp only [Complex.real_smul]
  ring

/-- A particle in a localized root rectangle lies in the normalized domain. -/
theorem stretch_norm_le_two {s : ℝ} {Q o v : ℂ} (hs : 0 < s)
    (hv : InRectangle v o Q 1 s) : ‖stretch s Q o v‖ ≤ 2 := by
  have hi : s⁻¹ * |((v - o) * Q).im| ≤ 1 :=
    (inv_mul_le_iff₀ hs).mpr (by simpa using hv.2)
  calc
    ‖stretch s Q o v‖ ≤ |(stretch s Q o v).re| + |(stretch s Q o v).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = |((v - o) * Q).re| + s⁻¹ * |((v - o) * Q).im| := by
      simp [stretch, abs_mul, abs_of_pos hs]
    _ ≤ 2 := by linarith only [hv.1, hi]

theorem compress_inv_norm_le_add {s C : ℝ} {z : ℂ} (hs : 0 < s)
    (hz : ‖z‖ = 1) (him : |z.im| ≤ C * s) :
    ‖compress s⁻¹ z‖ ≤ 1 + C := by
  have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans_eq hz
  have hi : s⁻¹ * |z.im| ≤ C :=
    (inv_mul_le_iff₀ hs).mpr (by simpa only [mul_comm] using him)
  calc
    ‖compress s⁻¹ z‖ ≤ |(compress s⁻¹ z).re| + |(compress s⁻¹ z).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = |z.re| + s⁻¹ * |z.im| := by simp [abs_mul, abs_of_pos hs]
    _ ≤ 1 + C := add_le_add hre hi

/-- The transformed frame does not depend on the chosen rectangle widths. -/
noncomputable def stretchedFrame (s : ℝ) (r : ℂ) : ℂ :=
  unitFrame (compress s⁻¹ (star r))

theorem stretchedFrame_norm {s : ℝ} {r : ℂ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hr : ‖r‖ = 1) : ‖stretchedFrame s r‖ = 1 := by
  apply unitFrame_norm
  apply norm_pos_iff.mp
  have hh := norm_le_compress_inv hs hs1 (star r)
  have hnorm : ‖star r‖ = 1 := by simpa using hr
  exact zero_lt_one.trans_le (hnorm ▸ hh)

theorem stretchedFrame_rectangle {s C X Y : ℝ} {r z : ℂ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hr : ‖r‖ = 1) (hangle : |r.im| ≤ C * s)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hYX : Y ≤ X * s)
    (hz : InRectangle z 0 r X Y) :
    InRectangle (compress s⁻¹ z) 0 (stretchedFrame s r) (2 * (1 + C) * X) (Y / s) := by
  let u := compress s⁻¹ (star r)
  let v := compress s⁻¹ (Complex.I * star r)
  have hru : ‖star r‖ = 1 := by simpa using hr
  have hrv : ‖Complex.I * star r‖ = 1 := by simp [hr]
  have hu1 : 1 ≤ ‖u‖ := by
    simpa only [hru] using norm_le_compress_inv hs hs1 (star r)
  have huU : ‖u‖ ≤ 1 + C := compress_inv_norm_le_add hs hru
    (by simpa only [Complex.star_def, Complex.conj_im, abs_neg] using hangle)
  have hvU : ‖v‖ ≤ s⁻¹ := by
    simpa only [hrv, mul_one] using compress_inv_norm_le hs hs1 (Complex.I * star r)
  have hu0 : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hu1)
  have hdet : (v * star u).im = s⁻¹ := compress_frame_det hr s⁻¹
  have hdom : Y * ‖v‖ ≤ X * ‖u‖ := by
    calc
      Y * ‖v‖ ≤ Y * s⁻¹ := mul_le_mul_of_nonneg_left hvU hY
      _ = Y / s := by ring
      _ ≤ X := (div_le_iff₀ hs).mpr hYX
      _ ≤ X * ‖u‖ := by nlinarith only [mul_le_mul_of_nonneg_left hu1 hX]
  have hb := parallelogram_frame_bounds hu0 hX hY hdom
    (by simpa only [InRectangle, sub_zero] using hz.1)
    (by simpa only [InRectangle, sub_zero] using hz.2)
  change InRectangle (compress s⁻¹ z) 0 (unitFrame u) (2 * (1 + C) * X) (Y / s)
  unfold InRectangle
  simp only [sub_zero]
  rw [compress_decomposition hr]
  change |(((z * r).re • u + (z * r).im • v) * unitFrame u).re| ≤ 2 * (1 + C) * X ∧
    |(((z * r).re • u + (z * r).im • v) * unitFrame u).im| ≤ Y / s
  constructor
  · exact hb.1.trans (by nlinarith only [mul_le_mul_of_nonneg_left huU hX])
  · apply hb.2.trans
    rw [hdet, abs_of_pos (inv_pos.mpr hs)]
    calc
      Y * s⁻¹ / ‖u‖ ≤ Y * s⁻¹ := div_le_self (by positivity) hu1
      _ = Y / s := by ring

end Submission.Obl.br3_particle_predictable_angle_localization
