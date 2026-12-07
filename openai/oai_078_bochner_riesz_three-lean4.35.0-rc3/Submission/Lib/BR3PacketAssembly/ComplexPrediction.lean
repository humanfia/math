/-
Adapted from: here:o033
-/

import Submission.Lib.BR3Transport
import Submission.Lib.BR3PacketFinite.Prediction

/-!
Predicting a fine normal coordinate directly from the unit complex aperture
frames of the frozen transport statement. Only the sine between unoriented
frames is used; no choice of a sign for a nearby normal is required.
-/

namespace Submission.Lib.BR3PacketAssembly

/-- The observed narrow component of an aperture, corrected by the known
coarse velocity center, predicts a normal component in a nearby frame. -/
theorem complex_normal_prediction_error
    {v ref center r s : ℂ} {B A theta : ℝ}
    (hr : ‖r‖ = 1) (hs : ‖s‖ = 1)
    (hangle : |(r / s).im| ≤ theta) (hresidual : ‖v - ref‖ ≤ B)
    (haperture : |((v - center) * s).im| ≤ A) :
    |((v - ref) * r).im - ((center - ref) * s).im * (r / s).re| ≤ B * theta + A := by
  let q := r / s
  let x : ℂ := ⟨((v - ref) * s).re, ((v - center) * s).im⟩
  have hq : ‖q‖ = 1 := by simp [q, hr, hs]
  have hsne : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  have hxre : |x.re| ≤ B := by
    change |((v - ref) * s).re| ≤ B
    calc
      _ ≤ ‖(v - ref) * s‖ := Complex.abs_re_le_norm _
      _ = ‖v - ref‖ := by rw [norm_mul, hs, mul_one]
      _ ≤ _ := hresidual
  have hxrot := (Submission.Lib.BR3Transport.rotated_rectangle_bounds (x := x) (s := q)
    ((Complex.abs_re_le_norm q).trans_eq hq)
    ((Complex.abs_im_le_norm q).trans_eq hq) hangle hxre haperture).2
  have hmul : (v - ref) * r = ((v - ref) * s) * q := by
    dsimp [q]
    field_simp [hsne]
  have hsub : ((v - ref) * s).im - ((center - ref) * s).im =
      ((v - center) * s).im := by
    rw [← Complex.sub_im, ← sub_mul]
    congr 1
    ring
  have hid : ((v - ref) * r).im - ((center - ref) * s).im * q.re = (x * q).im := by
    calc
      _ = ((v - ref) * s).re * q.im +
          (((v - ref) * s).im - ((center - ref) * s).im) * q.re := by
        rw [hmul, Complex.mul_im]
        ring
      _ = ((v - ref) * s).re * q.im + ((v - center) * s).im * q.re := by rw [hsub]
      _ = _ := by
        change _ = x.re * q.im + x.im * q.re
        rfl
  change |((v - ref) * r).im - ((center - ref) * s).im * q.re| ≤ _
  rw [hid]
  exact hxrot

/-- The actual complex aperture data determine the incoming fine bin up to
a bounded integer list. The factors e^h and e^(u-h) cancel exactly. -/
theorem complex_normal_bin_prediction
    {v ref center r s : ℂ} {e h u Cn Cr Cv : ℝ} {N : ℕ}
    (he : 0 < e) (hr : ‖r‖ = 1) (hs : ‖s‖ = 1)
    (hbudget : Cr * Cn + Cv ≤ (N : ℝ))
    (hangle : |(r / s).im| ≤ Cn * e ^ h)
    (hresidual : ‖v - ref‖ ≤ Cr * e ^ (u - h))
    (haperture : |((v - center) * s).im| ≤ Cv * e ^ u) :
    |⌊((v - ref) * r).im / e ^ u⌋ -
      ⌊(((center - ref) * s).im * (r / s).re) / e ^ u⌋| ≤ (N : ℤ) + 1 := by
  have hpow : e ^ (u - h) * e ^ h = e ^ u := by
    rw [← Real.rpow_add he]
    congr 1
    ring
  apply Submission.Lib.BR3PacketFinite.scaled_floor_prediction_error
    (Real.rpow_pos_of_pos he u)
  calc
    _ ≤ (Cr * e ^ (u - h)) * (Cn * e ^ h) + Cv * e ^ u :=
      complex_normal_prediction_error hr hs hangle hresidual haperture
    _ = (Cr * Cn + Cv) * e ^ u := by
      calc
        _ = Cr * Cn * (e ^ (u - h) * e ^ h) + Cv * e ^ u := by ring
        _ = _ := by rw [hpow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (Real.rpow_pos_of_pos he u).le

/-- The exact candidate velocity supplies the other fine-bin prediction;
the same coarse center and frame are used on both sides. -/
theorem complex_candidate_bin_prediction
    {v v' ref r : ℂ} {scale : ℝ} {N : ℕ}
    (hscale : 0 < scale) (hr : ‖r‖ = 1) (hnear : ‖v - v'‖ ≤ (N : ℝ) * scale) :
    |⌊((v - ref) * r).im / scale⌋ - ⌊((v' - ref) * r).im / scale⌋| ≤ (N : ℤ) + 1 := by
  apply Submission.Lib.BR3PacketFinite.scaled_floor_prediction_error hscale
  have hsub : (v - ref) * r - (v' - ref) * r = (v - v') * r := by ring
  rw [← Complex.sub_im, hsub]
  calc
    _ ≤ ‖(v - v') * r‖ := Complex.abs_im_le_norm _
    _ = ‖v - v'‖ := by rw [norm_mul, hr, mul_one]
    _ ≤ _ := hnear

end Submission.Lib.BR3PacketAssembly
