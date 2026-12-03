/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/StripCoordinateGeometry.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3OriginalMiddle.StripParameterGeometry

namespace Submission.Lib.BR3OriginalMiddle

/-- Along-strip motion of the middle coordinate transfers X exactly. -/
theorem strip_parallel_label_change (u v X Y W c0 r0 c1 r1 : ℝ) :
    stripAlong u v 0 0 (Y + c1 * X) (W + r1 * X) =
      stripAlong u v 0 0 (Y + c0 * X) (W + r0 * X) +
        stripAlong u v c0 r0 c1 r1 * X := by
  unfold stripAlong
  ring

theorem strip_perpendicular_label_change (u v X Y W c0 r0 c1 r1 : ℝ) :
    stripNormal u v 0 0 (Y + c1 * X) (W + r1 * X) =
      stripNormal u v 0 0 (Y + c0 * X) (W + r0 * X) +
        stripNormal u v c0 r0 c1 r1 * X := by
  unfold stripNormal
  ring

/-- In a finest-scale strip, perpendicular invariance has only a
finest-scale error. The label-pair separation is not inverted here. -/
theorem strip_perpendicular_label_change_bound {u v X Y W c0 r0 c1 r1 cA rA w : ℝ}
    (hw : 0 ≤ w) (hX : |X| ≤ 1 / 4)
    (h0 : |stripNormal u v cA rA c0 r0| ≤ w)
    (h1 : |stripNormal u v cA rA c1 r1| ≤ w) :
    |stripNormal u v 0 0 (Y + c1 * X) (W + r1 * X) -
      stripNormal u v 0 0 (Y + c0 * X) (W + r0 * X)| ≤ w / 2 := by
  rw [strip_perpendicular_label_change, add_sub_cancel_left, abs_mul]
  have h := mul_le_mul (strip_chord_normal_bound h0 h1) hX (abs_nonneg X)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hw)
  exact h.trans_eq (by ring)

/-- The tied Z shear is a scalar projection of the parallel middle
coordinate, once X and its perpendicular coordinate have been fixed. -/
theorem strip_rotated_shear_z {u v : ℝ} (hunit : u ^ 2 + v ^ 2 = 1)
    (X Y W Z dc dr : ℝ) :
    Z + dc * W + dr * Y + dc * dr * X =
      Z + stripFlip u v dc dr * stripAlong u v 0 0 Y W +
        (v * dr - u * dc) * stripNormal u v 0 0 Y W + dc * dr * X := by
  have hY := strip_inverse_time hunit 0 0 Y W
  have hW := strip_inverse_normal hunit 0 0 Y W
  simp only [sub_zero] at hY hW
  calc
    _ = Z + dc * (v * stripAlong u v 0 0 Y W - u * stripNormal u v 0 0 Y W) +
        dr * (u * stripAlong u v 0 0 Y W + v * stripNormal u v 0 0 Y W) + dc * dr * X := by rw [hW, hY]
    _ = _ := by unfold stripFlip; ring

theorem strip_rotated_slope_bound {u v dc dr : ℝ}
    (hunit : u ^ 2 + v ^ 2 = 1) (hc : |dc| ≤ 1 / 2) (hr : |dr| ≤ 1 / 2) :
    |stripFlip u v dc dr| ≤ 1 ∧ |v * dr - u * dc| ≤ 1 := by
  have hu := (strip_unit_abs hunit).1
  have hv := (strip_unit_abs hunit).2
  constructor
  · unfold stripFlip
    calc
      _ ≤ |v| * |dc| + |u| * |dr| := by simpa only [abs_mul] using abs_add_le (v * dc) (u * dr)
      _ ≤ 1 * (1 / 2) + 1 * (1 / 2) := add_le_add
        (mul_le_mul hv hc (abs_nonneg _) (by norm_num))
        (mul_le_mul hu hr (abs_nonneg _) (by norm_num))
      _ = 1 := by norm_num
  · calc
      _ ≤ |v| * |dr| + |u| * |dc| := by simpa only [abs_mul] using abs_sub (v * dr) (u * dc)
      _ ≤ 1 * (1 / 2) + 1 * (1 / 2) := add_le_add
        (mul_le_mul hv hr (abs_nonneg _) (by norm_num))
        (mul_le_mul hu hc (abs_nonneg _) (by norm_num))
      _ = 1 := by norm_num

theorem strip_rotated_coordinates_bound {u v Y W : ℝ}
    (hunit : u ^ 2 + v ^ 2 = 1) (hY : |Y| ≤ 1 / 2) (hW : |W| ≤ 1 / 2) :
    |stripAlong u v 0 0 Y W| ≤ 1 ∧ |stripNormal u v 0 0 Y W| ≤ 1 := by
  have hu := (strip_unit_abs hunit).1
  have hv := (strip_unit_abs hunit).2
  constructor
  · exact strip_along_abs_le_one hunit (by simpa only [sub_zero] using hY)
      (by simpa only [sub_zero] using hW)
  · unfold stripNormal
    simp only [sub_zero]
    calc
      _ ≤ |v| * |Y| + |u| * |W| := by simpa only [abs_mul] using abs_sub (v * Y) (u * W)
      _ ≤ 1 * (1 / 2) + 1 * (1 / 2) := add_le_add
        (mul_le_mul hv hY (abs_nonneg _) (by norm_num))
        (mul_le_mul hu hW (abs_nonneg _) (by norm_num))
      _ = 1 := by norm_num

/-- Conditioning on finite X and N bins is sufficient: the remaining
shear differs from a scalar projection by at most two finest meshes. -/
theorem strip_sliced_projection_error {u v X Y W Z dc dr x0 n0 ρ : ℝ}
    (hunit : u ^ 2 + v ^ 2 = 1) (hρ : 0 ≤ ρ)
    (hc : |dc| ≤ 1 / 2) (hr : |dr| ≤ 1 / 2)
    (hX : |X - x0| ≤ ρ) (hN : |stripNormal u v 0 0 Y W - n0| ≤ ρ) :
    |(Z + dc * W + dr * Y + dc * dr * X) -
      (Z + stripFlip u v dc dr * stripAlong u v 0 0 Y W +
        (v * dr - u * dc) * n0 + dc * dr * x0)| ≤ 2 * ρ := by
  have hb := (strip_rotated_slope_bound hunit hc hr).2
  have hprod : |dc * dr| ≤ 1 / 4 := by
    rw [abs_mul]
    have h := mul_le_mul hc hr (abs_nonneg dr) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    norm_num at h
    exact h
  have heq : (Z + dc * W + dr * Y + dc * dr * X) -
      (Z + stripFlip u v dc dr * stripAlong u v 0 0 Y W +
        (v * dr - u * dc) * n0 + dc * dr * x0) =
      (v * dr - u * dc) * (stripNormal u v 0 0 Y W - n0) + dc * dr * (X - x0) := by
    rw [strip_rotated_shear_z hunit]
    ring
  have h1 : |v * dr - u * dc| * |stripNormal u v 0 0 Y W - n0| ≤ ρ :=
    (mul_le_mul_of_nonneg_left hN (abs_nonneg _)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb hρ)
  have h2 : |dc * dr| * |X - x0| ≤ (1 / 4) * ρ :=
    (mul_le_mul_of_nonneg_left hX (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right hprod hρ)
  rw [heq]
  calc
    _ ≤ |v * dr - u * dc| * |stripNormal u v 0 0 Y W - n0| + |dc * dr| * |X - x0| := by
      simpa only [abs_mul] using abs_add_le
        ((v * dr - u * dc) * (stripNormal u v 0 0 Y W - n0)) (dc * dr * (X - x0))
    _ ≤ ρ + (1 / 4) * ρ := add_le_add h1 h2
    _ ≤ 2 * ρ := by linarith only [hρ]

end Submission.Lib.BR3OriginalMiddle
