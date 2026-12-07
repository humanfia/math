/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/StripParameterGeometry.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Mathlib

namespace Submission.Lib.BR3OriginalMiddle

def stripNormal (u v c0 r0 c r : ℝ) : ℝ := v * (c - c0) - u * (r - r0)

def stripAlong (u v c0 r0 c r : ℝ) : ℝ := u * (c - c0) + v * (r - r0)

def stripFlip (u v c r : ℝ) : ℝ := v * c + u * r

theorem strip_unit_abs {u v : ℝ} (hunit : u ^ 2 + v ^ 2 = 1) : |u| ≤ 1 ∧ |v| ≤ 1 := by
  constructor
  · nlinarith [sq_abs u, sq_nonneg v, abs_nonneg u]
  · nlinarith [sq_abs v, sq_nonneg u, abs_nonneg v]

theorem strip_other_component_large {u v : ℝ} (hunit : u ^ 2 + v ^ 2 = 1)
    (hu : |u| ≤ 1 / 2) : 1 / 2 ≤ |v| := by
  have hu2 : |u| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
  by_contra hv
  have hv2 : |v| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg v) (le_of_not_ge hv) 2
  nlinarith [sq_abs u, sq_abs v]

theorem strip_inverse_time {u v : ℝ} (hunit : u ^ 2 + v ^ 2 = 1)
    (c0 r0 c r : ℝ) :
    u * stripAlong u v c0 r0 c r + v * stripNormal u v c0 r0 c r = c - c0 := by
  calc
    _ = (u ^ 2 + v ^ 2) * (c - c0) := by unfold stripAlong stripNormal; ring
    _ = _ := by rw [hunit, one_mul]

theorem strip_inverse_normal {u v : ℝ} (hunit : u ^ 2 + v ^ 2 = 1)
    (c0 r0 c r : ℝ) :
    v * stripAlong u v c0 r0 c r - u * stripNormal u v c0 r0 c r = r - r0 := by
  calc
    _ = (u ^ 2 + v ^ 2) * (r - r0) := by unfold stripAlong stripNormal; ring
    _ = _ := by rw [hunit, one_mul]

theorem strip_along_abs_le_one {u v c0 r0 c r : ℝ}
    (hunit : u ^ 2 + v ^ 2 = 1) (hc : |c - c0| ≤ 1 / 2) (hr : |r - r0| ≤ 1 / 2) :
    |stripAlong u v c0 r0 c r| ≤ 1 := by
  have hu := (strip_unit_abs hunit).1
  have hv := (strip_unit_abs hunit).2
  unfold stripAlong
  calc
    _ ≤ |u| * |c - c0| + |v| * |r - r0| := by simpa only [abs_mul] using abs_add_le (u * (c - c0)) (v * (r - r0))
    _ ≤ 1 * (1 / 2) + 1 * (1 / 2) := add_le_add
      (mul_le_mul hu hc (abs_nonneg _) (by norm_num))
      (mul_le_mul hv hr (abs_nonneg _) (by norm_num))
    _ = 1 := by norm_num

/-- A unit-direction strip in the bounded parameter square is close
to its time and normal centers when the corresponding direction
component is small. -/
theorem strip_near_axis_bounds {u v c0 r0 c r w : ℝ}
    (hunit : u ^ 2 + v ^ 2 = 1) (hw : 0 ≤ w)
    (hc : |c - c0| ≤ 1 / 2) (hr : |r - r0| ≤ 1 / 2)
    (hstrip : |stripNormal u v c0 r0 c r| ≤ w) :
    |c - c0| ≤ |u| + w ∧ |r - r0| ≤ |v| + w := by
  have hu := (strip_unit_abs hunit).1
  have hv := (strip_unit_abs hunit).2
  have ha := strip_along_abs_le_one hunit hc hr
  have hU : |u| * |stripNormal u v c0 r0 c r| ≤ w :=
    (mul_le_mul_of_nonneg_left hstrip (abs_nonneg u)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu hw)
  have hV : |v| * |stripNormal u v c0 r0 c r| ≤ w :=
    (mul_le_mul_of_nonneg_left hstrip (abs_nonneg v)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv hw)
  constructor
  · calc
      _ = |u * stripAlong u v c0 r0 c r + v * stripNormal u v c0 r0 c r| := by rw [strip_inverse_time hunit]
      _ ≤ |u| * |stripAlong u v c0 r0 c r| + |v| * |stripNormal u v c0 r0 c r| :=
        by simpa only [abs_mul] using abs_add_le (u * stripAlong u v c0 r0 c r) (v * stripNormal u v c0 r0 c r)
      _ ≤ |u| * 1 + w := add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg u)) hV
      _ = _ := by ring
  · calc
      _ = |v * stripAlong u v c0 r0 c r - u * stripNormal u v c0 r0 c r| := by rw [strip_inverse_normal hunit]
      _ ≤ |v| * |stripAlong u v c0 r0 c r| + |u| * |stripNormal u v c0 r0 c r| :=
        by simpa only [abs_mul] using abs_sub (v * stripAlong u v c0 r0 c r) (u * stripNormal u v c0 r0 c r)
      _ ≤ |v| * 1 + w := add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg v)) hU
      _ = _ := by ring

/-- A short interval along a thin strip lies in a comparably short
time-coordinate interval. No component of the strip direction is inverted. -/
theorem strip_along_controls_time {u v c0 r0 c r t w ℓ : ℝ}
    (hunit : u ^ 2 + v ^ 2 = 1) (hw : 0 ≤ w) (hℓ : 0 ≤ ℓ)
    (hstrip : |stripNormal u v c0 r0 c r| ≤ w)
    (halong : |stripAlong u v c0 r0 c r - t| ≤ ℓ) :
    |c - (c0 + u * t)| ≤ ℓ + w := by
  have hu := (strip_unit_abs hunit).1
  have hv := (strip_unit_abs hunit).2
  have heq : c - (c0 + u * t) =
      u * (stripAlong u v c0 r0 c r - t) + v * stripNormal u v c0 r0 c r := by
    calc
      _ = (c - c0) - u * t := by ring
      _ = (u * stripAlong u v c0 r0 c r + v * stripNormal u v c0 r0 c r) - u * t := by
        rw [strip_inverse_time hunit]
      _ = _ := by ring
  have h1 : |u| * |stripAlong u v c0 r0 c r - t| ≤ ℓ :=
    (mul_le_mul_of_nonneg_left halong (abs_nonneg u)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu hℓ)
  have h2 : |v| * |stripNormal u v c0 r0 c r| ≤ w :=
    (mul_le_mul_of_nonneg_left hstrip (abs_nonneg v)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv hw)
  rw [heq]
  exact (abs_add_le _ _).trans (by simpa only [abs_mul] using add_le_add h1 h2)

/-- The flipped strip coordinate controls time with only the inverse
normal component of the direction. This is the scalar third slope. -/
theorem strip_flip_controls_time {u v c0 r0 c r t w ℓ : ℝ}
    (hv : 0 < |v|) (hstrip : |stripNormal u v c0 r0 c r| ≤ w)
    (hflip : |stripFlip u v c r - t| ≤ ℓ) :
    |c - (t + v * c0 - u * r0) / (2 * v)| ≤ (ℓ + w) / (2 * |v|) := by
  have hv0 : v ≠ 0 := abs_pos.mp hv
  have heq : c - (t + v * c0 - u * r0) / (2 * v) =
      ((stripFlip u v c r - t) + stripNormal u v c0 r0 c r) / (2 * v) := by
    unfold stripFlip stripNormal
    field_simp [hv0] <;> ring
  rw [heq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hflip hstrip))
    (mul_nonneg (by norm_num) hv.le)

theorem strip_chord_normal_bound {u v c0 r0 cA rA cB rB w : ℝ}
    (hA : |stripNormal u v c0 r0 cA rA| ≤ w)
    (hB : |stripNormal u v c0 r0 cB rB| ≤ w) :
    |stripNormal u v cA rA cB rB| ≤ 2 * w := by
  have heq : stripNormal u v cA rA cB rB =
      stripNormal u v c0 r0 cB rB - stripNormal u v c0 r0 cA rA := by
    unfold stripNormal
    ring
  rw [heq]
  exact (abs_sub _ _).trans ((add_le_add hB hA).trans_eq (by ring))

theorem strip_flip_self_lower {u v b : ℝ} (hb : 0 ≤ b) (hu : b ≤ |u|) (hv : b ≤ |v|) :
    2 * b ^ 2 ≤ |stripFlip u v u v| := by
  have hprod := mul_le_mul hu hv hb (abs_nonneg u)
  have heq : stripFlip u v u v = 2 * (u * v) := by unfold stripFlip; ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
  nlinarith only [hprod]

end Submission.Lib.BR3OriginalMiddle
