/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AffineGridGeometry.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AffineGridGeometry.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, commit 37ddd2fec19599754657153d7dff734bcc25bd10.
Source: Submission/Obl/br3_transport_of_cap_bounds/AffineGridGeometry.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AffineBlockCoordinates

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

/-- The left endpoint error for a scalar grid with an arbitrary positive
width. No bound on the location of its cells is needed. -/
lemma scalarGridPoint_error {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |x - s * (⌊x / s⌋ : ℝ)| ≤ s := by
  have hlo := Int.floor_le (x / s)
  have hhi := Int.lt_floor_add_one (x / s)
  have hlo' := (le_div_iff₀ hs).mp hlo
  have hhi' := (div_lt_iff₀ hs).mp hhi
  rw [abs_of_nonneg (by nlinarith only [hlo'] : 0 ≤ x - s * (⌊x / s⌋ : ℝ))]
  nlinarith only [hhi']

/-- Two grids related by a known translation and dilation predict one
another. The errors depend only on the mesh ratio and rounding error,
and not on the origin or the integer labels. -/
lemma affineGrid_prediction_errors {s t w x y o : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hw : 0 < w) (E C : ℕ)
    (herror : |y - (x - o) / w| ≤ (E : ℝ) * t)
    (hlower : s ≤ w * t) (hupper : w * t ≤ (C : ℝ) * s) :
    |y / t - ((s * (⌊x / s⌋ : ℝ) - o) / w) / t| ≤ (E + 1 : ℕ) ∧
      |x / s - (o + w * t * (⌊y / t⌋ : ℝ)) / s| ≤ ((E + 1) * C : ℕ) := by
  have hx := scalarGridPoint_error hs x
  have hy := scalarGridPoint_error ht y
  have hforward : |(x - o) / w - (s * (⌊x / s⌋ : ℝ) - o) / w| ≤ t := by
    rw [← sub_div, show x - o - (s * (⌊x / s⌋ : ℝ) - o) =
      x - s * (⌊x / s⌋ : ℝ) by ring, abs_div, abs_of_pos hw]
    exact (div_le_iff₀ hw).mpr (hx.trans (by nlinarith only [hlower]))
  have hforward' : |y - (s * (⌊x / s⌋ : ℝ) - o) / w| ≤ ((E : ℝ) + 1) * t := by
    calc
      _ ≤ |y - (x - o) / w| + |(x - o) / w -
          (s * (⌊x / s⌋ : ℝ) - o) / w| := abs_sub_le _ _ _
      _ ≤ (E : ℝ) * t + t := add_le_add herror hforward
      _ = _ := by ring
  have hback : |x - (o + w * y)| ≤ (E : ℝ) * w * t := by
    have heq : x - (o + w * y) = -w * (y - (x - o) / w) := by
      field_simp <;> ring
    rw [heq, abs_mul, abs_neg, abs_of_pos hw]
    exact (mul_le_mul_of_nonneg_left herror hw.le).trans_eq (by ring)
  have hback' : |x - (o + w * t * (⌊y / t⌋ : ℝ))| ≤
      ((E : ℝ) + 1) * w * t := by
    calc
      _ ≤ |x - (o + w * y)| +
          |o + w * y - (o + w * t * (⌊y / t⌋ : ℝ))| := abs_sub_le _ _ _
      _ = |x - (o + w * y)| + w * |y - t * (⌊y / t⌋ : ℝ)| := by
        rw [show o + w * y - (o + w * t * (⌊y / t⌋ : ℝ)) =
          w * (y - t * (⌊y / t⌋ : ℝ)) by ring, abs_mul, abs_of_pos hw]
      _ ≤ (E : ℝ) * w * t + w * t :=
        add_le_add hback (mul_le_mul_of_nonneg_left hy hw.le)
      _ = _ := by ring
  constructor
  · rw [← sub_div, abs_div, abs_of_pos ht]
    exact (div_le_iff₀ ht).mpr (by simpa only [Nat.cast_add, Nat.cast_one] using hforward')
  · rw [← sub_div, abs_div, abs_of_pos hs]
    apply (div_le_iff₀ hs).mpr
    calc
      _ ≤ ((E : ℝ) + 1) * w * t := hback'
      _ = ((E : ℝ) + 1) * (w * t) := by ring
      _ ≤ ((E : ℝ) + 1) * ((C : ℝ) * s) :=
        mul_le_mul_of_nonneg_left hupper (by positivity)
      _ = _ := by push_cast; ring

lemma affineGrid_floor_predictions {s t w x y o : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hw : 0 < w) (E C : ℕ)
    (herror : |y - (x - o) / w| ≤ (E : ℝ) * t)
    (hlower : s ≤ w * t) (hupper : w * t ≤ (C : ℝ) * s) :
    |⌊y / t⌋ - ⌊((s * (⌊x / s⌋ : ℝ) - o) / w) / t⌋| ≤ (E + 1 : ℕ) ∧
      |⌊x / s⌋ - ⌊(o + w * t * (⌊y / t⌋ : ℝ)) / s⌋| ≤ ((E + 1) * C : ℕ) := by
  obtain ⟨hf, hb⟩ := affineGrid_prediction_errors hs ht hw E C herror hlower hupper
  constructor
  · have h := Finset.mem_Icc.mp (floor_mem_integer_neighbors (E + 1) hf)
    rw [abs_le]
    constructor <;> omega
  · have h := Finset.mem_Icc.mp (floor_mem_integer_neighbors ((E + 1) * C) hb)
    rw [abs_le]
    constructor <;> omega

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
