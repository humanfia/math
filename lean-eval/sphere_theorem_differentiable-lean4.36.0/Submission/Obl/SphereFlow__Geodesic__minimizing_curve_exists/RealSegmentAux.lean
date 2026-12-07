import Mathlib

open Set

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

/-- Every point of a nondegenerate closed interval has another interval point arbitrarily
nearby, including at the endpoints. -/
theorem exists_nearby_interval_point {L t ε : ℝ} (hL : 0 < L) (ht : t ∈ Icc 0 L)
    (hε : 0 < ε) : ∃ s ∈ Icc 0 L, s ≠ t ∧ |s - t| < ε := by
  by_cases ht0 : t = 0
  · subst t
    let s := min L (ε / 2)
    have hs : 0 < s := lt_min hL (half_pos hε)
    refine ⟨s, ⟨hs.le, min_le_left _ _⟩, hs.ne', ?_⟩
    rw [sub_zero, abs_of_pos hs]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    let d := min t (ε / 2)
    have hd : 0 < d := lt_min htpos (half_pos hε)
    have hdt : d ≤ t := min_le_left _ _
    refine ⟨t - d, ⟨by linarith, by linarith [ht.2]⟩, by linarith, ?_⟩
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos hd]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)

/-- Away from its center, absolute distance is affine on a neighborhood, with slope 1 or -1. -/
theorem exists_signed_distance_neighborhood {p s : ℝ} (hne : p ≠ s) :
    ∃ δ > 0, ∃ a : ℝ, a ^ 2 = 1 ∧ ∀ t, |t - p| < δ →
      t ≠ s ∧ |t - s| = |p - s| + a * (t - p) := by
  rcases lt_or_gt_of_ne hne with hps | hsp
  · refine ⟨(s - p) / 2, half_pos (sub_pos.mpr hps), -1, by norm_num, ?_⟩
    intro t ht
    have htp := (abs_lt.mp ht).2
    have hts : t < s := by linarith
    refine ⟨hts.ne, ?_⟩
    rw [abs_of_neg (sub_neg.mpr hts), abs_of_neg (sub_neg.mpr hps)]
    ring
  · refine ⟨(p - s) / 2, half_pos (sub_pos.mpr hsp), 1, by norm_num, ?_⟩
    intro t ht
    have hpt := (abs_lt.mp ht).1
    have hst : s < t := by linarith
    refine ⟨hst.ne', ?_⟩
    rw [abs_of_pos (sub_pos.mpr hst), abs_of_pos (sub_pos.mpr hsp)]
    ring

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
