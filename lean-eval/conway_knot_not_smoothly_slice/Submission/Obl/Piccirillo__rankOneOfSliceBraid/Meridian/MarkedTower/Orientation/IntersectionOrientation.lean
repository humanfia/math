-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/IntersectionOrientation.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/IntersectionOrientation.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/IntersectionOrientation.lean.
import Mathlib

/-! Directions at the edges of two transverse, oriented piecewise affine sheets. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Matrix
open scoped Matrix

/-- In the triangle with oriented edge vector `u` and third vertex vector
`w`, a displacement away from that edge has barycentric increment `b`.
Cutting by a plane with normal `n` determines the full displacement. -/
theorem triangle_cut_tangent (u w n d : Fin 3 → ℝ) {a b : ℝ}
    (barycentric : d = a • u + b • w) (level : d ⬝ᵥ n = 0) (transverse : u ⬝ᵥ n ≠ 0) :
    d = (b / (u ⬝ᵥ n)) • ((u ⨯₃ w) ⨯₃ n) := by
  rw [barycentric, add_dotProduct, smul_dotProduct, smul_dotProduct] at level
  change a * (u ⬝ᵥ n) + b * (w ⬝ᵥ n) = 0 at level
  rw [cross_cross_eq_smul_sub_smul, smul_sub, smul_smul, smul_smul,
    div_mul_cancel₀ b transverse]
  have coeff : b / (u ⬝ᵥ n) * (w ⬝ᵥ n) = -a := by
    field_simp [transverse]
    linarith
  rw [coeff, neg_smul, sub_neg_eq_add, add_comm, ← barycentric]

/-- For a segment leaving an edge into its incident triangle, the sign of
the oriented intersection is exactly the crossing sign of that edge through
the other sheet's plane. The two faces incident at an edge orient it in
opposite directions. -/
theorem triangle_cut_direction (u w n d : Fin 3 → ℝ) {a b : ℝ}
    (barycentric : d = a • u + b • w) (enters : 0 < b) (nonzero : d ≠ 0)
    (level : d ⬝ᵥ n = 0) (transverse : u ⬝ᵥ n ≠ 0) :
    0 < d ⬝ᵥ ((u ⨯₃ w) ⨯₃ n) ↔ 0 < u ⬝ᵥ n := by
  let v := (u ⨯₃ w) ⨯₃ n
  have h : d = (b / (u ⬝ᵥ n)) • v := triangle_cut_tangent u w n d barycentric level transverse
  have hv : v ≠ 0 := fun h0 => nonzero (by simp [h, h0])
  have normpos : 0 < v ⬝ᵥ v := by
    have hn : v ⬝ᵥ v ≠ 0 := mt dotProduct_self_eq_zero.mp hv
    have hnon : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
    exact lt_of_le_of_ne hnon hn.symm
  change 0 < d ⬝ᵥ v ↔ _
  rw [h, smul_dotProduct]
  change 0 < (b / (u ⬝ᵥ n)) * (v ⬝ᵥ v) ↔ _
  rw [mul_pos_iff_of_pos_right normpos, div_pos_iff_of_pos_left enters]

/-- The two small segments issuing from a transverse edge crossing have
opposite intersection signs, even when the incident faces are folded. -/
theorem incident_triangle_signs (u w v n d e : Fin 3 → ℝ) {a b c k : ℝ}
    (first : d = a • u + b • w) (second : e = c • (-u) + k • v)
    (in₁ : 0 < b) (in₂ : 0 < k) (dne : d ≠ 0) (ene : e ≠ 0)
    (hd : d ⬝ᵥ n = 0) (he : e ⬝ᵥ n = 0) (transverse : u ⬝ᵥ n ≠ 0) :
    (0 < d ⬝ᵥ ((u ⨯₃ w) ⨯₃ n)) ↔ ¬ 0 < e ⬝ᵥ (((-u) ⨯₃ v) ⨯₃ n) := by
  have negtrans : (-u) ⬝ᵥ n ≠ 0 := by simpa only [neg_dotProduct, neg_ne_zero] using transverse
  rw [triangle_cut_direction u w n d first in₁ dne hd transverse,
    triangle_cut_direction (-u) v n e second in₂ ene he negtrans, neg_dotProduct]
  rcases lt_or_gt_of_ne transverse with h | h <;> simp [h, h.le]

/-- Exchanging the two oriented sheets reverses the sign on a fixed
physical segment. -/
theorem exchange_intersection_sign (d n m : Fin 3 → ℝ) :
    d ⬝ᵥ (m ⨯₃ n) = -(d ⬝ᵥ (n ⨯₃ m)) := by
  rw [← cross_anticomm n m, dotProduct_neg]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
