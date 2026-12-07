-- Adapted from: here:o004
-- Source: branch x0111 (continued by x1206), commit dd08984c26f8d54b3518f64ffcbfa870ed2a13da,
-- Submission/Obl/hs304_local_exclusion/WeakProjector.lean.
-- Only namespace, own-module imports and anonymous local-instance names are changed.
-- Local instances have explicit names to avoid collisions on combined imports.
-- Earlier source credits are retained.
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.GroupWithZero.Commute
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-! Algebraic correction of idempotents with an invertible star-defect metric. -/

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated.Algebra

noncomputable section
open scoped Ring
variable {R : Type*} [Ring R] [StarRing R]

def projectorMetric (e : R) : R := 1 - (e - star e)^2

def orthogonalizedProjector (e : R) : R :=
  e * star e * Ring.inverse (projectorMetric e)

theorem projectorMetric_selfAdjoint (e : R) : IsSelfAdjoint (projectorMetric e) := by
  change star (1 - (e - star e)^2) = 1 - (e - star e)^2
  simp only [pow_two, star_sub, star_one, star_mul, star_star]
  noncomm_ring

theorem projectorMetric_mul (e : R) (he : e * e = e) :
    projectorMetric e * e = e * star e * e := by
  have hs : star e * star e = star e := by
    simpa only [star_mul] using congrArg star he
  simp only [projectorMetric, pow_two, sub_mul, mul_sub, one_mul]
  simp only [mul_assoc, he, hs]
  simp only [← mul_assoc]
  noncomm_ring

theorem mul_projectorMetric (e : R) (he : e * e = e) :
    e * projectorMetric e = e * star e * e := by
  have hs : star e * star e = star e := by
    simpa only [star_mul] using congrArg star he
  simp only [projectorMetric, pow_two, sub_mul, mul_sub, mul_one]
  simp only [mul_assoc, he, hs]
  simp only [← mul_assoc, he]
  noncomm_ring

/-- A star projection with the two absorption identities for the original idempotent. -/
theorem orthogonalizedProjector_spec (e : R) (he : e * e = e)
    (hu : IsUnit (projectorMetric e)) :
    IsStarProjection (orthogonalizedProjector e) ∧
      e * orthogonalizedProjector e = orthogonalizedProjector e ∧
      orthogonalizedProjector e * e = e := by
  let s := projectorMetric e
  let v := Ring.inverse s
  let t := e * star e
  have hsv : s * v = 1 := Ring.mul_inverse_cancel s hu
  have hstarv : star v = v := (projectorMetric_selfAdjoint e).ringInverse.star_eq
  have hstart : star t = t := by simp only [t, star_mul, star_star]
  have hve : v * e = e * v := by
    obtain ⟨u, hu'⟩ := hu
    have hc : Commute (u : R) e := by
      change (u : R) * e = e * (u : R)
      rw [hu']
      exact (projectorMetric_mul e he).trans (mul_projectorMetric e he).symm
    have hv : v = (↑u⁻¹ : R) := by
      dsimp only [v, s]
      rw [← hu', Ring.inverse_unit]
    rw [hv]
    exact hc.units_inv_left.eq
  have hveStar : v * star e = star e * v := by
    simpa only [star_mul, hstarv] using (congrArg star hve).symm
  have hvt : v * t = t * v := by
    dsimp only [t]
    calc
      _ = (v * e) * star e := by rw [mul_assoc]
      _ = (e * v) * star e := by rw [hve]
      _ = e * (v * star e) := by rw [mul_assoc]
      _ = e * (star e * v) := by rw [hveStar]
      _ = _ := by rw [mul_assoc]
  have ht2 : t * t = s * t := by
    calc
      _ = (e * star e * e) * star e := by simp only [t, mul_assoc]
      _ = (s * e) * star e := congrArg (fun z => z * star e) (projectorMetric_mul e he).symm
      _ = _ := by simp only [t, mul_assoc]
  have hte : t * e = s * e := (projectorMetric_mul e he).symm
  change IsStarProjection (t * v) ∧ e * (t * v) = t * v ∧ (t * v) * e = e
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · change (t * v) * (t * v) = t * v
    calc
      _ = (t * (v * t)) * v := by simp only [mul_assoc]
      _ = (t * (t * v)) * v := by rw [hvt]
      _ = (t * t) * (v * v) := by simp only [mul_assoc]
      _ = (s * t) * (v * v) := by rw [ht2]
      _ = (s * (t * v)) * v := by simp only [mul_assoc]
      _ = (s * (v * t)) * v := by rw [← hvt]
      _ = (s * v) * (t * v) := by simp only [mul_assoc]
      _ = _ := by rw [hsv, one_mul]
  · change star (t * v) = t * v
    simpa only [star_mul, hstarv, hstart] using hvt
  · simp only [t, ← mul_assoc, he]
  · calc
      _ = t * (v * e) := by rw [mul_assoc]
      _ = t * (e * v) := by rw [hve]
      _ = (t * e) * v := by simp only [mul_assoc]
      _ = (s * e) * v := by rw [hte]
      _ = s * (e * v) := by rw [mul_assoc]
      _ = s * (v * e) := by rw [← hve]
      _ = (s * v) * e := by rw [mul_assoc]
      _ = e := by rw [hsv, one_mul]

/-- Any ring map identifying an idempotent with its star preserves its corrected value. -/
theorem map_orthogonalizedProjector {S : Type*} [Ring S] (φ : R →+* S)
    (e : R) (he : e * e = e) (hu : IsUnit (projectorMetric e))
    (hstar : φ (star e) = φ e) : φ (orthogonalizedProjector e) = φ e := by
  have hs : φ (projectorMetric e) = 1 := by
    simp only [projectorMetric, pow_two, map_sub, map_one, map_mul, hstar,
      sub_self, mul_zero, sub_zero]
  have hv : φ (Ring.inverse (projectorMetric e)) = 1 := by
    have h := congrArg φ (Ring.mul_inverse_cancel (projectorMetric e) hu)
    simpa only [map_mul, map_one, hs, one_mul] using h
  simpa only [orthogonalizedProjector, map_mul, hstar, hv, mul_one] using congrArg φ he

theorem orthogonalizedProjector_eq_self (e : R) (he : e * e = e)
    (hs : IsSelfAdjoint e) : orthogonalizedProjector e = e := by
  simp [orthogonalizedProjector, projectorMetric, hs.star_eq, he]

theorem orthogonalizedProjector_zero : orthogonalizedProjector (0 : R) = 0 := by
  simp [orthogonalizedProjector]

theorem orthogonalizedProjector_one : orthogonalizedProjector (1 : R) = 1 := by
  simp [orthogonalizedProjector, projectorMetric]

end
end Submission.Obl.hs304_concrete_character_measures.Evaluated.Algebra
