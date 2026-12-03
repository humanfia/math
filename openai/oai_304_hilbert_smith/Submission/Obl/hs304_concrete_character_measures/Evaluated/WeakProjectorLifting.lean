-- Adapted from: here:o004
-- Source: branch x0111 (continued by x1206), commit dd08984c26f8d54b3518f64ffcbfa870ed2a13da,
-- Submission/Obl/hs304_local_exclusion/WeakProjectorLifting.lean.
-- Only namespace, own-module imports and anonymous local-instance names are changed.
-- Local instances have explicit names to avoid collisions on combined imports.
-- Earlier source credits are retained.
import Submission.Obl.hs304_concrete_character_measures.Evaluated.WeakProjector
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Nilpotent.Basic

set_option autoImplicit false

/-! Orthogonal self-adjoint lifts over a ring map with nil kernel. -/

namespace Submission.Obl.hs304_concrete_character_measures.Evaluated.Algebra

noncomputable section

variable {R S : Type*} [Ring R] [StarRing R] [Ring S]

/-- A nil kernel makes the metric of an evaluated self-adjoint element invertible. -/
theorem projectorMetric_isUnit_of_nilpotent_ker (φ : R →+* S)
    (hn : ∀ x : R, φ x = 0 → IsNilpotent x)
    (e : R) (hs : φ (star e) = φ e) : IsUnit (projectorMetric e) := by
  have h : φ (1 - projectorMetric e) = 0 := by
    simp only [projectorMetric, map_sub, map_one, map_pow, hs, sub_self,
      zero_pow (by decide : 2 ≠ 0), sub_zero]
  simpa only [sub_sub_cancel] using (hn _ h).isUnit_one_sub

/-- A self-adjoint lift of an idempotent can be chosen orthogonal to a prescribed
star projection. The polynomial correction is the pinned idempotent-lifting lemma. -/
theorem exists_orthogonal_starProjection_lift (φ : R →+* S)
    (hn : ∀ x : R, φ x = 0 → IsNilpotent x)
    (p : R) (hp : IsStarProjection p) (x : R)
    (hx : φ (star x) = φ x) (hi : IsIdempotentElem (φ x))
    (hpx : φ p * φ x = 0) (hxp : φ x * φ p = 0) :
    ∃ q : R, IsStarProjection q ∧ φ q = φ x ∧ p * q = 0 ∧ q * p = 0 := by
  let a := (1 - p) * x * star x * (1 - p)
  have hsa : IsSelfAdjoint a := by
    change star ((1 - p) * x * star x * (1 - p)) = (1 - p) * x * star x * (1 - p)
    simp only [star_mul, star_sub, star_one, hp.isSelfAdjoint.star_eq, star_star,
      mul_assoc]
  have ha : φ a = φ x := by
    simp only [a, map_mul, map_sub, map_one, hx]
    rw [sub_mul, one_mul, hpx, sub_zero, hi.eq, mul_sub, mul_one, hxp, sub_zero]
  have hpa : p * a = 0 := by
    simp only [a, ← mul_assoc, mul_sub, mul_one, hp.isIdempotentElem.eq,
      sub_self, zero_mul]
  have hn' : IsNilpotent (a - a^2) := hn _ (by
    simp only [map_sub, map_pow, ha, hi.pow_succ_eq, sub_self])
  obtain ⟨n, hn⟩ := hn'
  have hnpos : (a - a^2)^(n + 1) = 0 := by rw [pow_succ, hn, zero_mul]
  let q := 1 - (1 - a^(n + 1))^(n + 1)
  have hqi : IsIdempotentElem q :=
    isIdempotentElem_one_sub_one_sub_pow_pow a (n + 1) hnpos
  have hqs : IsSelfAdjoint q := by
    change star (1 - (1 - a^(n + 1))^(n + 1)) = 1 - (1 - a^(n + 1))^(n + 1)
    simp only [star_sub, star_one, star_pow, hsa.star_eq]
  have hqφ : φ q = φ x := by
    simp only [q, map_sub, map_one, map_pow, ha, hi.pow_succ_eq,
      hi.one_sub.pow_succ_eq, sub_sub_cancel]
  have hpaPow : p * a^(n + 1) = 0 := by
    rw [pow_succ', ← mul_assoc, hpa, zero_mul]
  have hpc : p * (1 - a^(n + 1)) = p := by
    rw [mul_sub, mul_one, hpaPow, sub_zero]
  have hpcPow (m : ℕ) : p * (1 - a^(n + 1))^m = p := by
    induction m with
    | zero => simp only [pow_zero, mul_one]
    | succ m hm => rw [pow_succ, ← mul_assoc, hm, hpc]
  have hpq : p * q = 0 := by
    rw [show q = 1 - (1 - a^(n + 1))^(n + 1) from rfl,
      mul_sub, mul_one, hpcPow, sub_self]
  refine ⟨q, ⟨hqi, hqs⟩, hqφ, hpq, ?_⟩
  simpa only [star_mul, hqs.star_eq, hp.isSelfAdjoint.star_eq, star_zero] using
    congrArg star hpq

/-- Orthogonal idempotents that are self-adjoint after evaluation admit orthogonal
star-projection corrections with their prescribed evaluated maps. -/
theorem exists_orthogonal_starProjections_of_nilpotent_ker (φ : R →+* S)
    (hn : ∀ x : R, φ x = 0 → IsNilpotent x)
    (e f : R) (he : e * e = e) (hf : f * f = f)
    (hse : φ (star e) = φ e) (hsf : φ (star f) = φ f)
    (hef : e * f = 0) (hfe : f * e = 0) :
    ∃ r : R, IsStarProjection (orthogonalizedProjector e) ∧ IsStarProjection r ∧
      φ (orthogonalizedProjector e) = φ e ∧ φ r = φ f ∧
      orthogonalizedProjector e * r = 0 ∧ r * orthogonalizedProjector e = 0 := by
  have hu := projectorMetric_isUnit_of_nilpotent_ker φ hn e hse
  have hq := (orthogonalizedProjector_spec e he hu).1
  have hqφ := map_orthogonalizedProjector φ e he hu hse
  have hfi : IsIdempotentElem (φ f) := (show IsIdempotentElem f from hf).map φ
  have hqf : φ (orthogonalizedProjector e) * φ f = 0 := by
    rw [hqφ, ← map_mul, hef, map_zero]
  have hfq : φ f * φ (orthogonalizedProjector e) = 0 := by
    rw [hqφ, ← map_mul, hfe, map_zero]
  obtain ⟨r, hr, hrφ, hqr, hrq⟩ :=
    exists_orthogonal_starProjection_lift φ hn _ hq f hsf hfi hqf hfq
  exact ⟨r, hq, hr, hqφ, hrφ, hqr, hrq⟩

end
end Submission.Obl.hs304_concrete_character_measures.Evaluated.Algebra
