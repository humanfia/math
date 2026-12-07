import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

namespace Submission.Obl.hs304_concrete_character_measures

noncomputable section

variable {R : Type*} [Ring R] [StarRing R]

/-- The correction denominator for an idempotent which is self-adjoint
modulo a nil ideal. -/
def hermitianDenominator (p : R) : R := 1 - (p - star p) ^ 2

theorem hermitianDenominator_selfAdjoint (p : R) : IsSelfAdjoint (hermitianDenominator p) := by
  change star (1 - (p - star p) ^ 2) = 1 - (p - star p) ^ 2
  simp only [star_sub, star_one, star_pow, star_star]
  noncomm_ring

theorem hermitianDenominator_commute (p : R) (hp : p * p = p) :
    Commute (hermitianDenominator p) p := by
  change (1 - (p - star p) ^ 2) * p = p * (1 - (p - star p) ^ 2)
  have hq : star p * star p = star p := by simpa only [star_mul] using congrArg star hp
  have hp' (x : R) : p * (p * x) = p * x := by rw [← mul_assoc, hp]
  have hq' (x : R) : star p * (star p * x) = star p * x := by rw [← mul_assoc, hq]
  noncomm_ring [hp, hq, hp', hq']

theorem hermitianDenominator_mul (p : R) (hp : p * p = p) :
    hermitianDenominator p * p = p * star p * p := by
  dsimp [hermitianDenominator]
  have hq : star p * star p = star p := by simpa only [star_mul] using congrArg star hp
  have hp' (x : R) : p * (p * x) = p * x := by rw [← mul_assoc, hp]
  have hq' (x : R) : star p * (star p * x) = star p * x := by rw [← mul_assoc, hq]
  noncomm_ring [hp, hq, hp', hq']

theorem hermitianDenominator_isUnit (p : R) (hn : IsNilpotent (p - star p)) :
    IsUnit (hermitianDenominator p) := by
  apply IsNilpotent.isUnit_one_sub
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, ?_⟩
  rw [← pow_mul, Nat.mul_comm 2 n, pow_mul, hn, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- The symmetric signed operator associated with an almost self-adjoint
idempotent. It agrees with the usual reflection when the idempotent is self-adjoint. -/
def hermitianReflection (p : R) : R := p + star p - 1

theorem hermitianReflection_selfAdjoint (p : R) : IsSelfAdjoint (hermitianReflection p) := by
  change star (p + star p - 1) = p + star p - 1
  simp only [star_sub, star_add, star_star, star_one]
  abel

theorem hermitianReflection_squared (p : R) (hp : p * p = p) :
    hermitianReflection p ^ 2 = hermitianDenominator p := by
  have hq : star p * star p = star p := by simpa only [star_mul] using congrArg star hp
  dsimp only [hermitianReflection, hermitianDenominator]
  noncomm_ring [hp, hq]

theorem hermitianReflection_isUnit (p : R) (hp : p * p = p)
    (hn : IsNilpotent (p - star p)) : IsUnit (hermitianReflection p) := by
  apply (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp
  rw [hermitianReflection_squared p hp]
  exact hermitianDenominator_isUnit p hn

omit [StarRing R] in
private theorem commute_ringInverse {a b : R} (ha : IsUnit a) (h : Commute a b) :
    Commute (Ring.inverse a) b := by
  rw [Ring.inverse_of_isUnit ha]
  apply Commute.units_inv_left
  simpa only [IsUnit.unit_spec] using h

/-- The orthogonal projector onto the SAME image as the original
idempotent; its denominator is invertible whenever the adjoint defect is nilpotent. -/
def hermitianIdempotent (p : R) : R := p * star p * Ring.inverse (hermitianDenominator p)

variable (p : R) (hp : p * p = p) (hu : IsUnit (hermitianDenominator p))

include hp hu

theorem hermitianIdempotent_mul : hermitianIdempotent p * p = p := by
  have hc := commute_ringInverse hu (hermitianDenominator_commute p hp)
  calc
    _ = (p * star p * p) * Ring.inverse (hermitianDenominator p) := by
      dsimp only [hermitianIdempotent]
      rw [mul_assoc, hc.eq, ← mul_assoc]
    _ = (hermitianDenominator p * p) * Ring.inverse (hermitianDenominator p) := by
      rw [hermitianDenominator_mul p hp]
    _ = p := by
      rw [mul_assoc, ← hc.eq, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]

omit hu in
theorem mul_hermitianIdempotent : p * hermitianIdempotent p = hermitianIdempotent p := by
  dsimp only [hermitianIdempotent]
  rw [← mul_assoc, ← mul_assoc, hp]

theorem hermitianIdempotent_idempotent :
    hermitianIdempotent p * hermitianIdempotent p = hermitianIdempotent p := by
  calc
    _ = hermitianIdempotent p * (p * hermitianIdempotent p) := by
      rw [mul_hermitianIdempotent p hp]
    _ = _ := by rw [← mul_assoc, hermitianIdempotent_mul p hp hu, mul_hermitianIdempotent p hp]

theorem hermitianIdempotent_selfAdjoint : IsSelfAdjoint (hermitianIdempotent p) := by
  have hc₁ := commute_ringInverse hu (hermitianDenominator_commute p hp)
  have hq : star p * star p = star p := by simpa only [star_mul] using congrArg star hp
  have hden : hermitianDenominator (star p) = hermitianDenominator p := by
    dsimp only [hermitianDenominator]
    simp only [star_star]
    noncomm_ring
  have hc₂ := commute_ringInverse hu (hden ▸ hermitianDenominator_commute (star p) hq)
  change star (p * star p * Ring.inverse (hermitianDenominator p)) = _
  rw [star_mul, star_mul, star_star, (hermitianDenominator_selfAdjoint p).ringInverse.star_eq]
  rw [← mul_assoc, hc₁.eq, mul_assoc, hc₂.eq, ← mul_assoc]
  rfl

theorem hermitianIdempotent_isStarProjection : IsStarProjection (hermitianIdempotent p) :=
  ⟨hermitianIdempotent_idempotent p hp hu, hermitianIdempotent_selfAdjoint p hp hu⟩

/-- The correction retains every quotient in which the original
idempotent was self-adjoint. -/
theorem hermitianIdempotent_map {S : Type*} [Ring S] (φ : R →+* S)
    (hφ : φ (star p) = φ p) : φ (hermitianIdempotent p) = φ p := by
  have hden : φ (hermitianDenominator p) = 1 := by
    simp only [hermitianDenominator, map_sub, map_one, map_pow, hφ,
      sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  have hinv : φ (Ring.inverse (hermitianDenominator p)) = 1 := by
    have h := congrArg φ (Ring.mul_inverse_cancel _ hu)
    simpa only [map_mul, hden, one_mul, map_one] using h
  rw [hermitianIdempotent, map_mul, map_mul, hφ, hinv, mul_one, ← map_mul, hp]

omit hp hu in
/-- A nil kernel suffices to replace an idempotent by an actual
self-adjoint idempotent with exactly the same image and quotient value. -/
theorem exists_hermitianIdempotent_of_nil_kernel {S : Type*} [Ring S]
    (φ : R →+* S) (hn : ∀ x : R, φ x = 0 → IsNilpotent x)
    (p : R) (hp : p * p = p) (hφ : φ (star p) = φ p) :
    ∃ e : R, IsStarProjection e ∧ e * p = p ∧ p * e = e ∧ φ e = φ p := by
  have hn' : IsNilpotent (p - star p) := hn _ (by simp only [map_sub, hφ, sub_self])
  have hu := hermitianDenominator_isUnit p hn'
  exact ⟨hermitianIdempotent p, hermitianIdempotent_isStarProjection p hp hu,
    hermitianIdempotent_mul p hp hu, mul_hermitianIdempotent p hp,
    hermitianIdempotent_map p hp hu φ hφ⟩

end
end Submission.Obl.hs304_concrete_character_measures
