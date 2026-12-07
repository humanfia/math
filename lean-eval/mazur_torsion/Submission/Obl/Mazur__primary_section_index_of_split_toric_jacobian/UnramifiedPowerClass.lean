import Submission.Lib.EisensteinWeakDescent.RationalKummer
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open Submission.Lib.EisensteinWeakDescent.RationalKummer
open scoped WithZero
noncomputable section
/-- Rational roots of unity contribute their own power classes. -/
def signClass (n : ℕ) : rootsOfUnity n ℚ →* Classes n :=
  (classOf n).comp (rootsOfUnity n ℚ).subtype
variable {F : Type*} [Field F] [CharZero F] {p n : ℕ} [NeZero n]
omit [CharZero F] [NeZero n] in
private theorem exponent_eq_zero (v : Valuation F ℤᵐ⁰) (hv : v (p : F) = WithZero.exp (-1))
    (k : Fin n) {z : F} (h : z^n = (p : F)^k.val ∨ z^n = -((p : F)^k.val)) : k.val = 0 := by
  have e : (v z)^n = (v (p : F))^k.val := by
    rw [← map_pow, ← map_pow]
    rcases h with h | h
    · rw [h]
    · rw [h, v.map_neg]
  have eq := congrArg WithZero.log e
  simp only [WithZero.log_pow, hv, WithZero.log_exp, nsmul_eq_mul, Int.mul_neg, mul_one] at eq
  have hd : (n:ℤ) ∣ (k.val:ℤ) := ⟨-WithZero.log (v z), by linarith⟩
  have hnat : n ∣ k.val := by exact_mod_cast hd
  simpa only [Nat.mod_eq_of_lt k.isLt] using Nat.mod_eq_zero_of_dvd hnat
private theorem sign_mem (n : ℕ) : classOf n (-1) ∈ (signClass n).range := by
  rcases Nat.even_or_odd n with he | ho
  · exact ⟨⟨-1, he.neg_one_pow⟩, rfl⟩
  · have hs : classOf n (-1) = 1 := by
      simpa only [ho.neg_one_pow] using class_pow n (-1)
    rw [hs]
    exact Subgroup.one_mem _
/-- If a rational power class is supported at the single prime p and becomes
trivial in a valued field in which p has valuation one, it is a sign class. -/
theorem sign_of_unramified_power (v : Valuation F ℤᵐ⁰) (hv : v (p : F) = WithZero.exp (-1))
    (hp : p.Prime) (a : ℚˣ) (ha : a ∈ admissibleUnits n p)
    (ht : ∃ t : F, t^n = algebraMap ℚ F a.val) : classOf n a ∈ (signClass n).range := by
  obtain ⟨t, ht⟩ := ht
  obtain ⟨k, x, hx⟩ := single_prime_representative a.ne_zero (NeZero.pos n) hp ha
  have hx' : x ≠ 0 := by
    rintro rfl
    rcases hx with hx | hx <;> simp [zero_pow (NeZero.ne n)] at hx
  have hxF : (algebraMap ℚ F x)^n ≠ 0 := pow_ne_zero _ ((map_ne_zero _).mpr hx')
  have hxk : (t / algebraMap ℚ F x)^n = (p : F)^k.val ∨
      (t / algebraMap ℚ F x)^n = -((p : F)^k.val) := by
    rw [div_pow, ht]
    rcases hx with hx | hx
    · left
      rw [div_eq_iff hxF, hx, map_mul, map_pow, map_pow, map_natCast]
    · right
      rw [div_eq_iff hxF, hx, map_neg, map_mul, map_pow, map_pow, map_natCast, neg_mul]
  have hk := exponent_eq_zero v hv k hxk
  let s := Units.mk0 x hx'
  rcases hx with hx | hx
  · have e : a = s^n := Units.ext (by simpa [s, hk] using hx)
    rw [e, class_pow]
    exact Subgroup.one_mem _
  · have e : a = (-1)*s^n := Units.ext (by simpa [s, hk] using hx)
    rw [e, map_mul, class_pow, mul_one]
    exact sign_mem n
/-- The valuation on the fraction field of a DVR with uniformizer p is
normalized as required, including the fraction field of Witt vectors. -/
theorem valuation_of_prime_uniformizer (R F : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field F] [Algebra R F] [IsFractionRing R F]
    (p : ℕ) (hp : Irreducible (p : R)) :
    (IsDiscreteValuationRing.maximalIdeal R).valuation F (p : F) = WithZero.exp (-1) := by
  let m := IsDiscreteValuationRing.maximalIdeal R
  calc
    _ = m.valuation F (algebraMap R F (p : R)) := congrArg (m.valuation F) (map_natCast (algebraMap R F) p).symm
    _ = m.intValuation (p : R) := m.valuation_of_algebraMap _
    _ = _ := m.intValuation_singleton hp.ne_zero hp.maximalIdeal_eq
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
