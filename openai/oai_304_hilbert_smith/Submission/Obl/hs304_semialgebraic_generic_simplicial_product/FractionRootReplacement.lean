import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Radical
import Mathlib.FieldTheory.Perfect
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RootResultants

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

open Polynomial

/-- Fraction-field divisibility descends after multiplying the dividend by
one nonzero coefficient. The multiplier is obtained by clearing only the
denominators of the quotient. -/
theorem polynomial_dvd_after_clearing_denominators
    {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (P Q : Polynomial R)
    (h : P.map (algebraMap R K) ∣ Q.map (algebraMap R K)) :
    ∃ c : R, c ≠ 0 ∧ P ∣ Polynomial.C c * Q := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨c, hc, hnorm⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors R) A
  refine ⟨c, nonZeroDivisors.ne_zero hc,
    IsLocalization.integerNormalization (nonZeroDivisors R) A, ?_⟩
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  rw [Polynomial.map_mul, Polynomial.map_mul, hnorm, hA, Polynomial.map_C,
    ← IsScalarTower.algebraMap_smul K c A, Polynomial.smul_eq_C_mul]
  ring

/-- Remove repeated factors over a perfect fraction field and clear the
denominators. The two divisibilities record equality of root sets away from
the two scalar multipliers, including under noninjective specialization. -/
theorem exists_fraction_separable_root_replacement
    {R K : Type*} [CommRing R] [IsDomain R] [Field K] [PerfectField K]
    [Algebra R K] [IsFractionRing R K] (P : Polynomial R) (hP : P ≠ 0) :
    ∃ (Q : Polynomial R) (a b : R) (n : ℕ),
      (Q.map (algebraMap R K)).Separable ∧ Q ≠ 0 ∧
      a ≠ 0 ∧ b ≠ 0 ∧ 0 < n ∧
      Q ∣ Polynomial.C a * P ∧ P ∣ Polynomial.C b * Q ^ n := by
  classical
  let p := P.map (algebraMap R K)
  let q := UniqueFactorizationMonoid.radical p
  have hp : p ≠ 0 := by
    exact fun h => hP (Polynomial.map_injective (algebraMap R K)
      (IsFractionRing.injective R K) (by simpa [p] using h))
  have hqsep : q.Separable := PerfectField.separable_iff_squarefree.mpr
    UniqueFactorizationMonoid.squarefree_radical
  let Q := IsLocalization.integerNormalization (nonZeroDivisors R) q
  obtain ⟨c, hc, hQ⟩ :=
    IsLocalization.integerNormalization_spec (nonZeroDivisors R) q
  have hcK : algebraMap R K c ≠ 0 :=
    map_ne_zero_iff _ (IsFractionRing.injective R K) |>.mpr
      (nonZeroDivisors.ne_zero hc)
  have hcunit : IsUnit (Polynomial.C (algebraMap R K c)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcK)
  have hQ' : Q.map (algebraMap R K) = Polynomial.C (algebraMap R K c) * q := by
    rw [hQ, ← IsScalarTower.algebraMap_smul K c q, Polynomial.smul_eq_C_mul]
  have hQsep : (Q.map (algebraMap R K)).Separable := by
    rw [hQ']
    exact Polynomial.Separable.unit_mul hcunit hqsep
  have hQne : Q ≠ 0 := by
    intro h
    have := hQsep.ne_zero
    simp [h] at this
  have hQdvd : Q.map (algebraMap R K) ∣ p := by
    rw [hQ', hcunit.mul_left_dvd]
    exact UniqueFactorizationMonoid.radical_dvd_self
  obtain ⟨n, hn⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow hp
  have hpQ : p ∣ (Q.map (algebraMap R K)) ^ (n + 1) := by
    apply dvd_trans (dvd_mul_of_dvd_left hn q)
    rw [← pow_succ, hQ', mul_pow]
    exact dvd_mul_left _ _

  obtain ⟨a, ha, hdA⟩ := polynomial_dvd_after_clearing_denominators Q P hQdvd
  obtain ⟨b, hb, hdB⟩ := polynomial_dvd_after_clearing_denominators P (Q ^ (n + 1))
    (by simpa using hpQ)
  exact ⟨Q, a, b, n + 1, hQsep, hQne, ha, hb, Nat.succ_pos _, hdA, hdB⟩

/-- Scaled divisibility in both directions preserves root sets wherever the
two scalar multipliers remain nonzero. -/
theorem polynomial_roots_eq_of_scaled_mutual_dvd
    {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (P Q : Polynomial R) (a b : R) (n : ℕ)
    (hQP : Q ∣ Polynomial.C a * P) (hPQ : P ∣ Polynomial.C b * Q ^ n)
    (φ : R →+* S) (ha : φ a ≠ 0) (hb : φ b ≠ 0) (t : S) :
    Polynomial.eval₂ φ t P = 0 ↔ Polynomial.eval₂ φ t Q = 0 := by
  constructor
  · intro hp
    have hd := Polynomial.eval₂_dvd φ t hPQ
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, hp,
      zero_dvd_iff] at hd
    exact eq_zero_of_pow_eq_zero (mul_eq_zero.mp hd |>.resolve_left hb)
  · intro hq
    have hd := Polynomial.eval₂_dvd φ t hQP
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, hq, zero_dvd_iff] at hd
    exact (mul_eq_zero.mp hd).resolve_left ha

/-- Every nonzero polynomial family has a fraction-field separable
replacement with the same roots away from one nonzero coefficient polynomial.
Every specialization there has nonzero leading coefficient and simple roots. -/
theorem exists_simple_root_replacement_off_polynomial
    {R K S : Type*} [CommRing R] [IsDomain R] [Field K] [PerfectField K]
    [Algebra R K] [IsFractionRing R K] [Field S]
    (P : Polynomial R) (hP : P ≠ 0) :
    ∃ (Q : Polynomial R) (E : R), E ≠ 0 ∧
      (Q.map (algebraMap R K)).Separable ∧
      ∀ (φ : R →+* S), φ E ≠ 0 →
        φ Q.leadingCoeff ≠ 0 ∧
        (∀ t : S, Polynomial.eval₂ φ t P = 0 ↔ Polynomial.eval₂ φ t Q = 0) ∧
        (∀ t : S, Polynomial.eval₂ φ t Q = 0 →
          Polynomial.eval₂ φ t Q.derivative ≠ 0) := by
  obtain ⟨Q, a, b, n, hQsep, hQ, ha, hb, _, hQP, hPQ⟩ :=
    exists_fraction_separable_root_replacement (K := K) P hP
  have hl : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hr : Q.resultant Q.derivative ≠ 0 :=
    polynomial_derivative_resultant_ne_zero_of_map_separable Q (algebraMap R K)
      (IsFractionRing.injective R K) hQsep
  refine ⟨Q, a * b * Q.leadingCoeff * Q.resultant Q.derivative,
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hl) hr, hQsep, ?_⟩
  intro φ hE
  simp only [map_mul, mul_ne_zero_iff] at hE
  refine ⟨hE.1.2, ?_, ?_⟩
  · exact polynomial_roots_eq_of_scaled_mutual_dvd P Q a b n hQP hPQ φ
      hE.1.1.1 hE.1.1.2
  · exact polynomial_specialization_simple_of_resultant Q φ hE.1.2 hE.2

end
end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
