import Submission.Degree41TaylorAllPowers
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Eval.Degree

set_option warningAsError false

noncomputable section

open Complex
open scoped BigOperators

namespace Degree41TaylorKernel

def zeta41 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 41)

theorem zeta41_primitive : IsPrimitiveRoot zeta41 41 := by
  exact Complex.isPrimitiveRoot_exp 41 (by norm_num)

theorem sum_zeta41_powers (E : Nat) :
    ∑ nu : Fin 41, zeta41 ^ (E * (nu : Nat)) =
      if 41 ∣ E then (41 : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun nu : Nat ↦ zeta41 ^ (E * nu)) 41]
  by_cases hdiv : 41 ∣ E
  · rw [ite_eq_left hdiv]
    obtain ⟨d, rfl⟩ := hdiv
    have hz := zeta41_primitive.pow_eq_one
    calc
      ∑ nu ∈ Finset.range 41, zeta41 ^ (41 * d * nu) =
          ∑ _nu ∈ Finset.range 41, (1 : ℂ) := by
            apply Finset.sum_congr rfl
            intro nu _hnu
            rw [Nat.mul_assoc, pow_mul, hz, one_pow]
      _ = 41 := by norm_num
  · rw [ite_eq_right hdiv]
    have hprime : Nat.Prime 41 := by norm_num
    have hcop : E.Coprime 41 :=
      (hprime.coprime_iff_not_dvd.mpr hdiv).symm
    have hprimitive := zeta41_primitive.pow_of_coprime E hcop
    simpa [pow_mul] using hprimitive.geom_sum_eq_zero (by norm_num : 1 < 41)

def complexPrefixPolynomial : Polynomial ℂ :=
  oddPrefixPolynomial.map (Int.castRingHom ℂ)

def translatedPowerPolynomial (k : Nat) (nu : Fin 41) : Polynomial ℂ :=
  Polynomial.C (zeta41 ^ (40 * (nu : Nat) * k)) *
    ((complexPrefixPolynomial ^ k).comp
      (Polynomial.C (zeta41 ^ (24 * (nu : Nat))) * Polynomial.X))

theorem translatedPowerPolynomial_coeff (k n : Nat) (nu : Fin 41) :
    (translatedPowerPolynomial k nu).coeff n =
      ((oddPrefixPolynomial ^ k).coeff n : ℂ) *
        zeta41 ^ ((nu : Nat) * (24 * n + 40 * k)) := by
  simp only [translatedPowerPolynomial, Polynomial.coeff_C_mul,
    Polynomial.comp_C_mul_X_coeff, complexPrefixPolynomial, ← Polynomial.map_pow,
    Polynomial.coeff_map]
  change zeta41 ^ (40 * (nu : Nat) * k) *
      (((oddPrefixPolynomial ^ k).coeff n : ℂ) *
        (zeta41 ^ (24 * (nu : Nat))) ^ n) = _
  rw [← pow_mul]
  calc
    zeta41 ^ (40 * (nu : Nat) * k) *
          (((oddPrefixPolynomial ^ k).coeff n : ℂ) *
            zeta41 ^ (24 * (nu : Nat) * n)) =
        ((oddPrefixPolynomial ^ k).coeff n : ℂ) *
          (zeta41 ^ (40 * (nu : Nat) * k) *
            zeta41 ^ (24 * (nu : Nat) * n)) := by ring
    _ = ((oddPrefixPolynomial ^ k).coeff n : ℂ) *
          zeta41 ^ (40 * (nu : Nat) * k + 24 * (nu : Nat) * n) := by
            rw [pow_add]
    _ = ((oddPrefixPolynomial ^ k).coeff n : ℂ) *
          zeta41 ^ ((nu : Nat) * (24 * n + 40 * k)) := by
            congr 2
            ring

def translatedPowerSum (k : Nat) : Polynomial ℂ :=
  ∑ nu : Fin 41, translatedPowerPolynomial k nu

theorem translatedPowerSum_coeff (k n : Nat) :
    (translatedPowerSum k).coeff n =
      ((oddPrefixPolynomial ^ k).coeff n : ℂ) *
        (if 41 ∣ 24 * n + 40 * k then 41 else 0) := by
  rw [translatedPowerSum]
  change (Polynomial.lcoeff ℂ n) (∑ nu : Fin 41, translatedPowerPolynomial k nu) = _
  rw [map_sum]
  change (∑ nu : Fin 41, (translatedPowerPolynomial k nu).coeff n) = _
  simp_rw [translatedPowerPolynomial_coeff]
  rw [← Finset.mul_sum]
  rw [show (∑ nu : Fin 41,
      zeta41 ^ ((nu : Nat) * (24 * n + 40 * k))) =
      ∑ nu : Fin 41, zeta41 ^ ((24 * n + 40 * k) * (nu : Nat)) by
        apply Finset.sum_congr rfl
        intro nu _hnu
        rw [Nat.mul_comm]]
  rw [sum_zeta41_powers]

end Degree41TaylorKernel
