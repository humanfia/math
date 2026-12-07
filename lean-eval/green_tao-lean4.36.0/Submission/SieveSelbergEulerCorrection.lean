import Submission.SieveSelbergEulerConvolution

open scoped ArithmeticFunction.Moebius BigOperators

namespace Submission.SieveSelbergEulerCorrection

open Finset
open Submission.SieveSelbergEulerConvolution

lemma reciprocalEulerCorrection_isMultiplicative
    (wModulus : ℕ) :
    (reciprocalEulerCorrection wModulus).IsMultiplicative := by
  apply ArithmeticFunction.IsMultiplicative.mul
  · exact reciprocalScale_isMultiplicative
      ArithmeticFunction.isMultiplicative_moebius.intCast
  · exact reciprocalTotientCoefficient_isMultiplicative wModulus

@[simp] lemma reciprocalEulerCorrection_one (wModulus : ℕ) :
    reciprocalEulerCorrection wModulus 1 = 1 := by
  exact (reciprocalEulerCorrection_isMultiplicative wModulus).map_one

lemma reciprocalEulerCorrection_prime_raw
    (wModulus : ℕ) {prime : ℕ} (hPrime : prime.Prime) :
    reciprocalEulerCorrection wModulus prime =
      -(prime : ℝ)⁻¹ * reciprocalTotientCoefficient wModulus 1 +
        reciprocalTotientCoefficient wModulus prime := by
  rw [reciprocalEulerCorrection, ArithmeticFunction.mul_apply]
  calc
    (∑ pair ∈ prime.divisorsAntidiagonal,
        reciprocalScale (ArithmeticFunction.moebius : ArithmeticFunction ℝ) pair.1 *
          reciprocalTotientCoefficient wModulus pair.2) =
      ∑ left ∈ prime.divisors,
        reciprocalScale (ArithmeticFunction.moebius : ArithmeticFunction ℝ) left *
          reciprocalTotientCoefficient wModulus (prime / left) :=
      (Nat.sum_divisorsAntidiagonal (fun left right =>
        reciprocalScale (ArithmeticFunction.moebius : ArithmeticFunction ℝ) left *
          reciprocalTotientCoefficient wModulus right))
    _ = _ := by
      simp [hPrime, Nat.div_self hPrime.pos, reciprocalScale_apply,
        ArithmeticFunction.moebius_apply_prime, div_eq_mul_inv]

lemma reciprocalEulerCorrection_prime_sq_raw
    (wModulus : ℕ) {prime : ℕ} (hPrime : prime.Prime) :
    reciprocalEulerCorrection wModulus (prime ^ 2) =
      -(prime : ℝ)⁻¹ * reciprocalTotientCoefficient wModulus prime := by
  rw [reciprocalEulerCorrection, ArithmeticFunction.mul_apply]
  calc
    (∑ pair ∈ (prime ^ 2).divisorsAntidiagonal,
        reciprocalScale (ArithmeticFunction.moebius : ArithmeticFunction ℝ) pair.1 *
          reciprocalTotientCoefficient wModulus pair.2) =
      ∑ left ∈ (prime ^ 2).divisors,
        reciprocalScale (ArithmeticFunction.moebius : ArithmeticFunction ℝ) left *
          reciprocalTotientCoefficient wModulus (prime ^ 2 / left) :=
      (Nat.sum_divisorsAntidiagonal (fun left right =>
        reciprocalScale (ArithmeticFunction.moebius : ArithmeticFunction ℝ) left *
          reciprocalTotientCoefficient wModulus right))
    _ = _ := by
      rw [Nat.sum_divisors_prime_pow hPrime]
      have hPowNotSquarefree : ¬Squarefree (prime ^ 2) := by
        rw [Nat.squarefree_pow_iff hPrime.ne_one (by omega)]
        omega
      have hDiv : prime ^ 2 / prime = prime := by
        rw [pow_two, Nat.mul_div_right prime hPrime.pos]
      simp only [Finset.sum_range_succ]
      simp [reciprocalScale_apply,
        ArithmeticFunction.moebius_apply_prime hPrime,
        hPowNotSquarefree, hDiv, div_eq_mul_inv]

lemma reciprocalEulerCorrection_prime_pow_eq_zero
    (wModulus : ℕ) {prime exponent : ℕ} (hPrime : prime.Prime)
    (hExponent : 3 ≤ exponent) :
    reciprocalEulerCorrection wModulus (prime ^ exponent) = 0 := by
  rw [reciprocalEulerCorrection, ArithmeticFunction.mul_apply]
  calc
    (∑ pair ∈ (prime ^ exponent).divisorsAntidiagonal,
        reciprocalScale (ArithmeticFunction.moebius : ArithmeticFunction ℝ) pair.1 *
          reciprocalTotientCoefficient wModulus pair.2) =
      ∑ left ∈ (prime ^ exponent).divisors,
        reciprocalScale (ArithmeticFunction.moebius : ArithmeticFunction ℝ) left *
          reciprocalTotientCoefficient wModulus (prime ^ exponent / left) :=
      (Nat.sum_divisorsAntidiagonal (fun left right =>
        reciprocalScale (ArithmeticFunction.moebius : ArithmeticFunction ℝ) left *
          reciprocalTotientCoefficient wModulus right))
    _ = ∑ index ∈ range (exponent + 1),
        reciprocalScale (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
            (prime ^ index) *
          reciprocalTotientCoefficient wModulus
            (prime ^ exponent / prime ^ index) :=
      Nat.sum_divisors_prime_pow hPrime
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro index hIndex
      have hIndexLe : index ≤ exponent :=
        Nat.le_of_lt_succ (mem_range.mp hIndex)
      by_cases hIndexZero : index = 0
      · subst index
        have hNotSquarefree : ¬Squarefree (prime ^ exponent) := by
          rw [Nat.squarefree_pow_iff hPrime.ne_one (by omega)]
          omega
        simp [hNotSquarefree]
      by_cases hIndexOne : index = 1
      · subst index
        have hDiv : prime ^ exponent / prime = prime ^ (exponent - 1) := by
          simpa using Nat.pow_div (by omega : 1 ≤ exponent) hPrime.pos
        have hNotSquarefree : ¬Squarefree (prime ^ (exponent - 1)) := by
          rw [Nat.squarefree_pow_iff hPrime.ne_one (by omega)]
          omega
        simp [hDiv, hNotSquarefree]
      · rw [reciprocalScale_apply, ArithmeticFunction.intCoe_apply,
          ArithmeticFunction.moebius_apply_prime_pow hPrime hIndexZero,
          if_neg hIndexOne]
        simp

theorem reciprocalEulerCorrection_prime
    (wModulus : ℕ) {prime : ℕ} (hPrime : prime.Prime) :
    reciprocalEulerCorrection wModulus prime =
      if wModulus.Coprime prime then
        ((prime : ℝ) * (prime - 1 : ℕ))⁻¹
      else -(prime : ℝ)⁻¹ := by
  rw [reciprocalEulerCorrection_prime_raw wModulus hPrime]
  by_cases hCoprime : wModulus.Coprime prime
  · rw [if_pos hCoprime]
    simp only [reciprocalTotientCoefficient_apply]
    rw [if_pos ⟨squarefree_one, Nat.coprime_one_right _⟩,
      if_pos ⟨hPrime.squarefree, hCoprime⟩, Nat.totient_prime hPrime]
    simp only [Nat.totient_one, Nat.cast_one, inv_one, mul_one]
    have hPrimeReal : (prime : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hPrime.ne_zero
    have hPredReal : ((prime - 1 : ℕ) : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr
        (Nat.ne_of_gt (Nat.sub_pos_of_lt hPrime.one_lt))
    field_simp
    rw [Nat.cast_sub hPrime.one_le]
    ring
  · simp [reciprocalTotientCoefficient_apply, hCoprime]

theorem reciprocalEulerCorrection_prime_sq
    (wModulus : ℕ) {prime : ℕ} (hPrime : prime.Prime) :
    reciprocalEulerCorrection wModulus (prime ^ 2) =
      if wModulus.Coprime prime then
        -((prime : ℝ) * (prime - 1 : ℕ))⁻¹
      else 0 := by
  rw [reciprocalEulerCorrection_prime_sq_raw wModulus hPrime]
  by_cases hCoprime : wModulus.Coprime prime
  · rw [if_pos hCoprime]
    simp only [reciprocalTotientCoefficient_apply]
    rw [if_pos ⟨hPrime.squarefree, hCoprime⟩, Nat.totient_prime hPrime]
    have hPrimeReal : (prime : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hPrime.ne_zero
    have hPredReal : ((prime - 1 : ℕ) : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr
        (Nat.ne_of_gt (Nat.sub_pos_of_lt hPrime.one_lt))
    field_simp
  · simp [reciprocalTotientCoefficient_apply, hCoprime]

end Submission.SieveSelbergEulerCorrection
