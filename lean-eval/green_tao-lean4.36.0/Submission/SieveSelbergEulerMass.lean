import Submission.SieveSelbergEulerSummable

open scoped ArithmeticFunction.Moebius BigOperators Topology

namespace Submission.SieveSelbergEulerMass

open Finset
open Submission.SieveSelbergEulerConvolution
open Submission.SieveSelbergEulerCorrection
open Submission.SieveSelbergEulerSummable

lemma tsum_reciprocalEulerCorrection_prime_pow
    (wModulus : ℕ) {prime : ℕ} (hPrime : prime.Prime) :
    (∑' exponent : ℕ,
        reciprocalEulerCorrection wModulus (prime ^ exponent)) =
      if wModulus.Coprime prime then 1 else 1 - (prime : ℝ)⁻¹ := by
  have hOutside : ∀ exponent ∉ range 3,
      reciprocalEulerCorrection wModulus (prime ^ exponent) = 0 := by
    intro exponent hExponent
    have hThree : 3 ≤ exponent := by
      simp only [mem_range] at hExponent
      omega
    exact reciprocalEulerCorrection_prime_pow_eq_zero
      wModulus hPrime hThree
  rw [tsum_eq_sum hOutside]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero,
    reciprocalEulerCorrection_one, pow_one]
  rw [reciprocalEulerCorrection_prime wModulus hPrime,
    reciprocalEulerCorrection_prime_sq wModulus hPrime]
  by_cases hCoprime : wModulus.Coprime prime
  · rw [if_pos hCoprime, if_pos hCoprime, if_pos hCoprime]
    ring
  · rw [if_neg hCoprime, if_neg hCoprime, if_neg hCoprime]
    ring

lemma finite_reciprocalEulerCorrection_product_eq
    (wModulus bound : ℕ) (hW : 0 < wModulus)
    (hBound : wModulus < bound) :
    (∏ prime ∈ bound.primesBelow,
        ∑' exponent : ℕ,
          reciprocalEulerCorrection wModulus (prime ^ exponent)) =
      ∏ prime ∈ wModulus.primeFactors,
        (1 - (prime : ℝ)⁻¹) := by
  let localFactor : ℕ → ℝ := fun prime =>
    ∑' exponent : ℕ,
      reciprocalEulerCorrection wModulus (prime ^ exponent)
  have hSubset : wModulus.primeFactors ⊆ bound.primesBelow := by
    intro prime hPrimeFactor
    have hData := Nat.mem_primeFactors.mp hPrimeFactor
    exact Nat.mem_primesBelow.mpr
      ⟨(Nat.le_of_dvd hW hData.2.1).trans_lt hBound, hData.1⟩
  have hOutside : ∀ prime ∈ bound.primesBelow,
      prime ∉ wModulus.primeFactors → localFactor prime = 1 := by
    intro prime hPrimeBelow hNotFactor
    have hPrime := Nat.prime_of_mem_primesBelow hPrimeBelow
    have hNotDivides : ¬prime ∣ wModulus := by
      intro hDivides
      exact hNotFactor
        (Nat.mem_primeFactors.mpr ⟨hPrime, hDivides, hW.ne'⟩)
    have hCoprime : wModulus.Coprime prime :=
      (hPrime.coprime_iff_not_dvd.mpr hNotDivides).symm
    change (∑' exponent : ℕ,
      reciprocalEulerCorrection wModulus (prime ^ exponent)) = 1
    rw [tsum_reciprocalEulerCorrection_prime_pow wModulus hPrime,
      if_pos hCoprime]
  calc
    (∏ prime ∈ bound.primesBelow,
        ∑' exponent : ℕ,
          reciprocalEulerCorrection wModulus (prime ^ exponent)) =
      ∏ prime ∈ bound.primesBelow, localFactor prime := by rfl
    _ = ∏ prime ∈ wModulus.primeFactors, localFactor prime :=
      (Finset.prod_subset hSubset hOutside).symm
    _ = ∏ prime ∈ wModulus.primeFactors,
        (1 - (prime : ℝ)⁻¹) := by
      apply Finset.prod_congr rfl
      intro prime hPrimeFactor
      have hData := Nat.mem_primeFactors.mp hPrimeFactor
      have hNotCoprime : ¬wModulus.Coprime prime := by
        intro hCoprime
        exact (hData.1.coprime_iff_not_dvd.mp hCoprime.symm)
          hData.2.1
      change (∑' exponent : ℕ,
        reciprocalEulerCorrection wModulus (prime ^ exponent)) = _
      rw [tsum_reciprocalEulerCorrection_prime_pow wModulus hData.1,
        if_neg hNotCoprime]

theorem tsum_reciprocalEulerCorrection_eq_primeFactors
    {wModulus : ℕ} (hW : 0 < wModulus) :
    (∑' value : ℕ, reciprocalEulerCorrection wModulus value) =
      ∏ prime ∈ wModulus.primeFactors,
        (1 - (prime : ℝ)⁻¹) := by
  have hSummableNorm : Summable fun value : ℕ =>
      ‖reciprocalEulerCorrection wModulus value‖ := by
    simpa only [Real.norm_eq_abs] using
      summable_abs_reciprocalEulerCorrection hW
  have hEuler :=
    (reciprocalEulerCorrection_isMultiplicative wModulus).eulerProduct
      hSummableNorm
  apply tendsto_nhds_unique_of_eventuallyEq hEuler tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop (wModulus + 1)] with bound hBound
  exact finite_reciprocalEulerCorrection_product_eq
    wModulus bound hW ((Nat.lt_succ_self wModulus).trans_le hBound)

lemma reciprocalEulerCorrection_primeFactors_eq_totientRatio
    {wModulus : ℕ} (hW : 0 < wModulus) :
    (∏ prime ∈ wModulus.primeFactors,
        (1 - (prime : ℝ)⁻¹)) =
      (Nat.totient wModulus : ℝ) / wModulus := by
  have hTotientQ := Nat.totient_eq_mul_prod_factors wModulus
  have hTotientR :
      (Nat.totient wModulus : ℝ) =
        (wModulus : ℝ) *
          ∏ prime ∈ wModulus.primeFactors,
            (1 - (prime : ℝ)⁻¹) := by
    have hCast := congrArg (algebraMap ℚ ℝ) hTotientQ
    simpa using hCast
  rw [hTotientR]
  field_simp

theorem tsum_reciprocalEulerCorrection_eq_totientRatio
    {wModulus : ℕ} (hW : 0 < wModulus) :
    (∑' value : ℕ, reciprocalEulerCorrection wModulus value) =
      (Nat.totient wModulus : ℝ) / wModulus := by
  rw [tsum_reciprocalEulerCorrection_eq_primeFactors hW,
    reciprocalEulerCorrection_primeFactors_eq_totientRatio hW]

end Submission.SieveSelbergEulerMass
