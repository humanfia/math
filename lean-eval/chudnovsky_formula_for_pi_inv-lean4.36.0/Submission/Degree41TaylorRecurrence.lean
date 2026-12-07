import Submission.Degree41TaylorRecurrenceCore

set_option warningAsError false

noncomputable section

namespace Degree41TaylorKernel

open scoped BigOperators

theorem baseDerivativeDifference_coeff_zero (r : Nat) (hr : r < 140) :
    (oddPrefixPolynomial.derivative -
      logDerivativePolynomial * oddPrefixPolynomial).coeff r = 0 := by
  let n : Fin Degree41Finite.cutoff :=
    ⟨r + 1, by unfold Degree41Finite.cutoff; omega⟩
  have hrec := polynomialPowerEquation_one n
  rw [polynomialPowerEquation, polynomialPowerRecurrenceRhs] at hrec
  have hrec' :
      (r + 1 : ℤ) * oddPrefixPolynomial.coeff (r + 1) =
        ∑ h ∈ Finset.range (r + 1),
          Degree41Finite.coeff Degree41Finite.logarithmCoefficients (h + 1) *
            oddPrefixPolynomial.coeff (r - h) := by
    simpa [n, foldl_range_add] using hrec
  calc
    (oddPrefixPolynomial.derivative -
      logDerivativePolynomial * oddPrefixPolynomial).coeff r =
        oddPrefixPolynomial.coeff (r + 1) * (r + 1 : ℤ) -
          (logDerivativePolynomial * oddPrefixPolynomial).coeff r := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_derivative]
    _ = oddPrefixPolynomial.coeff (r + 1) * (r + 1 : ℤ) -
        (∑ h ∈ Finset.range (r + 1),
          Degree41Finite.coeff Degree41Finite.logarithmCoefficients (h + 1) *
            oddPrefixPolynomial.coeff (r - h)) := by
      rw [coeff_logDerivativePolynomial_mul _ r hr]
    _ = 0 := by
      rw [mul_comm, hrec']
      exact sub_self _

theorem derivative_power_sub (k : Nat) :
    (oddPrefixPolynomial ^ k).derivative -
        Polynomial.C (k : ℤ) * logDerivativePolynomial * oddPrefixPolynomial ^ k =
      Polynomial.C (k : ℤ) * oddPrefixPolynomial ^ (k - 1) *
        (oddPrefixPolynomial.derivative -
          logDerivativePolynomial * oddPrefixPolynomial) := by
  cases k with
  | zero =>
      simp only [Nat.cast_zero, Polynomial.C_0, zero_mul, pow_zero,
        Polynomial.derivative_one, sub_zero]
  | succ k =>
      rw [Polynomial.derivative_pow]
      simp only [Nat.succ_sub_one]
      rw [pow_succ]
      ring

theorem coeff_mul_baseDerivativeDifference_zero (p : Polynomial ℤ) (r : Nat)
    (hr : r < 140) :
    (p * (oddPrefixPolynomial.derivative -
      logDerivativePolynomial * oddPrefixPolynomial)).coeff r = 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_eq_zero
  intro h hh
  rw [baseDerivativeDifference_coeff_zero]
  · simp
  · exact lt_of_le_of_lt (Nat.sub_le r h) hr

theorem derivative_power_coefficient (k r : Nat) (hr : r < 140) :
    (oddPrefixPolynomial ^ k).derivative.coeff r =
      (Polynomial.C (k : ℤ) * logDerivativePolynomial *
        oddPrefixPolynomial ^ k).coeff r := by
  rw [← sub_eq_zero, ← Polynomial.coeff_sub, derivative_power_sub,
    coeff_mul_baseDerivativeDifference_zero _ r hr]

theorem polynomialPowerEquation_power (k : Nat)
    (n : Fin Degree41Finite.cutoff) :
    polynomialPowerEquation k (oddPrefixPolynomial ^ k) n := by
  rcases n with ⟨_ | r, hn⟩
  · simp [polynomialPowerEquation, polynomialPowerRecurrenceRhs]
  · have hr : r < 140 := by unfold Degree41Finite.cutoff at hn; omega
    have h := derivative_power_coefficient k r hr
    rw [Polynomial.coeff_derivative] at h
    conv_rhs at h => rw [mul_assoc]
    conv_rhs at h =>
      rw [Polynomial.coeff_C_mul,
        coeff_logDerivativePolynomial_mul (oddPrefixPolynomial ^ k) r hr]
    rw [polynomialPowerEquation, polynomialPowerRecurrenceRhs, foldl_range_add]
    simp only [zero_add]
    simpa [Polynomial.coeff_C, mul_comm, mul_left_comm, mul_assoc] using h

end Degree41TaylorKernel
