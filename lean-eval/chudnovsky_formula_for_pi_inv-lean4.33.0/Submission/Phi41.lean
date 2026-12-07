import Submission.Phi41Data
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.NormNum

namespace Submission.Helpers

open Polynomial

noncomputable def polynomialOfCoeffArray (a : Array Int) : Int[X] :=
  ∑ i ∈ Finset.range a.size, monomial i a[i]!

noncomputable def phi41Diagonal : Int[X] :=
  polynomialOfCoeffArray phi41DiagonalCoeffs

noncomputable def phi41DiagonalQuotient : Int[X] :=
  polynomialOfCoeffArray phi41DiagonalQuotientCoeffs

def phi41ArrayGet (a : Array Int) (n : Nat) : Int :=
  if n < a.size then a[n]! else 0

lemma coeff_polynomialOfCoeffArray (a : Array Int) (n : Nat) :
    (polynomialOfCoeffArray a).coeff n = phi41ArrayGet a n := by
  simp [polynomialOfCoeffArray, phi41ArrayGet, coeff_monomial]

def phi41FactorCoefficient (n : Nat) : Int :=
  (640320 : Int) ^ 6 * phi41ArrayGet phi41DiagonalQuotientCoeffs n +
    (if 1 ≤ n then
      2 * (640320 : Int) ^ 3 * phi41ArrayGet phi41DiagonalQuotientCoeffs (n - 1)
    else 0) +
    (if 2 ≤ n then phi41ArrayGet phi41DiagonalQuotientCoeffs (n - 2) else 0)

theorem phi41Diagonal_factor_coefficients :
    ∀ n : Fin 83,
      phi41ArrayGet phi41DiagonalCoeffs n = phi41FactorCoefficient n := by
  intro n
  fin_cases n <;> decide

theorem phi41Diagonal_factorization :
    phi41Diagonal =
      (X - C (-(640320 : Int) ^ 3)) ^ 2 * phi41DiagonalQuotient := by
  have hfactor :
      (X - C (-(640320 : Int) ^ 3)) ^ 2 * phi41DiagonalQuotient =
        C ((640320 : Int) ^ 6) * phi41DiagonalQuotient +
          C (2 * (640320 : Int) ^ 3) * (X ^ 1 * phi41DiagonalQuotient) +
          X ^ 2 * phi41DiagonalQuotient := by
    norm_num
    ring
  rw [hfactor]
  ext n
  rw [phi41Diagonal, coeff_polynomialOfCoeffArray]
  simp only [coeff_add, coeff_C_mul]
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  simp only [phi41DiagonalQuotient, coeff_polynomialOfCoeffArray, mul_ite, mul_zero]
  change phi41ArrayGet phi41DiagonalCoeffs n = phi41FactorCoefficient n
  by_cases hn : n < 83
  · exact phi41Diagonal_factor_coefficients ⟨n, hn⟩
  · have hn' : 83 ≤ n := by omega
    simp [phi41FactorCoefficient, phi41ArrayGet,
      show phi41DiagonalCoeffs.size ≤ n by
        norm_num [phi41DiagonalCoeffs]; omega,
      show phi41DiagonalQuotientCoeffs.size ≤ n by
        norm_num [phi41DiagonalQuotientCoeffs]; omega,
      show phi41DiagonalQuotientCoeffs.size ≤ n - 1 by
        norm_num [phi41DiagonalQuotientCoeffs]; omega,
      show phi41DiagonalQuotientCoeffs.size ≤ n - 2 by
        norm_num [phi41DiagonalQuotientCoeffs]; omega]

end Submission.Helpers
