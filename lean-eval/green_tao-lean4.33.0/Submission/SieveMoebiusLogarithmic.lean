import Submission.SieveMoebiusMellin

open scoped BigOperators

namespace Submission.SieveMoebiusLogarithmic

open Finset
open Submission.SieveExpansion
open Submission.SieveMoebiusLSeries
open Submission.SieveMoebiusMellin
open Submission.SieveSelbergNormalization

noncomputable def coprimeMoebiusLogarithmicSum
    (scale : ℝ) (bound modulus : ℕ) : ℂ :=
  ∑ value ∈ Icc 1 bound,
    (coprimeMoebiusCoefficient modulus value / (value : ℂ)) *
      (Real.log (scale / value) : ℂ)

theorem coprimeMoebiusLogarithmicSum_eq_realTransform
    (scale : ℝ) (bound modulus : ℕ) :
    coprimeMoebiusLogarithmicSum scale bound modulus =
      (coprimeMoebiusLogTransform scale bound modulus : ℂ) := by
  rw [coprimeMoebiusLogarithmicSum, coprimeMoebiusLogTransform,
    coprimeDivisorSupport, sum_filter]
  push_cast
  apply sum_congr rfl
  intro value hValue
  rw [coprimeMoebiusCoefficient_eq_ite]
  by_cases hCoprime : modulus.Coprime value
  · rw [if_pos hCoprime]
    norm_cast
    simp [hCoprime]
  · rw [if_neg hCoprime]
    simp [hCoprime]

lemma coprimeMoebiusLogarithmicSum_bound_zero
    (scale : ℝ) (modulus : ℕ) :
    coprimeMoebiusLogarithmicSum scale 0 modulus = 0 := by
  simp [coprimeMoebiusLogarithmicSum]

lemma coprimeMoebiusLogarithmicSum_bound_one
    (scale : ℝ) (modulus : ℕ) :
    coprimeMoebiusLogarithmicSum scale 1 modulus = Real.log scale := by
  simp [coprimeMoebiusLogarithmicSum, coprimeMoebiusCoefficient_eq_ite]

lemma coprimeMoebiusLogarithmicSum_modulus_zero
    (scale : ℝ) (bound : ℕ) :
    coprimeMoebiusLogarithmicSum scale bound 0 =
      if 1 ≤ bound then Real.log scale else 0 := by
  rw [coprimeMoebiusLogarithmicSum]
  simp_rw [coprimeMoebiusCoefficient_modulus_zero]
  by_cases hBound : 1 ≤ bound
  · rw [if_pos hBound, sum_eq_single 1]
    · norm_num
    · intro value hValue hValueOne
      simp [hValueOne]
    · simp [hBound]
  · rw [if_neg hBound]
    have hBoundZero : bound = 0 := by omega
    subst bound
    simp

lemma coprimeMoebiusLogarithmicSum_modulus_one
    (scale : ℝ) (bound : ℕ) :
    coprimeMoebiusLogarithmicSum scale bound 1 =
      ∑ value ∈ Icc 1 bound,
        ((ArithmeticFunction.moebius value : ℂ) / (value : ℂ)) *
          (Real.log (scale / value) : ℂ) := by
  rw [coprimeMoebiusLogarithmicSum]
  apply sum_congr rfl
  intro value hValue
  rw [coprimeMoebiusCoefficient_eq_ite]
  simp

end Submission.SieveMoebiusLogarithmic
