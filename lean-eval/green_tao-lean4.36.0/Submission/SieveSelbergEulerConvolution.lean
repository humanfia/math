import Submission.SieveSelbergEulerModel
import Mathlib.NumberTheory.ArithmeticFunction.Misc

open scoped ArithmeticFunction.Moebius BigOperators

namespace Submission.SieveSelbergEulerConvolution

open Finset
open Submission.SieveExpansion
open Submission.SieveSelbergDiagonal
open Submission.SieveSelbergEulerModel

noncomputable def reciprocalScale
    (function : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.pdiv function
    (ArithmeticFunction.id : ArithmeticFunction ℝ)

@[simp] lemma reciprocalScale_apply
    (function : ArithmeticFunction ℝ) (value : ℕ) :
    reciprocalScale function value = function value / value := by
  simp [reciprocalScale, ArithmeticFunction.pdiv_apply,
    ArithmeticFunction.id_apply]

theorem reciprocalScale_mul
    (first second : ArithmeticFunction ℝ) :
    reciprocalScale (first * second) =
      reciprocalScale first * reciprocalScale second := by
  ext value
  by_cases hValue : value = 0
  · simp [hValue]
  rw [reciprocalScale_apply, ArithmeticFunction.mul_apply,
    Finset.sum_div, ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  rintro ⟨left, right⟩ hPair
  have hPairData := Nat.mem_divisorsAntidiagonal.mp hPair
  have hLeft : left ≠ 0 := by
    intro h
    apply hPairData.2
    simpa [h] using hPairData.1.symm
  have hRight : right ≠ 0 := by
    intro h
    apply hPairData.2
    simpa [h] using hPairData.1.symm
  rw [reciprocalScale_apply, reciprocalScale_apply]
  push_cast [← hPairData.1]
  field_simp

@[simp] theorem reciprocalScale_one :
    reciprocalScale (1 : ArithmeticFunction ℝ) = 1 := by
  ext value
  rcases value with _ | value
  · simp
  by_cases hValue : value + 1 = 1
  · simp [reciprocalScale_apply, hValue]
  · simp [reciprocalScale_apply, ArithmeticFunction.one_apply_ne hValue]

lemma reciprocalScale_isMultiplicative
    {function : ArithmeticFunction ℝ}
    (hFunction : function.IsMultiplicative) :
    (reciprocalScale function).IsMultiplicative := by
  exact hFunction.pdiv ArithmeticFunction.isMultiplicative_id.natCast

noncomputable def reciprocalTotientCoefficient
    (wModulus : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun divisor =>
    if Squarefree divisor ∧ wModulus.Coprime divisor then
      (Nat.totient divisor : ℝ)⁻¹
    else 0, by simp⟩

@[simp] lemma reciprocalTotientCoefficient_apply
    (wModulus divisor : ℕ) :
    reciprocalTotientCoefficient wModulus divisor =
      if Squarefree divisor ∧ wModulus.Coprime divisor then
        (Nat.totient divisor : ℝ)⁻¹
      else 0 := rfl

lemma reciprocalTotientCoefficient_isMultiplicative
    (wModulus : ℕ) :
    (reciprocalTotientCoefficient wModulus).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp, ?_⟩
  intro left right hLeft hRight hCoprime
  simp only [reciprocalTotientCoefficient_apply]
  rw [Nat.totient_mul hCoprime]
  have hRelPrime : IsRelPrime left right :=
    Nat.coprime_iff_isRelPrime.mp hCoprime
  simp only [squarefree_mul_iff, hRelPrime, true_and,
    Nat.coprime_mul_iff_right]
  split_ifs <;> simp_all [mul_inv_rev, mul_comm]

noncomputable def reciprocalEulerCorrection
    (wModulus : ℕ) : ArithmeticFunction ℝ :=
  reciprocalScale (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
    reciprocalTotientCoefficient wModulus

theorem reciprocalScale_zeta_mul_moebius :
    reciprocalScale (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        reciprocalScale (ArithmeticFunction.moebius : ArithmeticFunction ℝ) =
      1 := by
  rw [← reciprocalScale_mul,
    ArithmeticFunction.coe_zeta_mul_coe_moebius, reciprocalScale_one]

theorem reciprocalScale_zeta_mul_correction
    (wModulus : ℕ) :
    reciprocalScale (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
        reciprocalEulerCorrection wModulus =
      reciprocalTotientCoefficient wModulus := by
  rw [reciprocalEulerCorrection, ← mul_assoc,
    reciprocalScale_zeta_mul_moebius, one_mul]

theorem coprimeSquarefreeTotientReciprocalSum_eq_coefficientSum
    (level wModulus : ℕ) :
    coprimeSquarefreeTotientReciprocalSum level wModulus =
      ∑ divisor ∈ Icc 1 level,
        reciprocalTotientCoefficient wModulus divisor := by
  rw [coprimeSquarefreeTotientReciprocalSum,
    wCoprimeSquarefreeDivisorSupport, divisorSupport]
  simp only [Finset.sum_filter, reciprocalTotientCoefficient_apply]

end Submission.SieveSelbergEulerConvolution
