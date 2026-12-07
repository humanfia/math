import Submission.ClosedTestDenseModel

noncomputable section

open scoped Polynomial

namespace Submission.ClosedTestPolynomialControl

open Submission.FiniteAverage
open Submission.Transference
open Submission.ClosedTestDenseModel

def TestCorrelationControl {modulus : ℕ} (hModulus : 0 < modulus)
    (tests : Set (ZMod modulus → ℝ)) (majorant : ZMod modulus → ℝ)
    (error : ℝ) : Prop :=
  ∀ test ∈ tests,
    |zmodAverage hModulus (fun value => (majorant value - 1) * test value)| ≤ error

lemma test_pow_mem {modulus : ℕ} {tests : Set (ZMod modulus → ℝ)}
    (hOne : (fun _ => 1) ∈ tests)
    (hMul : ∀ first ∈ tests, ∀ second ∈ tests,
      (fun value => first value * second value) ∈ tests)
    {test : ZMod modulus → ℝ} (hTest : test ∈ tests) :
    ∀ exponent : ℕ, (fun value => test value ^ exponent) ∈ tests := by
  intro exponent
  induction exponent with
  | zero => simpa using hOne
  | succ exponent induction =>
      simpa [pow_succ] using hMul _ induction test hTest

theorem polynomialCorrelation_of_testCorrelation
    {modulus : ℕ} (hModulus : 0 < modulus)
    {tests : Set (ZMod modulus → ℝ)}
    (hOne : (fun _ => 1) ∈ tests)
    (hMul : ∀ first ∈ tests, ∀ second ∈ tests,
      (fun value => first value * second value) ∈ tests)
    {majorant : ZMod modulus → ℝ} {error : ℝ}
    (hError : 0 ≤ error)
    (hControl : TestCorrelationControl hModulus tests majorant error)
    (polynomial : ℝ[X]) {test : ZMod modulus → ℝ} (hTest : test ∈ tests) :
    |zmodAverage hModulus (fun value =>
      (majorant value - 1) * polynomial.eval (test value))| ≤
        polynomialCoefficientMass polynomial * error := by
  classical
  have hPower : ∀ exponent ∈ polynomial.support,
      |zmodAverage hModulus (fun value =>
        (majorant value - 1) * test value ^ exponent)| ≤ error := by
    intro exponent _hExponent
    exact hControl _ (test_pow_mem hOne hMul hTest exponent)
  have hExpansion :
      zmodAverage hModulus (fun value =>
          (majorant value - 1) * polynomial.eval (test value)) =
        ∑ exponent ∈ polynomial.support, polynomial.coeff exponent *
          zmodAverage hModulus (fun value =>
            (majorant value - 1) * test value ^ exponent) := by
    rw [show (fun value => (majorant value - 1) * polynomial.eval (test value)) =
        (fun value => ∑ exponent ∈ polynomial.support,
          polynomial.coeff exponent *
            ((majorant value - 1) * test value ^ exponent)) by
      funext value
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro exponent hExponent
      ring]
    rw [zmodAverage_finset_sum]
    apply Finset.sum_congr rfl
    intro exponent hExponent
    rw [zmodAverage_smul]
  rw [hExpansion]
  calc
    |∑ exponent ∈ polynomial.support, polynomial.coeff exponent *
        zmodAverage hModulus (fun value =>
          (majorant value - 1) * test value ^ exponent)| ≤
      ∑ exponent ∈ polynomial.support,
        |polynomial.coeff exponent * zmodAverage hModulus (fun value =>
          (majorant value - 1) * test value ^ exponent)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ exponent ∈ polynomial.support, |polynomial.coeff exponent| * error := by
      apply Finset.sum_le_sum
      intro exponent hExponent
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hPower exponent hExponent) (abs_nonneg _)
    _ = polynomialCoefficientMass polynomial * error := by
      rw [polynomialCoefficientMass, Finset.sum_mul]

theorem exists_error_testPositivePartControl
    {modulus : ℕ} (hModulus : 0 < modulus)
    {tests : Set (ZMod modulus → ℝ)}
    (hOne : (fun _ => 1) ∈ tests)
    (hMul : ∀ first ∈ tests, ∀ second ∈ tests,
      (fun value => first value * second value) ∈ tests)
    (hBounded : ∀ test ∈ tests, ∀ value, |test value| ≤ 1)
    {majorant : ZMod modulus → ℝ} (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∃ error : ℝ, 0 < error ∧ error ≤ 1 ∧
      (TestCorrelationControl hModulus tests majorant error →
        TestPositivePartControl hModulus tests majorant tolerance) := by
  have hContinuous : ContinuousOn (fun value : ℝ => max value 0) (Set.Icc (-1) 1) :=
    (continuous_id.max continuous_const).continuousOn
  obtain ⟨polynomial, hPolynomial⟩ := exists_polynomial_near_of_continuousOn
    (-1) 1 (fun value : ℝ => max value 0) hContinuous (tolerance / 12) (by positivity)
  let coefficientBound := max (polynomialCoefficientMass polynomial) 1
  let error := min 1 (tolerance / (4 * coefficientBound))
  have hCoefficientPositive : 0 < coefficientBound := by
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hErrorPositive : 0 < error := by
    exact lt_min zero_lt_one (div_pos hTolerance (mul_pos (by norm_num) hCoefficientPositive))
  refine ⟨error, hErrorPositive, min_le_left _ _, ?_⟩
  intro hControl test hTest
  have hErrorNonnegative : 0 ≤ error := hErrorPositive.le
  have hMajorantMean : zmodAverage hModulus majorant ≤ 2 := by
    have hMean := hControl (fun _ => 1) hOne
    have hErrorOne : error ≤ 1 := min_le_left _ _
    simp only [mul_one, zmodAverage_sub, zmodAverage_const] at hMean
    rw [abs_le] at hMean
    linarith
  have hPolynomialAverage := polynomialCorrelation_of_testCorrelation hModulus
    hOne hMul hErrorNonnegative hControl polynomial hTest
  have hMassBound : polynomialCoefficientMass polynomial ≤ coefficientBound :=
    le_max_left _ _
  have hErrorBound : error ≤ tolerance / (4 * coefficientBound) := min_le_right _ _
  have hPolynomialSmall : polynomialCoefficientMass polynomial * error ≤ tolerance / 4 := by
    have hMassNonnegative := polynomialCoefficientMass_nonnegative polynomial
    have hFirst := mul_le_mul hMassBound hErrorBound hErrorNonnegative
      hCoefficientPositive.le
    calc
      polynomialCoefficientMass polynomial * error ≤
          coefficientBound * (tolerance / (4 * coefficientBound)) := hFirst
      _ = tolerance / 4 := by field_simp
  let difference : ZMod modulus → ℝ := fun value =>
    (majorant value - 1) *
      (positivePartFunction test value - polynomial.eval (test value))
  have hDifferencePointwise : ∀ value,
      |difference value| ≤ (majorant value + 1) * (tolerance / 12) := by
    intro value
    have hTestInterval : test value ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp (hBounded test hTest value)
    have hApproximation := hPolynomial (test value) hTestInterval
    have hApproximation' :
        |max (test value) 0 - polynomial.eval (test value)| ≤ tolerance / 12 := by
      simpa only [abs_sub_comm] using hApproximation.le
    have hMajorantAbs : |majorant value - 1| ≤ majorant value + 1 := by
      calc
        |majorant value - 1| ≤ |majorant value| + |(1 : ℝ)| := abs_sub _ _
        _ = majorant value + 1 := by simp [abs_of_nonneg (hMajorantNonnegative value)]
    dsimp only [difference, positivePartFunction]
    rw [abs_mul]
    exact mul_le_mul hMajorantAbs hApproximation' (abs_nonneg _)
      (by linarith [hMajorantNonnegative value])
  have hDifferenceAverage : |zmodAverage hModulus difference| ≤ tolerance / 4 := by
    calc
      |zmodAverage hModulus difference| ≤
          zmodAverage hModulus (fun value => |difference value|) :=
        abs_zmodAverage_le_average_abs hModulus difference
      _ ≤ zmodAverage hModulus
          (fun value => (majorant value + 1) * (tolerance / 12)) :=
        zmodAverage_mono hModulus hDifferencePointwise
      _ = (tolerance / 12) * (zmodAverage hModulus majorant + 1) := by
        rw [show (fun value => (majorant value + 1) * (tolerance / 12)) =
            (fun value => (tolerance / 12) * (majorant value + 1)) by
          funext value
          ring, zmodAverage_smul, zmodAverage_add, zmodAverage_const]
      _ ≤ tolerance / 4 := by nlinarith
  have hDecomposition :
      zmodAverage hModulus (fun value =>
          (majorant value - 1) * positivePartFunction test value) =
        zmodAverage hModulus (fun value =>
          (majorant value - 1) * polynomial.eval (test value)) +
          zmodAverage hModulus difference := by
    rw [← zmodAverage_add]
    congr 1
    funext value
    dsimp only [difference]
    ring
  change zmodAverage hModulus (fun value =>
    (majorant value - 1) * positivePartFunction test value) ≤ tolerance
  rw [hDecomposition]
  calc
    zmodAverage hModulus (fun value =>
          (majorant value - 1) * polynomial.eval (test value)) +
        zmodAverage hModulus difference ≤
      |zmodAverage hModulus (fun value =>
          (majorant value - 1) * polynomial.eval (test value))| +
        |zmodAverage hModulus difference| :=
      add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ tolerance / 4 + tolerance / 4 :=
      add_le_add (hPolynomialAverage.trans hPolynomialSmall) hDifferenceAverage
    _ ≤ tolerance := by linarith

end Submission.ClosedTestPolynomialControl
