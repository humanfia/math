import Submission.CutTestCorrelation

namespace Submission.ClosedTestUniformControl

noncomputable section

open Submission.FiniteAverage
open Submission.Transference
open Submission.Pseudorandom
open Submission.APLinearFormsBudget
open Submission.APLinearFormsCenteredBox
open Submission.ClosedTestDenseModel
open Submission.ClosedTestPolynomialControl
open Submission.CutConvolutionClosure
open Submission.CutTestCorrelation

theorem exists_uniform_error_testPositivePartControl
    {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∃ error : ℝ, 0 < error ∧ error ≤ 1 ∧
      ∀ {modulus : ℕ} (hModulus : 0 < modulus)
        {tests : Set (ZMod modulus → ℝ)},
        (fun _ => 1) ∈ tests →
        (∀ first ∈ tests, ∀ second ∈ tests,
          (fun value => first value * second value) ∈ tests) →
        (∀ test ∈ tests, ∀ value, |test value| ≤ 1) →
        ∀ {majorant : ZMod modulus → ℝ},
          (∀ value, 0 ≤ majorant value) →
          TestCorrelationControl hModulus tests majorant error →
          TestPositivePartControl hModulus tests majorant tolerance := by
  have hContinuous : ContinuousOn (fun value : ℝ => max value 0) (Set.Icc (-1) 1) :=
    (continuous_id.max continuous_const).continuousOn
  obtain ⟨polynomial, hPolynomial⟩ := exists_polynomial_near_of_continuousOn
    (-1) 1 (fun value : ℝ => max value 0) hContinuous (tolerance / 12) (by positivity)
  let coefficientBound := max (polynomialCoefficientMass polynomial) 1
  let error := min 1 (tolerance / (4 * coefficientBound))
  have hCoefficientPositive : 0 < coefficientBound :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hErrorPositive : 0 < error :=
    lt_min zero_lt_one (div_pos hTolerance (mul_pos (by norm_num) hCoefficientPositive))
  refine ⟨error, hErrorPositive, min_le_left _ _, ?_⟩
  intro modulus hModulus tests hOne hMul hBounded majorant hMajorantNonnegative
    hControl test hTest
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

theorem exists_uniform_linearFormsError_testPositivePartControl
    (rank : ℕ) {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∃ linearFormsError : ℝ, 0 < linearFormsError ∧ linearFormsError ≤ 1 ∧
      ∀ {modulus : ℕ} [Fact modulus.Prime], rank + 2 < modulus →
      ∀ {majorant : ZMod modulus → ℝ},
        (∀ value, 0 ≤ majorant value) →
        LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
          linearFormsError modulus (Fact.out : modulus.Prime).pos majorant →
        TestPositivePartControl (Fact.out : modulus.Prime).pos
          (cutTestSet rank modulus (Fact.out : modulus.Prime).pos)
          majorant tolerance := by
  obtain ⟨testError, hTestErrorPositive, hTestErrorOne, hPositivePart⟩ :=
    exists_uniform_error_testPositivePartControl hTolerance
  let exponent := 2 ^ (rank + 1)
  let expansion : ℝ := centeredBoxExpansionCount (rank + 2)
  have hExpansionPositive : 0 < expansion := by
    dsimp only [expansion, centeredBoxExpansionCount]
    positivity
  let linearFormsError := min 1 (testError ^ exponent / expansion)
  have hLinearFormsErrorPositive : 0 < linearFormsError := by
    apply lt_min zero_lt_one
    exact div_pos (pow_pos hTestErrorPositive exponent) hExpansionPositive
  refine ⟨linearFormsError, hLinearFormsErrorPositive, min_le_left _ _, ?_⟩
  intro modulus _inst hLengthModulus majorant hMajorantNonnegative hLinearForms
  apply hPositivePart (Fact.out : modulus.Prime).pos
    (cutTestSet_one rank modulus (Fact.out : modulus.Prime).pos)
    (fun first hFirst second hSecond =>
      cutTestSet_mul (Fact.out : modulus.Prime).pos hFirst hSecond)
    (fun test hTest value =>
      cutTestSet_bounded (Fact.out : modulus.Prime).pos hTest value)
    hMajorantNonnegative
  apply cutTestSet_testCorrelationControl hLengthModulus
    hLinearFormsErrorPositive.le hTestErrorPositive.le
  · have hErrorQuotient : linearFormsError ≤ testError ^ exponent / expansion :=
      min_le_right _ _
    calc
      (centeredBoxExpansionCount (rank + 2) : ℝ) * linearFormsError =
          expansion * linearFormsError := rfl
      _ ≤ expansion * (testError ^ exponent / expansion) :=
        mul_le_mul_of_nonneg_left hErrorQuotient hExpansionPositive.le
      _ = testError ^ exponent := by field_simp
  · exact hLinearForms

end

end Submission.ClosedTestUniformControl
