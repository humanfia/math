import Submission.CutConvolutionCorrelation
import Submission.CutConvolutionClosure

noncomputable section

namespace Submission.CutTestCorrelation

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.APLinearFormsBudget
open Submission.APLinearFormsCenteredBox
open Submission.ClosedTestDenseModel
open Submission.ClosedTestPolynomialControl
open Submission.CutConvolution
open Submission.CutConvolutionClosure
open Submission.CutConvolutionCorrelation

noncomputable def correlationValue {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant test : ZMod modulus → ℝ) : ℝ :=
  zmodAverage hModulus (fun value => (majorant value - 1) * test value)

def correlationSublevel {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) (error : ℝ) : Set (ZMod modulus → ℝ) :=
  {test | |correlationValue hModulus majorant test| ≤ error}

lemma correlationValue_add {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant first second : ZMod modulus → ℝ) :
    correlationValue hModulus majorant (first + second) =
      correlationValue hModulus majorant first +
        correlationValue hModulus majorant second := by
  rw [correlationValue, correlationValue, correlationValue]
  rw [show (fun value => (majorant value - 1) * (first + second) value) =
      (fun value => (majorant value - 1) * first value +
        (majorant value - 1) * second value) by
    funext value
    simp only [Pi.add_apply]
    ring]
  exact zmodAverage_add hModulus _ _

lemma correlationValue_smul {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) (scalar : ℝ) (test : ZMod modulus → ℝ) :
    correlationValue hModulus majorant (scalar • test) =
      scalar * correlationValue hModulus majorant test := by
  rw [correlationValue, correlationValue]
  rw [show (fun value => (majorant value - 1) * (scalar • test) value) =
      (fun value => scalar * ((majorant value - 1) * test value)) by
    funext value
    simp only [Pi.smul_apply, smul_eq_mul]
    ring]
  exact zmodAverage_smul hModulus scalar _

lemma convex_correlationSublevel {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) (error : ℝ) :
    Convex ℝ (correlationSublevel hModulus majorant error) := by
  intro first hFirst second hSecond firstWeight secondWeight
    hFirstWeight hSecondWeight hWeights
  change |correlationValue hModulus majorant
    (firstWeight • first + secondWeight • second)| ≤ error
  rw [correlationValue_add, correlationValue_smul, correlationValue_smul]
  change |correlationValue hModulus majorant first| ≤ error at hFirst
  change |correlationValue hModulus majorant second| ≤ error at hSecond
  rw [abs_le] at hFirst hSecond ⊢
  constructor <;> nlinarith

lemma continuous_correlationValue {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) :
    Continuous (correlationValue hModulus majorant) := by
  unfold correlationValue zmodAverage typeAverage
  fun_prop

lemma isClosed_correlationSublevel {modulus : ℕ} (hModulus : 0 < modulus)
    (majorant : ZMod modulus → ℝ) (error : ℝ) :
    IsClosed (correlationSublevel hModulus majorant error) := by
  rw [show correlationSublevel hModulus majorant error =
      correlationValue hModulus majorant ⁻¹' Set.Icc (-error) error by
    ext test
    simp [correlationSublevel, abs_le]]
  exact isClosed_Icc.preimage (continuous_correlationValue hModulus majorant)

theorem cutTestSet_testCorrelationControl
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hLengthModulus : rank + 2 < modulus)
    {linearFormsError testError : ℝ}
    (hLinearFormsError : 0 ≤ linearFormsError) (hTestError : 0 ≤ testError)
    (hPowerBudget :
      (centeredBoxExpansionCount (rank + 2) : ℝ) * linearFormsError ≤
        testError ^ (2 ^ (rank + 1)))
    {majorant : ZMod modulus → ℝ}
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
      linearFormsError modulus (Fact.out : modulus.Prime).pos majorant) :
    TestCorrelationControl (Fact.out : modulus.Prime).pos
      (cutTestSet rank modulus (Fact.out : modulus.Prime).pos) majorant testError := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let exponent := 2 ^ (rank + 1)
  have hExponent : exponent ≠ 0 := by
    exact pow_ne_zero _ (by norm_num)
  have hGenerator : ∀ generator ∈ cutGeneratorSet rank modulus hModulus,
      generator ∈ correlationSublevel hModulus majorant testError := by
    intro generator hGenerator
    obtain ⟨factors, hFactors, rfl⟩ := hGenerator
    have hPowered := generalizedConvolution_correlation_pow_le hLengthModulus
      hLinearFormsError hLinearForms hFactors
    have hComparison :
        |correlationValue hModulus majorant
          (generalizedConvolution hModulus factors)| ^ exponent ≤ testError ^ exponent := by
      exact hPowered.trans hPowerBudget
    change |correlationValue hModulus majorant
      (generalizedConvolution hModulus factors)| ≤ testError
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) hTestError hExponent).mp hComparison
  have hSigned : cutSignedGeneratorSet rank modulus hModulus ⊆
      correlationSublevel hModulus majorant testError := by
    rintro test (hPositive | ⟨positive, hPositive, rfl⟩)
    · exact hGenerator test hPositive
    · have hControl := hGenerator positive hPositive
      change |correlationValue hModulus majorant (fun value => -positive value)| ≤ testError
      have hNegation : correlationValue hModulus majorant (fun value => -positive value) =
          -correlationValue hModulus majorant positive := by
        rw [show (fun value => -positive value) = (-1 : ℝ) • positive by
          funext value
          simp]
        simpa using correlationValue_smul hModulus majorant (-1) positive
      rw [hNegation, abs_neg]
      exact hControl
  intro test hTest
  change test ∈ correlationSublevel hModulus majorant testError
  exact closedConvexHull_min hSigned
    (convex_correlationSublevel hModulus majorant testError)
    (isClosed_correlationSublevel hModulus majorant testError) hTest

theorem exists_linearFormsError_testPositivePartControl
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hLengthModulus : rank + 2 < modulus)
    {majorant : ZMod modulus → ℝ} (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    ∃ linearFormsError : ℝ, 0 < linearFormsError ∧ linearFormsError ≤ 1 ∧
      (LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
        linearFormsError modulus (Fact.out : modulus.Prime).pos majorant →
        TestPositivePartControl (Fact.out : modulus.Prime).pos
          (cutTestSet rank modulus (Fact.out : modulus.Prime).pos)
          majorant tolerance) := by
  let hModulus := (Fact.out : modulus.Prime).pos
  obtain ⟨testError, hTestErrorPositive, hTestErrorOne, hPositivePart⟩ :=
    exists_error_testPositivePartControl hModulus
      (cutTestSet_one rank modulus hModulus)
      (fun first hFirst second hSecond => cutTestSet_mul hModulus hFirst hSecond)
      (fun test hTest value => cutTestSet_bounded hModulus hTest value)
      hMajorantNonnegative hTolerance
  let exponent := 2 ^ (rank + 1)
  let expansion : ℝ := centeredBoxExpansionCount (rank + 2)
  have hExpansionPositive : 0 < expansion := by
    dsimp only [expansion, centeredBoxExpansionCount]
    positivity
  let linearFormsError := min 1 (testError ^ exponent / expansion)
  have hLinearFormsErrorPositive : 0 < linearFormsError := by
    apply lt_min zero_lt_one
    exact div_pos (pow_pos hTestErrorPositive exponent) hExpansionPositive
  have hLinearFormsErrorOne : linearFormsError ≤ 1 := min_le_left _ _
  refine ⟨linearFormsError, hLinearFormsErrorPositive, hLinearFormsErrorOne, ?_⟩
  intro hLinearForms
  apply hPositivePart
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

end Submission.CutTestCorrelation
