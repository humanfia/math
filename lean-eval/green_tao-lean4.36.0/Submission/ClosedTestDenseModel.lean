import Submission.APLinearFormsEstimate

noncomputable section

namespace Submission.ClosedTestDenseModel

open Submission.FiniteAverage
open Submission.Transference

def TestDiscrepancy {modulus : ℕ} (hModulus : 0 < modulus)
    (tests : Set (ZMod modulus → ℝ)) (first second : ZMod modulus → ℝ)
    (tolerance : ℝ) : Prop :=
  ∀ test ∈ tests,
    |zmodAverage hModulus (fun value =>
      (first value - second value) * test value)| ≤ tolerance

def TestPositivePartControl {modulus : ℕ} (hModulus : 0 < modulus)
    (tests : Set (ZMod modulus → ℝ)) (majorant : ZMod modulus → ℝ)
    (tolerance : ℝ) : Prop :=
  ∀ test ∈ tests,
    averagePairing hModulus (fun value => majorant value - 1)
      (positivePartFunction test) ≤ tolerance

structure IsTestDenseModel {modulus : ℕ} (hModulus : 0 < modulus)
    (tests : Set (ZMod modulus → ℝ)) (sparse : ZMod modulus → ℝ)
    (density tolerance : ℝ) (model : ZMod modulus → ℝ) : Prop where
  nonnegative : ∀ value, 0 ≤ model value
  bounded : ∀ value, model value ≤ 1
  dense : density / 2 ≤ zmodAverage hModulus model
  discrepancy : TestDiscrepancy hModulus tests sparse model tolerance

theorem exists_model_of_testPositivePartControl
    {modulus : ℕ} (hModulus : 0 < modulus)
    {tests : Set (ZMod modulus → ℝ)}
    (hTestsNonempty : tests.Nonempty) (hTestsConvex : Convex ℝ tests)
    (hTestsCompact : IsCompact tests)
    (hTestsNeg : ∀ test ∈ tests, (fun value => -test value) ∈ tests)
    {majorant sparse : ZMod modulus → ℝ} {tolerance : ℝ}
    (hTolerance : 0 < tolerance)
    (hControl : TestPositivePartControl hModulus tests majorant tolerance)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value) :
    ∃ model, model ∈ modelCube modulus ∧
      TestDiscrepancy hModulus tests sparse model tolerance := by
  by_contra hNoModel
  have hFailure : ∀ model ∈ modelCube modulus,
      ∃ test ∈ tests,
        tolerance < denseModelPayoff hModulus sparse model test := by
    intro model hModel
    by_contra hNoTest
    have hUpper : ∀ test ∈ tests,
        denseModelPayoff hModulus sparse model test ≤ tolerance := by
      intro test hTest
      exact le_of_not_gt fun hLarger => hNoTest ⟨test, hTest, hLarger⟩
    have hAbsolute : TestDiscrepancy hModulus tests sparse model tolerance := by
      intro test hTest
      rw [← denseModelPayoff_eq_average]
      rw [abs_le]
      constructor
      · have hNegated := hUpper (fun value => -test value) (hTestsNeg test hTest)
        rw [denseModelPayoff_neg_test] at hNegated
        linarith
      · exact hUpper test hTest
    exact hNoModel ⟨model, hModel, hAbsolute⟩
  obtain ⟨minimizer, hMinimizer, separatingTest, hSeparatingTest, hSaddle⟩ :=
    Sion.exists_isSaddlePointOn
      (X := modelCube modulus) (Y := tests)
      (f := denseModelPayoff hModulus sparse)
      (modelCube_nonempty modulus) (convex_modelCube modulus)
      (isCompact_modelCube modulus)
      (fun test _ =>
        (continuous_denseModelPayoff_model hModulus sparse test).continuousOn.lowerSemicontinuousOn)
      (fun test _ => quasiconvexOn_denseModelPayoff_model hModulus sparse test)
      hTestsConvex hTestsNonempty hTestsCompact
      (fun model _ =>
        (continuous_denseModelPayoff_test hModulus sparse model).continuousOn.upperSemicontinuousOn)
      (fun model _ => by
        apply ConcaveOn.quasiconcaveOn
        refine ⟨hTestsConvex, ?_⟩
        intro first hFirst second hSecond firstWeight secondWeight hFirstWeight hSecondWeight hWeights
        change firstWeight * denseModelPayoff hModulus sparse model first +
            secondWeight * denseModelPayoff hModulus sparse model second ≤
          denseModelPayoff hModulus sparse model
            (firstWeight • first + secondWeight • second)
        rw [denseModelPayoff_affine_test])
  obtain ⟨test, hTest, hTestLarger⟩ := hFailure minimizer hMinimizer
  have hSeparatesMinimizer :
      tolerance < denseModelPayoff hModulus sparse minimizer separatingTest :=
    hTestLarger.trans_le (hSaddle minimizer hMinimizer test hTest)
  have hSeparatesIndicator :
      tolerance < denseModelPayoff hModulus sparse
        (positiveIndicator separatingTest) separatingTest :=
    hSeparatesMinimizer.trans_le
      (hSaddle (positiveIndicator separatingTest)
        (positiveIndicator_mem_modelCube separatingTest)
        separatingTest hSeparatingTest)
  have hDomination := denseModelPayoff_positiveIndicator_le hModulus separatingTest
    hSparseNonnegative hSparseMajorized
  have hControlled := hControl separatingTest hSeparatingTest
  linarith

theorem finite_dense_model_of_testPositivePartControl
    {modulus : ℕ} (hModulus : 0 < modulus)
    {tests : Set (ZMod modulus → ℝ)}
    (hTestsNonempty : tests.Nonempty) (hTestsConvex : Convex ℝ tests)
    (hTestsCompact : IsCompact tests)
    (hTestsNeg : ∀ test ∈ tests, (fun value => -test value) ∈ tests)
    (hTestsOne : (fun _ => 1) ∈ tests)
    {majorant sparse : ZMod modulus → ℝ} {density tolerance : ℝ}
    (hDensity : 0 < density) (hTolerance : 0 < tolerance)
    (hToleranceDensity : tolerance ≤ density / 2)
    (hControl : TestPositivePartControl hModulus tests majorant tolerance)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hSparseMean : density ≤ zmodAverage hModulus sparse) :
    ∃ model, IsTestDenseModel hModulus tests sparse density tolerance model := by
  obtain ⟨model, hModel, hDiscrepancy⟩ :=
    exists_model_of_testPositivePartControl hModulus hTestsNonempty hTestsConvex
      hTestsCompact hTestsNeg hTolerance hControl hSparseNonnegative hSparseMajorized
  refine ⟨model, fun value => (hModel value).1, fun value => (hModel value).2, ?_,
    hDiscrepancy⟩
  have hMeanDifference := hDiscrepancy (fun _ => 1) hTestsOne
  simp only [mul_one, zmodAverage_sub] at hMeanDifference
  have hUpperDifference := (abs_le.mp hMeanDifference).2
  linarith

end Submission.ClosedTestDenseModel
