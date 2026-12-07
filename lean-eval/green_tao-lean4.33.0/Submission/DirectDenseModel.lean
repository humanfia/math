import Submission.CubeProductProducer
import Submission.UniformTransference

namespace Submission.DirectDenseModel

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.CubeProductControl
open Submission.CubeProductConclusion
open Submission.CubeProductProducer
open Submission.UniformTransference

noncomputable def denseModelBudget (length : ℕ) (tolerance : ℝ)
    (hTolerance : 0 < tolerance) : ComplexityBudget :=
  let uniform := uniformPositivePartLinearFormsBudget length tolerance hTolerance
  let cube := cubeLinearFormsBudget length
    (uniformPositivePartProductBudget length tolerance hTolerance)
  { variableCount := max uniform.variableCount cube.variableCount
    formCount := max uniform.formCount cube.formCount
    coefficientBound := max uniform.coefficientBound cube.coefficientBound
    correlationTermCount := uniform.correlationTermCount
    momentOrder := uniform.momentOrder
    momentValueBound := uniform.momentValueBound }

lemma denseModelBudget_dominates_uniform (length : ℕ) (tolerance : ℝ)
    (hTolerance : 0 < tolerance) :
    (denseModelBudget length tolerance hTolerance).Dominates
      (uniformPositivePartLinearFormsBudget length tolerance hTolerance) := by
  exact ⟨le_max_left _ _, le_max_left _ _, le_max_left _ _, le_rfl, le_rfl, le_rfl⟩

lemma denseModelBudget_linearFormsDominates_cube (length : ℕ) (tolerance : ℝ)
    (hTolerance : 0 < tolerance) :
    (denseModelBudget length tolerance hTolerance).LinearFormsDominates
      (cubeLinearFormsBudget length
        (uniformPositivePartProductBudget length tolerance hTolerance)) := by
  exact ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _⟩

lemma cubePseudorandom_of_linearFormsDominates
    {length productBudget modulus : ℕ} {larger : ComplexityBudget} {error : ℝ}
    {majorant : ZMod modulus → ℝ} (hModulus : 0 < modulus)
    (hBudget : larger.LinearFormsDominates (cubeLinearFormsBudget length productBudget))
    (hPseudorandom : IsPseudorandomWithin length larger error modulus hModulus majorant) :
    IsPseudorandomWithin length (cubeLinearFormsBudget length productBudget)
      error modulus hModulus majorant where
  two_le_length := hPseudorandom.two_le_length
  length_lt_modulus := hPseudorandom.length_lt_modulus
  error_nonnegative := hPseudorandom.error_nonnegative
  majorant_nonnegative := hPseudorandom.majorant_nonnegative
  normalized := hPseudorandom.normalized
  linear_forms := by
    intro arity forms family hFamily
    exact hPseudorandom.linear_forms arity forms family
      (hFamily.monoLinearForms hBudget)
  correlation := by
    refine ⟨{
      witness := fun _shift => 0
      witness_nonnegative := fun _shift => le_rfl
      witness_zero_le := by positivity
      moment_le := ?_
      correlation_le := ?_ }⟩
    · intro exponent _hExponent hExponent
      simp only [cubeLinearFormsBudget] at hExponent
      omega
    · intro terms _hTerms hTerms _shifts
      simp only [cubeLinearFormsBudget] at hTerms
      omega

lemma uniformPositivePartCoefficientBound_pos (length : ℕ) {tolerance : ℝ}
    (hTolerance : 0 < tolerance) :
    0 < uniformPositivePartCoefficientBound length tolerance hTolerance := by
  exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)

lemma uniformPositivePartProductError_pos (length : ℕ) {tolerance : ℝ}
    (hTolerance : 0 < tolerance) :
    0 < uniformPositivePartProductError length tolerance hTolerance := by
  unfold uniformPositivePartProductError
  exact div_pos hTolerance
    (mul_pos (by norm_num) (uniformPositivePartCoefficientBound_pos length hTolerance))

lemma uniformPositivePartProductError_le_one (length : ℕ) {tolerance : ℝ}
    (hTolerance : 0 < tolerance) (hToleranceOne : tolerance ≤ 1) :
    uniformPositivePartProductError length tolerance hTolerance ≤ 1 := by
  unfold uniformPositivePartProductError
  have hCoefficient : (1 : ℝ) ≤
      uniformPositivePartCoefficientBound length tolerance hTolerance :=
    le_max_right _ _
  have hDenominator : (1 : ℝ) ≤
      4 * uniformPositivePartCoefficientBound length tolerance hTolerance := by
    nlinarith
  exact (div_le_self hTolerance.le hDenominator).trans hToleranceOne

lemma dualProductThreshold_pos (length productBudget : ℕ) {targetError : ℝ}
    (hTarget : 0 < targetError) :
    0 < dualProductPseudorandomErrorThreshold length productBudget targetError := by
  unfold dualProductPseudorandomErrorThreshold
  exact lt_min zero_lt_one <| div_pos (pow_pos hTarget _)
    (by exact_mod_cast dualProductScale_pos length productBudget)

noncomputable def denseModelPseudorandomErrorThreshold
    (length : ℕ) (tolerance : ℝ) (hTolerance : 0 < tolerance) : ℝ :=
  min (uniformPositivePartPseudorandomErrorThreshold length tolerance)
    (dualProductPseudorandomErrorThreshold length
      (uniformPositivePartProductBudget length tolerance hTolerance)
      (uniformPositivePartProductError length tolerance hTolerance))

lemma denseModelPseudorandomErrorThreshold_pos
    (length : ℕ) {tolerance : ℝ} (hTolerance : 0 < tolerance) :
    0 < denseModelPseudorandomErrorThreshold length tolerance hTolerance := by
  apply lt_min
  · simp [uniformPositivePartPseudorandomErrorThreshold]
  · exact dualProductThreshold_pos _ _ (uniformPositivePartProductError_pos length hTolerance)

theorem finite_dense_model_of_pseudorandomWithin
    (length : ℕ) {density tolerance : ℝ} (hDensity : 0 < density)
    (hTolerance : 0 < tolerance) (hToleranceOne : tolerance ≤ 1)
    (hToleranceDensity : tolerance ≤ density / 2)
    {modulus : ℕ} [NeZero modulus] (hModulus : 0 < modulus)
    {pseudorandomError : ℝ} {majorant sparse : ZMod modulus → ℝ}
    (hPseudorandom : IsPseudorandomWithin length
      (denseModelBudget length tolerance hTolerance) pseudorandomError modulus
        hModulus majorant)
    (hError : pseudorandomError ≤
      denseModelPseudorandomErrorThreshold length tolerance hTolerance)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hSparseMean : density ≤ zmodAverage hModulus sparse) :
    ∃ model, IsDenseModel length hModulus majorant sparse density tolerance model := by
  have hCubePseudorandom := cubePseudorandom_of_linearFormsDominates hModulus
    (denseModelBudget_linearFormsDominates_cube length tolerance hTolerance)
    hPseudorandom
  have hProductControl := dualProductControl_of_pseudorandomWithin hModulus
    (uniformPositivePartProductError_pos length hTolerance)
    (uniformPositivePartProductError_le_one length hTolerance hToleranceOne)
    hCubePseudorandom (hError.trans (min_le_right _ _))
  exact finite_dense_model_of_uniformDualProductControl length hDensity hTolerance
    hToleranceDensity hModulus hPseudorandom
    (denseModelBudget_dominates_uniform length tolerance hTolerance).linearForms
    (hError.trans (min_le_left _ _)) hProductControl hSparseNonnegative
    hSparseMajorized hSparseMean

end Submission.DirectDenseModel
