import Submission.APFamilyDensificationFinal
import Submission.ClosedTestUniformControl

namespace Submission.APFamilyDenseModel

noncomputable section

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.APLinearFormsBudget
open Submission.ClosedTestDenseModel
open Submission.CutConvolutionClosure
open Submission.APMaskedDualMoment
open Submission.APMaskedFamily
open Submission.APFamilyCount
open Submission.APFamilyDensificationFinal
open Submission.ClosedTestUniformControl

theorem exists_model_with_familyAPCount_close
    (rank : ℕ) (hRank : 0 < rank) {density countTolerance : ℝ}
    (hDensity : 0 < density) (hCountTolerance : 0 < countTolerance) :
    ∃ errorThreshold : ℝ, 0 < errorThreshold ∧
      ∀ {modulus : ℕ} [Fact modulus.Prime], rank + 2 < modulus →
      ∀ {error : ℝ} {majorant sparse : ZMod modulus → ℝ},
        0 ≤ error → error ≤ errorThreshold →
        (∀ value, 0 ≤ majorant value) →
        LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
          error modulus (Fact.out : modulus.Prime).pos majorant →
        (∀ value, 0 ≤ sparse value) →
        (∀ value, sparse value ≤ majorant value) →
        density ≤ zmodAverage (Fact.out : modulus.Prime).pos sparse →
        ∃ model : ZMod modulus → ℝ,
          (∀ value, 0 ≤ model value) ∧
          (∀ value, model value ≤ 1) ∧
          density / 2 ≤ zmodAverage (Fact.out : modulus.Prime).pos model ∧
          |familyAPCount (Fact.out : modulus.Prime).pos
              (fun _ : Fin (rank + 2) => sparse) -
            familyAPCount (Fact.out : modulus.Prime).pos
              (fun _ : Fin (rank + 2) => model)| ≤
              countTolerance := by
  obtain ⟨familyError, pairTolerance, hFamilyError, hPairTolerance,
      hPairToleranceOne, hFamilyComparison⟩ :=
    exists_fullFamily_countComparison rank hRank hCountTolerance
  let denseTolerance := min pairTolerance (density / 2)
  have hDenseTolerance : 0 < denseTolerance := by
    dsimp only [denseTolerance]
    positivity
  have hDensePair : denseTolerance ≤ pairTolerance := min_le_left _ _
  have hDenseDensity : denseTolerance ≤ density / 2 := min_le_right _ _
  obtain ⟨denseError, hDenseError, _hDenseErrorOne, hPositivePart⟩ :=
    exists_uniform_linearFormsError_testPositivePartControl rank hDenseTolerance
  let errorThreshold := min familyError denseError
  have hErrorThreshold : 0 < errorThreshold := by
    dsimp only [errorThreshold]
    positivity
  refine ⟨errorThreshold, hErrorThreshold, ?_⟩
  intro modulus _inst hLengthModulus error majorant sparse
    hErrorNonnegative hError hMajorantNonnegative hLinearForms
    hSparseNonnegative hSparseMajorized hSparseMean
  have hErrorFamily : error ≤ familyError :=
    hError.trans (min_le_left _ _)
  have hErrorDense : error ≤ denseError :=
    hError.trans (min_le_right _ _)
  have hLinearFormsDense : LinearFormsConditionWithin
      (apLinearFormsBudget (rank + 2)) denseError modulus
        (Fact.out : modulus.Prime).pos majorant := by
    intro arity forms family hFamily
    exact (hLinearForms arity forms family hFamily).trans hErrorDense
  have hControl := hPositivePart hLengthModulus hMajorantNonnegative hLinearFormsDense
  obtain ⟨model, hModel⟩ := finite_dense_model_of_testPositivePartControl
    (Fact.out : modulus.Prime).pos
    (cutTestSet_nonempty rank modulus (Fact.out : modulus.Prime).pos)
    (convex_cutTestSet rank modulus (Fact.out : modulus.Prime).pos)
    (isCompact_cutTestSet rank modulus (Fact.out : modulus.Prime).pos)
    (fun test hTest => cutTestSet_neg (Fact.out : modulus.Prime).pos hTest)
    (cutTestSet_one rank modulus (Fact.out : modulus.Prime).pos)
    hDensity hDenseTolerance hDenseDensity hControl hSparseNonnegative
    hSparseMajorized hSparseMean
  let sparseFamily : Fin (rank + 2) → ZMod modulus → ℝ := fun _ => sparse
  let modelFamily : Fin (rank + 2) → ZMod modulus → ℝ := fun _ => model
  have hMaskedFamily : IsMaskedFamily (Fact.out : modulus.Prime).pos Finset.univ
      majorant sparseFamily modelFamily pairTolerance := by
    refine {
      sparse_nonnegative := ?_
      sparse_majorized := ?_
      model_nonnegative := ?_
      model_bounded := ?_
      discrepancy := ?_ }
    · intro index value
      exact hSparseNonnegative value
    · intro index value
      simpa [sparseFamily, maskedMajorant] using hSparseMajorized value
    · intro index value
      exact hModel.nonnegative value
    · intro index value
      exact hModel.bounded value
    · intro coordinate test hTest
      exact (hModel.discrepancy test hTest).trans hDensePair
  have hCount := hFamilyComparison hLengthModulus hErrorNonnegative hErrorFamily
    hMajorantNonnegative hLinearForms hMaskedFamily
  refine ⟨model, hModel.nonnegative, hModel.bounded, hModel.dense, ?_⟩
  simpa only [sparseFamily, modelFamily] using hCount

end

end Submission.APFamilyDenseModel
