import Submission.CutTestCorrelation

namespace Submission.CutDenseModel

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.APLinearFormsBudget
open Submission.ClosedTestDenseModel
open Submission.CutConvolutionClosure
open Submission.CutTestCorrelation

theorem exists_cutDenseModel
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hLengthModulus : rank + 2 < modulus)
    {majorant sparse : ZMod modulus → ℝ} {density tolerance : ℝ}
    (hDensity : 0 < density) (hTolerance : 0 < tolerance)
    (hToleranceDensity : tolerance ≤ density / 2)
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hSparseMean : density ≤ zmodAverage (Fact.out : modulus.Prime).pos sparse) :
    ∃ linearFormsError : ℝ, 0 < linearFormsError ∧ linearFormsError ≤ 1 ∧
      (Submission.Pseudorandom.LinearFormsConditionWithin
        (apLinearFormsBudget (rank + 2)) linearFormsError modulus
          (Fact.out : modulus.Prime).pos majorant →
        ∃ model, IsTestDenseModel (Fact.out : modulus.Prime).pos
          (cutTestSet rank modulus (Fact.out : modulus.Prime).pos)
          sparse density tolerance model) := by
  let hModulus := (Fact.out : modulus.Prime).pos
  obtain ⟨linearFormsError, hErrorPositive, hErrorOne, hPositivePart⟩ :=
    exists_linearFormsError_testPositivePartControl hLengthModulus
      hMajorantNonnegative hTolerance
  refine ⟨linearFormsError, hErrorPositive, hErrorOne, ?_⟩
  intro hLinearForms
  exact finite_dense_model_of_testPositivePartControl hModulus
    (cutTestSet_nonempty rank modulus hModulus)
    (convex_cutTestSet rank modulus hModulus)
    (isCompact_cutTestSet rank modulus hModulus)
    (fun test hTest => cutTestSet_neg hModulus hTest)
    (cutTestSet_one rank modulus hModulus)
    hDensity hTolerance hToleranceDensity (hPositivePart hLinearForms)
    hSparseNonnegative hSparseMajorized hSparseMean

end Submission.CutDenseModel
