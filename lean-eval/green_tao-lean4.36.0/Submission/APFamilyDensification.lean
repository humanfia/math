import Submission.APMaskedFamily
import Submission.APBoundedCut

namespace Submission.APFamilyDensification

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.APLinearFormsBudget
open Submission.APDensificationCap
open Submission.APMaskedDualMoment
open Submission.APFamilyCap
open Submission.APFamilyCount
open Submission.APMaskedFamily
open Submission.CutConvolutionClosure
open Submission.ClosedTestDenseModel

lemma IsMaskedFamily.monoTolerance
    {rank modulus : ℕ} {hModulus : 0 < modulus}
    {active : Finset (Fin (rank + 2))} {majorant : ZMod modulus → ℝ}
    {sparse model : Fin (rank + 2) → ZMod modulus → ℝ}
    {firstTolerance secondTolerance : ℝ}
    (hTolerance : firstTolerance ≤ secondTolerance)
    (hFamily : IsMaskedFamily hModulus active majorant sparse model firstTolerance) :
    IsMaskedFamily hModulus active majorant sparse model secondTolerance := by
  refine {
    sparse_nonnegative := hFamily.sparse_nonnegative
    sparse_majorized := hFamily.sparse_majorized
    model_nonnegative := hFamily.model_nonnegative
    model_bounded := hFamily.model_bounded
    discrepancy := ?_ }
  intro coordinate test hTest
  exact (hFamily.discrepancy coordinate test hTest).trans hTolerance

lemma update_common_isMaskedFamily
    {rank modulus : ℕ} {hModulus : 0 < modulus}
    {active : Finset (Fin (rank + 2))} {majorant : ZMod modulus → ℝ}
    {sparse model : Fin (rank + 2) → ZMod modulus → ℝ}
    {pairTolerance : ℝ} (hPairTolerance : 0 ≤ pairTolerance)
    (hFamily : IsMaskedFamily hModulus active majorant sparse model pairTolerance)
    (coordinate : Fin (rank + 2)) {common : ZMod modulus → ℝ}
    (hCommonNonnegative : ∀ value, 0 ≤ common value)
    (hCommonBounded : ∀ value, common value ≤ 1) :
    IsMaskedFamily hModulus (active.erase coordinate) majorant
      (Function.update sparse coordinate common)
      (Function.update model coordinate common) pairTolerance := by
  classical
  refine {
    sparse_nonnegative := ?_
    sparse_majorized := ?_
    model_nonnegative := ?_
    model_bounded := ?_
    discrepancy := ?_ }
  · intro index value
    by_cases hIndex : index = coordinate
    · subst index
      simpa using hCommonNonnegative value
    · simpa [Function.update, hIndex] using hFamily.sparse_nonnegative index value
  · intro index value
    by_cases hIndex : index = coordinate
    · subst index
      simp [Function.update, maskedMajorant, hCommonBounded value]
    · simpa [Function.update, maskedMajorant, hIndex] using
        hFamily.sparse_majorized index value
  · intro index value
    by_cases hIndex : index = coordinate
    · subst index
      simpa using hCommonNonnegative value
    · simpa [Function.update, hIndex] using hFamily.model_nonnegative index value
  · intro index value
    by_cases hIndex : index = coordinate
    · subst index
      simpa using hCommonBounded value
    · simpa [Function.update, hIndex] using hFamily.model_bounded index value
  · intro index
    by_cases hIndex : index = coordinate
    · subst index
      intro test hTest
      simpa [Function.update] using hPairTolerance
    · simpa [Function.update, hIndex] using hFamily.discrepancy index

lemma dualAP_nonnegative_le_one
    {length modulus : ℕ} (hModulus : 0 < modulus)
    (coordinate : Fin length) (functions : Fin length → ZMod modulus → ℝ)
    (hFunctionsNonnegative : ∀ index value, 0 ≤ functions index value)
    (hFunctionsBounded : ∀ index value, functions index value ≤ 1) :
    ∀ value, 0 ≤ dualAP hModulus coordinate functions value ∧
      dualAP hModulus coordinate functions value ≤ 1 := by
  intro value
  constructor
  · exact Submission.APDensificationCap.dualAP_nonnegative hModulus coordinate functions
      hFunctionsNonnegative value
  · unfold dualAP
    calc
      zmodAverage hModulus (fun step =>
          ∏ index ∈ (Finset.univ : Finset (Fin length)).erase coordinate,
            functions index (value + apOffset coordinate index * step)) ≤
          zmodAverage hModulus (fun _step => 1) := by
        apply zmodAverage_mono hModulus
        intro step
        exact Finset.prod_le_one₀
          (fun index _ => hFunctionsNonnegative index _)
          (fun index _ => hFunctionsBounded index _)
      _ = 1 := zmodAverage_const hModulus 1

theorem cappedDual_update_isMaskedFamily
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hLengthModulus : rank + 2 < modulus)
    {error capTolerance pairTolerance countTolerance : ℝ}
    {active : Finset (Fin (rank + 2))} {majorant : ZMod modulus → ℝ}
    {sparse model : Fin (rank + 2) → ZMod modulus → ℝ}
    (hError : error ≤ 1) (hPairTolerance : 0 ≤ pairTolerance)
    (hCapTolerance : 0 ≤ capTolerance)
    (hErrorTolerance : 21 * error ≤ capTolerance ^ 2)
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (hFamily : IsMaskedFamily (Fact.out : modulus.Prime).pos
      active majorant sparse model pairTolerance)
    (coordinate : Fin (rank + 2))
    (hSmaller : MaskedCountingBound (Fact.out : modulus.Prime).pos
      (active.erase coordinate) majorant pairTolerance countTolerance) :
    IsMaskedFamily (Fact.out : modulus.Prime).pos (active.erase coordinate) majorant
      (Function.update sparse coordinate
        (cappedAtOne (dualAP (Fact.out : modulus.Prime).pos coordinate sparse)))
      (Function.update model coordinate
        (dualAP (Fact.out : modulus.Prime).pos coordinate model))
      (max pairTolerance (capTolerance + countTolerance)) := by
  classical
  let hModulus := (Fact.out : modulus.Prime).pos
  let sparseDual := dualAP hModulus coordinate sparse
  let cappedDual := cappedAtOne sparseDual
  let modelDual := dualAP hModulus coordinate model
  have hModelDualBounds := dualAP_nonnegative_le_one hModulus coordinate model
    hFamily.model_nonnegative hFamily.model_bounded
  have hSparseDualNonnegative : ∀ value, 0 ≤ sparseDual value := by
    exact Submission.APDensificationCap.dualAP_nonnegative hModulus coordinate sparse
      hFamily.sparse_nonnegative
  have hDualComparison := dualAP_discrepancy_of_smallerMask hPairTolerance hFamily
    coordinate hSmaller
  have hCappedDiscrepancy := cappedMaskedFamilyDual_discrepancy hLengthModulus
    hError hCapTolerance hErrorTolerance hMajorantNonnegative hLinearForms coordinate
    active sparse hFamily.sparse_nonnegative hFamily.sparse_majorized hDualComparison
  have hOldTolerance : pairTolerance ≤
      max pairTolerance (capTolerance + countTolerance) := le_max_left _ _
  have hNewTolerance : capTolerance + countTolerance ≤
      max pairTolerance (capTolerance + countTolerance) := le_max_right _ _
  refine {
    sparse_nonnegative := ?_
    sparse_majorized := ?_
    model_nonnegative := ?_
    model_bounded := ?_
    discrepancy := ?_ }
  · intro index value
    by_cases hIndex : index = coordinate
    · subst index
      simpa [Function.update] using cappedAtOne_nonnegative hSparseDualNonnegative value
    · simpa [Function.update, hIndex] using hFamily.sparse_nonnegative index value
  · intro index value
    by_cases hIndex : index = coordinate
    · subst index
      simp [Function.update, maskedMajorant, cappedAtOne_le_one]
    · simpa [Function.update, maskedMajorant, hIndex] using
        hFamily.sparse_majorized index value
  · intro index value
    by_cases hIndex : index = coordinate
    · subst index
      simpa [Function.update] using (hModelDualBounds value).1
    · simpa [Function.update, hIndex] using hFamily.model_nonnegative index value
  · intro index value
    by_cases hIndex : index = coordinate
    · subst index
      simpa [Function.update] using (hModelDualBounds value).2
    · simpa [Function.update, hIndex] using hFamily.model_bounded index value
  · intro index
    by_cases hIndex : index = coordinate
    · subst index
      intro test hTest
      have hCentral := (hCappedDiscrepancy test hTest).trans hNewTolerance
      simpa [Function.update, sparseDual, cappedDual, modelDual, hModulus] using hCentral
    · have hOld := hFamily.discrepancy index
      have hOld' : TestDiscrepancy hModulus (cutTestSet rank modulus hModulus)
          (Function.update sparse coordinate cappedDual index)
          (Function.update model coordinate modelDual index) pairTolerance := by
        simpa [Function.update, hIndex] using hOld
      exact fun test hTest => (hOld' test hTest).trans hOldTolerance

end Submission.APFamilyDensification
