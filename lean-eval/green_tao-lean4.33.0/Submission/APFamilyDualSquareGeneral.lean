import Submission.APFamilyDualSquare

namespace Submission.APFamilyDualSquareGeneral

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.APLinearFormsBudget
open Submission.APDensificationCap
open Submission.APFamilyCount
open Submission.APFamilyCap
open Submission.APFamilyDualComparison
open Submission.APMaskedFamily
open Submission.APFamilyDensification
open Submission.APFamilyDualSquare
open Submission.CutConvolutionClosure
open Submission.APBoundedCut

theorem dualDifference_meanSquare_le_general
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hRank : 0 < rank) (hLengthModulus : rank + 2 < modulus)
    {error capTolerance pairTolerance comparisonTolerance
      comparisonCountTolerance cappedCountTolerance : ℝ}
    (hErrorNonnegative : 0 ≤ error) (hError : error ≤ 1)
    (hCapTolerance : 0 ≤ capTolerance)
    (hErrorTolerance : 21 * error ≤ capTolerance ^ 2)
    (hComparisonTolerance : 0 ≤ comparisonTolerance)
    (hPairComparison : pairTolerance ≤ comparisonTolerance)
    {active : Finset (Fin (rank + 2))} {majorant : ZMod modulus → ℝ}
    {sparse model : Fin (rank + 2) → ZMod modulus → ℝ}
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (hFamily : IsMaskedFamily (Fact.out : modulus.Prime).pos
      active majorant sparse model pairTolerance)
    (coordinate : Fin (rank + 2))
    (hComparisonSmaller : MaskedCountingBound (Fact.out : modulus.Prime).pos
      (active.erase coordinate) majorant comparisonTolerance comparisonCountTolerance)
    (hCappedSmaller : MaskedCountingBound (Fact.out : modulus.Prime).pos
      (active.erase coordinate) majorant
        (max comparisonTolerance (capTolerance + comparisonCountTolerance))
        cappedCountTolerance) :
    zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      (dualAP (Fact.out : modulus.Prime).pos coordinate sparse value -
        dualAP (Fact.out : modulus.Prime).pos coordinate model value) ^ 2) ≤
      (3 * error + 2 * Real.sqrt (3 * error)) + cappedCountTolerance +
        2 * comparisonCountTolerance + capTolerance := by
  classical
  let hModulus := (Fact.out : modulus.Prime).pos
  let sparseDual := dualAP hModulus coordinate sparse
  let cappedDual := cappedAtOne sparseDual
  let modelDual := dualAP hModulus coordinate model
  let loss : ZMod modulus → ℝ := fun value => sparseDual value - cappedDual value
  let remainder : ZMod modulus → ℝ := fun value => cappedDual value - modelDual value
  have hFamilyComparison :=
    Submission.APFamilyDensification.IsMaskedFamily.monoTolerance
      hPairComparison hFamily
  have hDualComparison := dualAP_discrepancy_of_smallerMask hComparisonTolerance
    hFamilyComparison coordinate hComparisonSmaller
  have hCappedDiscrepancy := cappedMaskedFamilyDual_discrepancy hLengthModulus
    hError hCapTolerance hErrorTolerance hMajorantNonnegative hLinearForms coordinate
    active sparse hFamily.sparse_nonnegative hFamily.sparse_majorized hDualComparison
  have hCappedFamily := cappedDual_update_isMaskedFamily hLengthModulus hError
    hComparisonTolerance hCapTolerance hErrorTolerance hMajorantNonnegative hLinearForms
    hFamilyComparison coordinate hComparisonSmaller
  have hModelDualBounds := dualAP_nonnegative_le_one hModulus coordinate model
    hFamily.model_nonnegative hFamily.model_bounded
  have hCommonFamily := update_common_isMaskedFamily hComparisonTolerance
    hFamilyComparison coordinate (fun value => (hModelDualBounds value).1)
    (fun value => (hModelDualBounds value).2)
  have hCappedCount := hCappedSmaller _ _ hCappedFamily
  have hCommonCount := hComparisonSmaller _ _ hCommonFamily
  rw [familyAPCount_update_as_dual, familyAPCount_update_as_dual] at hCappedCount
  rw [familyAPCount_update_as_dual, familyAPCount_update_as_dual] at hCommonCount
  have hModelTest : modelDual ∈ cutTestSet rank modulus hModulus := by
    dsimp only [modelDual, hModulus]
    rw [← apDual_eq_dualAP]
    exact apDual_mem_cutTestSet hRank hLengthModulus coordinate model
      (fun index value => ⟨hFamily.model_nonnegative index value,
        hFamily.model_bounded index value⟩)
  have hCentral := hCappedDiscrepancy modelDual hModelTest
  let firstTerm := zmodAverage hModulus (fun value =>
    cappedDual value * sparseDual value)
  let secondTerm := zmodAverage hModulus (fun value =>
    modelDual value * sparseDual value)
  let thirdTerm := zmodAverage hModulus (fun value =>
    cappedDual value * modelDual value)
  let fourthTerm := zmodAverage hModulus (fun value =>
    modelDual value * modelDual value)
  have hFirst : |firstTerm - fourthTerm| ≤ cappedCountTolerance := by
    simpa [firstTerm, fourthTerm, sparseDual, cappedDual, modelDual, hModulus,
      Function.update] using hCappedCount
  have hSecond : |secondTerm - fourthTerm| ≤ comparisonCountTolerance := by
    simpa [secondTerm, fourthTerm, sparseDual, modelDual, hModulus,
      Function.update] using hCommonCount
  have hThird : |thirdTerm - fourthTerm| ≤
      capTolerance + comparisonCountTolerance := by
    change |zmodAverage hModulus (fun value =>
      (cappedDual value - modelDual value) * modelDual value)| ≤
        capTolerance + comparisonCountTolerance at hCentral
    rw [show (fun value => (cappedDual value - modelDual value) * modelDual value) =
        (fun value => cappedDual value * modelDual value -
          modelDual value * modelDual value) by
      funext value
      ring, zmodAverage_sub] at hCentral
    exact hCentral
  have hRemainderIdentity :
      zmodAverage hModulus (fun value =>
        (sparseDual value - modelDual value) * remainder value) =
      (firstTerm - fourthTerm) - (secondTerm - fourthTerm) -
        (thirdTerm - fourthTerm) := by
    dsimp only [firstTerm, secondTerm, thirdTerm, fourthTerm, remainder]
    rw [show (fun value => (sparseDual value - modelDual value) *
        (cappedDual value - modelDual value)) =
      (fun value => cappedDual value * sparseDual value -
        modelDual value * sparseDual value -
        cappedDual value * modelDual value +
        modelDual value * modelDual value) by
      funext value
      ring]
    rw [zmodAverage_add, zmodAverage_sub, zmodAverage_sub]
    ring
  have hRemainderBound : |zmodAverage hModulus (fun value =>
      (sparseDual value - modelDual value) * remainder value)| ≤
      cappedCountTolerance + comparisonCountTolerance +
        (capTolerance + comparisonCountTolerance) := by
    rw [hRemainderIdentity]
    calc
      |(firstTerm - fourthTerm) - (secondTerm - fourthTerm) -
          (thirdTerm - fourthTerm)| ≤
          |firstTerm - fourthTerm| + |secondTerm - fourthTerm| +
            |thirdTerm - fourthTerm| := by
        calc
          |(firstTerm - fourthTerm) - (secondTerm - fourthTerm) -
              (thirdTerm - fourthTerm)| ≤
              |(firstTerm - fourthTerm) - (secondTerm - fourthTerm)| +
                |thirdTerm - fourthTerm| := abs_sub _ _
          _ ≤ (|firstTerm - fourthTerm| + |secondTerm - fourthTerm|) +
                |thirdTerm - fourthTerm| :=
            add_le_add (abs_sub _ _) le_rfl
      _ ≤ cappedCountTolerance + comparisonCountTolerance +
          (capTolerance + comparisonCountTolerance) :=
        add_le_add (add_le_add hFirst hSecond) hThird
  have hCapCross := dualDifference_capLoss_cross_le
    (show 2 ≤ rank + 2 by omega) hLengthModulus hErrorNonnegative
    hMajorantNonnegative hLinearForms coordinate active sparse model
    hFamily.sparse_nonnegative hFamily.sparse_majorized
    hFamily.model_nonnegative hFamily.model_bounded
  have hSquareIdentity : zmodAverage hModulus (fun value =>
      (sparseDual value - modelDual value) ^ 2) =
      zmodAverage hModulus (fun value =>
        (sparseDual value - modelDual value) * loss value) +
      zmodAverage hModulus (fun value =>
        (sparseDual value - modelDual value) * remainder value) := by
    rw [← zmodAverage_add]
    apply congrArg (zmodAverage hModulus)
    funext value
    dsimp only [loss, remainder]
    ring
  rw [hSquareIdentity]
  calc
    zmodAverage hModulus (fun value =>
        (sparseDual value - modelDual value) * loss value) +
      zmodAverage hModulus (fun value =>
        (sparseDual value - modelDual value) * remainder value) ≤
      |zmodAverage hModulus (fun value =>
        (sparseDual value - modelDual value) * loss value)| +
      |zmodAverage hModulus (fun value =>
        (sparseDual value - modelDual value) * remainder value)| :=
      add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ (3 * error + 2 * Real.sqrt (3 * error)) +
        (cappedCountTolerance + comparisonCountTolerance +
          (capTolerance + comparisonCountTolerance)) :=
      add_le_add hCapCross hRemainderBound
    _ = (3 * error + 2 * Real.sqrt (3 * error)) + cappedCountTolerance +
        2 * comparisonCountTolerance + capTolerance := by ring

end Submission.APFamilyDualSquareGeneral
