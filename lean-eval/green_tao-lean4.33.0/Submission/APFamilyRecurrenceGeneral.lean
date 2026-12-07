import Submission.APFamilyDualSquareGeneral
import Submission.APStrongLinearFormsSquare

namespace Submission.APFamilyRecurrenceGeneral

noncomputable section

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.APLinearFormsBudget
open Submission.APLinearFormsCenteredBox
open Submission.APDensificationWeightedCap
open Submission.APMaskedDualMoment
open Submission.APFamilyCount
open Submission.APFamilyDualComparison
open Submission.APMaskedFamily
open Submission.APFamilyDualSquareGeneral
open Submission.APStrongLinearFormsSquare
open Submission.APBoundedCut
open Submission.CutConvolutionClosure

theorem weightedDualDifference_meanSquare_le_general
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hRank : 0 < rank) (hLengthModulus : rank + 2 < modulus)
    {error capTolerance pairTolerance comparisonTolerance
      comparisonCountTolerance cappedCountTolerance strongTolerance : ℝ}
    (hErrorNonnegative : 0 ≤ error) (hError : error ≤ 1)
    (hCapTolerance : 0 ≤ capTolerance)
    (hErrorTolerance : 21 * error ≤ capTolerance ^ 2)
    (hComparisonTolerance : 0 ≤ comparisonTolerance)
    (hPairComparison : pairTolerance ≤ comparisonTolerance)
    (hStrongTolerance : 0 ≤ strongTolerance)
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
        cappedCountTolerance)
    (hPowerTolerance :
      (2 : ℝ) ^
            (2 ^ ((Finset.univ : Finset (Fin (rank + 2))).erase coordinate).card - 1) *
          ((centeredBoxExpansionCount (rank + 2) : ℝ) * error) ≤
        strongTolerance ^
          (2 ^ ((Finset.univ : Finset (Fin (rank + 2))).erase coordinate).card)) :
    zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      majorant value *
        (dualAP (Fact.out : modulus.Prime).pos coordinate sparse value -
          dualAP (Fact.out : modulus.Prime).pos coordinate model value) ^ 2) ≤
      ((3 * error + 2 * Real.sqrt (3 * error)) + cappedCountTolerance +
        2 * comparisonCountTolerance + capTolerance) + 4 * strongTolerance := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let difference : ZMod modulus → ℝ := fun value =>
    dualAP hModulus coordinate sparse value - dualAP hModulus coordinate model value
  have hUnweighted := dualDifference_meanSquare_le_general hRank hLengthModulus
    hErrorNonnegative hError hCapTolerance hErrorTolerance hComparisonTolerance
    hPairComparison hMajorantNonnegative hLinearForms hFamily coordinate
    hComparisonSmaller hCappedSmaller
  have hCorrection := weightedDualDifference_square_abs_le hRank hLengthModulus
    hErrorNonnegative hError hStrongTolerance hMajorantNonnegative hLinearForms hFamily
    coordinate hPowerTolerance
  rw [show (fun value => majorant value * difference value ^ 2) =
      (fun value =>
        (majorant value - 1) * difference value ^ 2 + difference value ^ 2) by
    funext value
    ring, zmodAverage_add]
  calc
    zmodAverage hModulus (fun value =>
        (majorant value - 1) * difference value ^ 2) +
      zmodAverage hModulus (fun value => difference value ^ 2) ≤
        |zmodAverage hModulus (fun value =>
          (majorant value - 1) * difference value ^ 2)| +
          zmodAverage hModulus (fun value => difference value ^ 2) :=
      add_le_add (le_abs_self _) le_rfl
    _ ≤ ((3 * error + 2 * Real.sqrt (3 * error)) + cappedCountTolerance +
          2 * comparisonCountTolerance + capTolerance) + 4 * strongTolerance := by
      dsimp only [difference, hModulus] at hUnweighted hCorrection ⊢
      linarith

theorem maskedCountingBound_of_erase_general
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hRank : 0 < rank) (hLengthModulus : rank + 2 < modulus)
    {error capTolerance pairTolerance comparisonTolerance
      comparisonCountTolerance cappedCountTolerance strongTolerance : ℝ}
    (hErrorNonnegative : 0 ≤ error) (hError : error ≤ 1)
    (hCapTolerance : 0 ≤ capTolerance)
    (hErrorTolerance : 21 * error ≤ capTolerance ^ 2)
    (hComparisonTolerance : 0 ≤ comparisonTolerance)
    (hPairComparison : pairTolerance ≤ comparisonTolerance)
    (hStrongTolerance : 0 ≤ strongTolerance)
    {active : Finset (Fin (rank + 2))} {majorant : ZMod modulus → ℝ}
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin (rank + 2)) (hCoordinate : coordinate ∈ active)
    (hComparisonSmaller : MaskedCountingBound (Fact.out : modulus.Prime).pos
      (active.erase coordinate) majorant comparisonTolerance comparisonCountTolerance)
    (hCappedSmaller : MaskedCountingBound (Fact.out : modulus.Prime).pos
      (active.erase coordinate) majorant
        (max comparisonTolerance (capTolerance + comparisonCountTolerance))
        cappedCountTolerance)
    (hPowerTolerance :
      (2 : ℝ) ^
            (2 ^ ((Finset.univ : Finset (Fin (rank + 2))).erase coordinate).card - 1) *
          ((centeredBoxExpansionCount (rank + 2) : ℝ) * error) ≤
        strongTolerance ^
          (2 ^ ((Finset.univ : Finset (Fin (rank + 2))).erase coordinate).card)) :
    MaskedCountingBound (Fact.out : modulus.Prime).pos active majorant pairTolerance
      (pairTolerance + Real.sqrt (2 *
        (((3 * error + 2 * Real.sqrt (3 * error)) + cappedCountTolerance +
          2 * comparisonCountTolerance + capTolerance) + 4 * strongTolerance))) := by
  intro sparse model hFamily
  let hModulus := (Fact.out : modulus.Prime).pos
  let sparseDual := dualAP hModulus coordinate sparse
  let modelDual := dualAP hModulus coordinate model
  let difference : ZMod modulus → ℝ := fun value =>
    sparseDual value - modelDual value
  let combinedError := ((3 * error + 2 * Real.sqrt (3 * error)) +
    cappedCountTolerance + 2 * comparisonCountTolerance + capTolerance) +
      4 * strongTolerance
  have hWeightedSquare : zmodAverage hModulus (fun value =>
      majorant value * difference value ^ 2) ≤ combinedError := by
    dsimp only [combinedError, difference, sparseDual, modelDual, hModulus]
    exact weightedDualDifference_meanSquare_le_general hRank hLengthModulus
      hErrorNonnegative hError hCapTolerance hErrorTolerance hComparisonTolerance
      hPairComparison hStrongTolerance hMajorantNonnegative hLinearForms hFamily
      coordinate hComparisonSmaller hCappedSmaller hPowerTolerance
  have hWeightedSquareNonnegative : 0 ≤ zmodAverage hModulus (fun value =>
      majorant value * difference value ^ 2) := by
    apply zmodAverage_nonneg hModulus
    intro value
    exact mul_nonneg (hMajorantNonnegative value) (sq_nonneg _)
  have hCombinedNonnegative : 0 ≤ combinedError :=
    hWeightedSquareNonnegative.trans hWeightedSquare
  have hMajorantMean : zmodAverage hModulus majorant ≤ 2 := by
    have hMoment := dualAP_majorant_weightedMoment_close
      (show 2 ≤ rank + 2 by omega) (show 0 ≤ 2 by omega) hLengthModulus
      hLinearForms coordinate
    have hUpper := (abs_le.mp hMoment).2
    simp only [pow_zero, mul_one] at hUpper
    linarith
  have hCauchy : zmodAverage hModulus (fun value =>
      sparse coordinate value * difference value) ^ 2 ≤
      zmodAverage hModulus majorant *
        zmodAverage hModulus (fun value =>
          majorant value * difference value ^ 2) := by
    letI : NeZero modulus := ⟨hModulus.ne'⟩
    exact typeAverage_weighted_mul_sq_le Fintype.card_pos majorant
      (sparse coordinate) difference hMajorantNonnegative (fun value => by
        rw [abs_of_nonneg (hFamily.sparse_nonnegative coordinate value)]
        simpa [maskedMajorant, hCoordinate] using
          hFamily.sparse_majorized coordinate value)
  have hEdgeSquare : zmodAverage hModulus (fun value =>
      sparse coordinate value * difference value) ^ 2 ≤ 2 * combinedError := by
    exact hCauchy.trans <| (mul_le_mul hMajorantMean hWeightedSquare
      hWeightedSquareNonnegative (by norm_num)).trans_eq (by ring)
  have hRootSquare : Real.sqrt (2 * combinedError) ^ 2 = 2 * combinedError :=
    Real.sq_sqrt (mul_nonneg (by norm_num) hCombinedNonnegative)
  have hEdgeBound : |zmodAverage hModulus (fun value =>
      sparse coordinate value * difference value)| ≤ Real.sqrt (2 * combinedError) := by
    have hAbsoluteSquare : |zmodAverage hModulus (fun value =>
        sparse coordinate value * difference value)| ^ 2 ≤ 2 * combinedError := by
      simpa only [sq_abs] using hEdgeSquare
    nlinarith [abs_nonneg (zmodAverage hModulus (fun value =>
      sparse coordinate value * difference value)), Real.sqrt_nonneg (2 * combinedError)]
  have hModelTest : modelDual ∈ cutTestSet rank modulus hModulus := by
    dsimp only [modelDual, hModulus]
    rw [← apDual_eq_dualAP]
    exact apDual_mem_cutTestSet hRank hLengthModulus coordinate model
      (fun index value => ⟨hFamily.model_nonnegative index value,
        hFamily.model_bounded index value⟩)
  have hPair := hFamily.discrepancy coordinate modelDual hModelTest
  have hCountIdentity :
      familyAPCount hModulus sparse - familyAPCount hModulus model =
        zmodAverage hModulus (fun value =>
          (sparse coordinate value - model coordinate value) * modelDual value) +
        zmodAverage hModulus (fun value =>
          sparse coordinate value * difference value) := by
    rw [familyAPCount_as_dual hModulus coordinate,
      familyAPCount_as_dual hModulus coordinate, ← zmodAverage_sub,
      ← zmodAverage_add]
    apply congrArg (zmodAverage hModulus)
    funext value
    dsimp only [difference, sparseDual, modelDual]
    ring
  rw [hCountIdentity]
  have hBound := (abs_add_le _ _).trans (add_le_add hPair hEdgeBound)
  simpa only [combinedError] using hBound

end

end Submission.APFamilyRecurrenceGeneral
