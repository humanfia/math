import Submission.APFamilyDensification

namespace Submission.APFamilyDualSquare

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.APLinearFormsBudget
open Submission.APDensificationCap
open Submission.APMaskedDualMoment
open Submission.APFamilyCount
open Submission.APFamilyCap
open Submission.APFamilyDualComparison
open Submission.APMaskedFamily
open Submission.APFamilyDensification
open Submission.CutConvolutionClosure
open Submission.APBoundedCut

theorem dualDifference_capLoss_cross_le
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error : ℝ} (hErrorNonnegative : 0 ≤ error)
    {majorant : ZMod modulus → ℝ}
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin length) (active : Finset (Fin length))
    (sparse model : Fin length → ZMod modulus → ℝ)
    (hSparseNonnegative : ∀ index value, 0 ≤ sparse index value)
    (hSparseMajorized : ∀ index value,
      sparse index value ≤ maskedMajorant active majorant index value)
    (hModelNonnegative : ∀ index value, 0 ≤ model index value)
    (hModelBounded : ∀ index value, model index value ≤ 1) :
    |zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      (dualAP (Fact.out : modulus.Prime).pos coordinate sparse value -
        dualAP (Fact.out : modulus.Prime).pos coordinate model value) *
      (dualAP (Fact.out : modulus.Prime).pos coordinate sparse value -
        cappedAtOne (dualAP (Fact.out : modulus.Prime).pos coordinate sparse) value))| ≤
      3 * error + 2 * Real.sqrt (3 * error) := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let sparseDual := dualAP hModulus coordinate sparse
  let modelDual := dualAP hModulus coordinate model
  let dualMajorant := dualAP hModulus coordinate (maskedMajorant active majorant)
  let loss : ZMod modulus → ℝ := fun value =>
    sparseDual value - cappedAtOne sparseDual value
  have hMaskedNonnegative : ∀ index value,
      0 ≤ maskedMajorant active majorant index value := by
    intro index value
    by_cases hActive : index ∈ active
    · simp [maskedMajorant, hActive, hMajorantNonnegative value]
    · simp [maskedMajorant, hActive]
  have hSparseDualMajorized : ∀ value, sparseDual value ≤ dualMajorant value := by
    intro value
    exact dualAP_mono hModulus coordinate hSparseNonnegative hSparseMajorized value
  have hModelDualBounds := dualAP_nonnegative_le_one hModulus coordinate model
    hModelNonnegative hModelBounded
  have hLossNonnegative : ∀ value, 0 ≤ loss value := by
    intro value
    exact sub_cappedAtOne_nonnegative sparseDual value
  have hLossUpper : ∀ value, loss value ≤ |dualMajorant value - 1| := by
    intro value
    exact sub_cappedAtOne_le_abs_majorant_sub_one hSparseDualMajorized value
  have hDifferenceUpper : ∀ value,
      |sparseDual value - modelDual value| ≤ dualMajorant value + 1 := by
    intro value
    calc
      |sparseDual value - modelDual value| ≤
          |sparseDual value| + |modelDual value| := abs_sub _ _
      _ = sparseDual value + modelDual value := by
        rw [abs_of_nonneg (Submission.APDensificationCap.dualAP_nonnegative hModulus
          coordinate sparse hSparseNonnegative value),
          abs_of_nonneg (hModelDualBounds value).1]
      _ ≤ dualMajorant value + 1 :=
        add_le_add (hSparseDualMajorized value) (hModelDualBounds value).2
  have hPointwise : ∀ value,
      |(sparseDual value - modelDual value) * loss value| ≤
        (dualMajorant value - 1) ^ 2 + 2 * |dualMajorant value - 1| := by
    intro value
    rw [abs_mul, abs_of_nonneg (hLossNonnegative value)]
    have hFirst : |sparseDual value - modelDual value| * loss value ≤
        (dualMajorant value + 1) * |dualMajorant value - 1| :=
      mul_le_mul (hDifferenceUpper value) (hLossUpper value)
        (hLossNonnegative value) (by
          exact add_nonneg
            (Submission.APDensificationCap.dualAP_nonnegative hModulus coordinate
              (maskedMajorant active majorant) hMaskedNonnegative value) zero_le_one)
    have hAbsMul : (dualMajorant value - 1) * |dualMajorant value - 1| ≤
        (dualMajorant value - 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_right
        (le_abs_self (dualMajorant value - 1)) (abs_nonneg (dualMajorant value - 1))
      calc
        (dualMajorant value - 1) * |dualMajorant value - 1| ≤
            |dualMajorant value - 1| * |dualMajorant value - 1| := this
        _ = (dualMajorant value - 1) ^ 2 := by
          rw [← sq_abs]
          ring
    calc
      |sparseDual value - modelDual value| * loss value ≤
          (dualMajorant value + 1) * |dualMajorant value - 1| := hFirst
      _ = (dualMajorant value - 1) * |dualMajorant value - 1| +
          2 * |dualMajorant value - 1| := by ring
      _ ≤ (dualMajorant value - 1) ^ 2 +
          2 * |dualMajorant value - 1| := add_le_add hAbsMul le_rfl
  have hMeanSquare := maskedDualAP_meanSquare_sub_one_le hLength hLengthModulus
    hLinearForms coordinate active
  let absoluteDifference : ZMod modulus → ℝ := fun value =>
    |dualMajorant value - 1|
  have hAbsoluteMeanNonnegative : 0 ≤ zmodAverage hModulus absoluteDifference :=
    zmodAverage_nonneg hModulus fun value => abs_nonneg _
  have hAbsoluteMeanSquare : zmodAverage hModulus absoluteDifference ^ 2 ≤
      3 * error := by
    letI : NeZero modulus := ⟨hModulus.ne'⟩
    have hCauchy := typeAverage_mul_sq_le Fintype.card_pos absoluteDifference (fun _ => 1)
    have hCauchy' : zmodAverage hModulus absoluteDifference ^ 2 ≤
        zmodAverage hModulus (fun value => absoluteDifference value ^ 2) := by
      simpa only [zmodAverage, mul_one, one_pow, typeAverage_const, mul_one] using hCauchy
    apply hCauchy'.trans
    simpa only [absoluteDifference, sq_abs] using hMeanSquare
  have hAbsoluteMean : zmodAverage hModulus absoluteDifference ≤
      Real.sqrt (3 * error) := by
    have hBoundNonnegative : 0 ≤ 3 * error := by positivity
    have hSqrtNonnegative := Real.sqrt_nonneg (3 * error)
    have hSqrtSquare := Real.sq_sqrt hBoundNonnegative
    nlinarith
  calc
    |zmodAverage hModulus (fun value =>
        (sparseDual value - modelDual value) * loss value)| ≤
        zmodAverage hModulus (fun value =>
          |(sparseDual value - modelDual value) * loss value|) :=
      abs_zmodAverage_le_average_abs hModulus _
    _ ≤ zmodAverage hModulus (fun value =>
        (dualMajorant value - 1) ^ 2 + 2 * |dualMajorant value - 1|) :=
      zmodAverage_mono hModulus hPointwise
    _ = zmodAverage hModulus (fun value => (dualMajorant value - 1) ^ 2) +
        2 * zmodAverage hModulus absoluteDifference := by
      rw [zmodAverage_add, zmodAverage_smul]
    _ ≤ 3 * error + 2 * Real.sqrt (3 * error) :=
      add_le_add hMeanSquare (mul_le_mul_of_nonneg_left hAbsoluteMean (by norm_num))

theorem dualDifference_meanSquare_le
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hRank : 0 < rank) (hLengthModulus : rank + 2 < modulus)
    {error capTolerance pairTolerance nextTolerance countTolerance : ℝ}
    (hErrorNonnegative : 0 ≤ error) (hError : error ≤ 1)
    (hCapTolerance : 0 ≤ capTolerance)
    (hErrorTolerance : 21 * error ≤ capTolerance ^ 2)
    (hNextTolerance : 0 ≤ nextTolerance)
    (hCountTolerance : 0 ≤ countTolerance)
    (hPairNext : pairTolerance ≤ nextTolerance)
    (hCapCountNext : capTolerance + countTolerance ≤ nextTolerance)
    {active : Finset (Fin (rank + 2))} {majorant : ZMod modulus → ℝ}
    {sparse model : Fin (rank + 2) → ZMod modulus → ℝ}
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (hFamily : IsMaskedFamily (Fact.out : modulus.Prime).pos
      active majorant sparse model pairTolerance)
    (coordinate : Fin (rank + 2))
    (hSmaller : MaskedCountingBound (Fact.out : modulus.Prime).pos
      (active.erase coordinate) majorant nextTolerance countTolerance) :
    zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      (dualAP (Fact.out : modulus.Prime).pos coordinate sparse value -
        dualAP (Fact.out : modulus.Prime).pos coordinate model value) ^ 2) ≤
      (3 * error + 2 * Real.sqrt (3 * error)) +
        2 * countTolerance + nextTolerance := by
  classical
  let hModulus := (Fact.out : modulus.Prime).pos
  let sparseDual := dualAP hModulus coordinate sparse
  let cappedDual := cappedAtOne sparseDual
  let modelDual := dualAP hModulus coordinate model
  let loss : ZMod modulus → ℝ := fun value => sparseDual value - cappedDual value
  let remainder : ZMod modulus → ℝ := fun value => cappedDual value - modelDual value
  have hFamilyNext :=
    Submission.APFamilyDensification.IsMaskedFamily.monoTolerance hPairNext hFamily
  have hDualComparison := dualAP_discrepancy_of_smallerMask hNextTolerance hFamilyNext
    coordinate hSmaller
  have hCappedDiscrepancy := cappedMaskedFamilyDual_discrepancy hLengthModulus
    hError hCapTolerance hErrorTolerance hMajorantNonnegative hLinearForms coordinate
    active sparse hFamily.sparse_nonnegative hFamily.sparse_majorized hDualComparison
  have hCappedFamilyRaw := cappedDual_update_isMaskedFamily hLengthModulus hError
    hNextTolerance hCapTolerance hErrorTolerance hMajorantNonnegative hLinearForms
    hFamilyNext coordinate hSmaller
  have hCappedFamily : IsMaskedFamily hModulus (active.erase coordinate) majorant
      (Function.update sparse coordinate cappedDual)
      (Function.update model coordinate modelDual) nextTolerance := by
    simpa [max_eq_left hCapCountNext, cappedDual, sparseDual, modelDual, hModulus] using
      hCappedFamilyRaw
  have hModelDualBounds := dualAP_nonnegative_le_one hModulus coordinate model
    hFamily.model_nonnegative hFamily.model_bounded
  have hCommonFamily := update_common_isMaskedFamily hNextTolerance hFamilyNext coordinate
    (fun value => (hModelDualBounds value).1) (fun value => (hModelDualBounds value).2)
  have hCappedCount := hSmaller _ _ hCappedFamily
  have hCommonCount := hSmaller _ _ hCommonFamily
  rw [familyAPCount_update_as_dual, familyAPCount_update_as_dual] at hCappedCount
  rw [familyAPCount_update_as_dual, familyAPCount_update_as_dual] at hCommonCount
  have hModelTest : modelDual ∈ cutTestSet rank modulus hModulus := by
    dsimp only [modelDual, hModulus]
    rw [← apDual_eq_dualAP]
    exact apDual_mem_cutTestSet hRank hLengthModulus coordinate model
      (fun index value => ⟨hFamily.model_nonnegative index value,
        hFamily.model_bounded index value⟩)
  have hCentral := (hCappedDiscrepancy modelDual hModelTest).trans hCapCountNext
  let firstTerm := zmodAverage hModulus (fun value =>
    cappedDual value * sparseDual value)
  let secondTerm := zmodAverage hModulus (fun value =>
    modelDual value * sparseDual value)
  let thirdTerm := zmodAverage hModulus (fun value =>
    cappedDual value * modelDual value)
  let fourthTerm := zmodAverage hModulus (fun value =>
    modelDual value * modelDual value)
  have hFirst : |firstTerm - fourthTerm| ≤ countTolerance := by
    simpa [firstTerm, fourthTerm, sparseDual, cappedDual, modelDual, hModulus,
      Function.update] using hCappedCount
  have hSecond : |secondTerm - fourthTerm| ≤ countTolerance := by
    simpa [secondTerm, fourthTerm, sparseDual, modelDual, hModulus,
      Function.update] using hCommonCount
  have hThird : |thirdTerm - fourthTerm| ≤ nextTolerance := by
    change |zmodAverage hModulus (fun value =>
      (cappedDual value - modelDual value) * modelDual value)| ≤ nextTolerance at hCentral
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
      2 * countTolerance + nextTolerance := by
    rw [hRemainderIdentity]
    have hTriangle : |(firstTerm - fourthTerm) - (secondTerm - fourthTerm) -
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
    exact hTriangle.trans (by linarith)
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
        (2 * countTolerance + nextTolerance) := add_le_add hCapCross hRemainderBound
    _ = (3 * error + 2 * Real.sqrt (3 * error)) +
        2 * countTolerance + nextTolerance := by ring

end Submission.APFamilyDualSquare
