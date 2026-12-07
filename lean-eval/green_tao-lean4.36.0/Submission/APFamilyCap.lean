import Submission.APFamilyCount

namespace Submission.APFamilyCap

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.APLinearFormsBudget
open Submission.APDensificationCap
open Submission.APMaskedDualMoment
open Submission.CutConvolutionClosure
open Submission.ClosedTestDenseModel

theorem maskedFamilyDual_capLoss_pairing_le
    {length modulus : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error capTolerance : ℝ} {majorant outer : ZMod modulus → ℝ}
    (hError : error ≤ 1) (hCapTolerance : 0 ≤ capTolerance)
    (hErrorTolerance : 21 * error ≤ capTolerance ^ 2)
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin length) (active : Finset (Fin length))
    (functions : Fin length → ZMod modulus → ℝ)
    (hFunctionsNonnegative : ∀ index value, 0 ≤ functions index value)
    (hFunctionsMajorized : ∀ index value,
      functions index value ≤ maskedMajorant active majorant index value)
    (hOuter : ∀ value, |outer value| ≤ majorant value + 1) :
    |zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      outer value *
        (dualAP (Fact.out : modulus.Prime).pos coordinate functions value -
          cappedAtOne (dualAP (Fact.out : modulus.Prime).pos coordinate functions) value))| ≤
      capTolerance := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let codegree := dualAP hModulus coordinate functions
  let loss : ZMod modulus → ℝ := fun value =>
    codegree value - cappedAtOne codegree value
  have hLossNonnegative : ∀ value, 0 ≤ loss value := by
    intro value
    exact sub_cappedAtOne_nonnegative codegree value
  have hPointwise : ∀ value,
      |outer value * loss value| ≤ (majorant value + 1) * loss value := by
    intro value
    rw [abs_mul, abs_of_nonneg (hLossNonnegative value)]
    exact mul_le_mul_of_nonneg_right (hOuter value) (hLossNonnegative value)
  have hWeightedNonnegative : 0 ≤ zmodAverage hModulus (fun value =>
      (majorant value + 1) * loss value) := by
    apply zmodAverage_nonneg hModulus
    intro value
    exact mul_nonneg (by linarith [hMajorantNonnegative value]) (hLossNonnegative value)
  have hAbsolute : |zmodAverage hModulus (fun value => outer value * loss value)| ≤
      zmodAverage hModulus (fun value => (majorant value + 1) * loss value) := by
    exact (abs_zmodAverage_le_average_abs hModulus _).trans
      (zmodAverage_mono hModulus hPointwise)
  have hSquare : |zmodAverage hModulus (fun value => outer value * loss value)| ^ 2 ≤
      zmodAverage hModulus (fun value => (majorant value + 1) * loss value) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) hWeightedNonnegative).2 hAbsolute
  have hEnvelope := maskedDualAP_cappedAtOne_envelopeMeanLoss_sq_le hLength
    hLengthModulus hError hMajorantNonnegative hLinearForms coordinate active functions
    hFunctionsNonnegative hFunctionsMajorized
  apply (sq_le_sq₀ (abs_nonneg _) hCapTolerance).mp
  exact hSquare.trans (hEnvelope.trans hErrorTolerance)

theorem cappedMaskedFamilyDual_discrepancy
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hLengthModulus : rank + 2 < modulus)
    {error capTolerance inductionTolerance : ℝ}
    {majorant reference : ZMod modulus → ℝ}
    (hError : error ≤ 1) (hCapTolerance : 0 ≤ capTolerance)
    (hErrorTolerance : 21 * error ≤ capTolerance ^ 2)
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (coordinate : Fin (rank + 2)) (active : Finset (Fin (rank + 2)))
    (functions : Fin (rank + 2) → ZMod modulus → ℝ)
    (hFunctionsNonnegative : ∀ index value, 0 ≤ functions index value)
    (hFunctionsMajorized : ∀ index value,
      functions index value ≤ maskedMajorant active majorant index value)
    (hComparison : TestDiscrepancy (Fact.out : modulus.Prime).pos
      (cutTestSet rank modulus (Fact.out : modulus.Prime).pos)
      (dualAP (Fact.out : modulus.Prime).pos coordinate functions)
      reference inductionTolerance) :
    TestDiscrepancy (Fact.out : modulus.Prime).pos
      (cutTestSet rank modulus (Fact.out : modulus.Prime).pos)
      (cappedAtOne (dualAP (Fact.out : modulus.Prime).pos coordinate functions))
      reference (capTolerance + inductionTolerance) := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let codegree := dualAP hModulus coordinate functions
  let capped := cappedAtOne codegree
  let loss : ZMod modulus → ℝ := fun value => codegree value - capped value
  have hLossNonnegative : ∀ value, 0 ≤ loss value := by
    intro value
    exact sub_cappedAtOne_nonnegative codegree value
  have hEnvelope := maskedDualAP_cappedAtOne_envelopeMeanLoss_sq_le
    (show 2 ≤ rank + 2 by omega) hLengthModulus hError hMajorantNonnegative
    hLinearForms coordinate active functions hFunctionsNonnegative hFunctionsMajorized
  have hWeightedNonnegative : 0 ≤ zmodAverage hModulus (fun value =>
      (majorant value + 1) * loss value) := by
    apply zmodAverage_nonneg hModulus
    intro value
    exact mul_nonneg (by linarith [hMajorantNonnegative value]) (hLossNonnegative value)
  have hWeighted : zmodAverage hModulus (fun value =>
      (majorant value + 1) * loss value) ≤ capTolerance := by
    apply (sq_le_sq₀ hWeightedNonnegative hCapTolerance).mp
    simpa only [loss, capped, codegree, hModulus] using hEnvelope.trans hErrorTolerance
  have hLossAverage : zmodAverage hModulus loss ≤ capTolerance := by
    apply le_trans _ hWeighted
    apply zmodAverage_mono hModulus
    intro value
    have hOne : 1 ≤ majorant value + 1 := by linarith [hMajorantNonnegative value]
    nlinarith [hLossNonnegative value]
  intro test hTest
  have hTestBounded : ∀ value, |test value| ≤ 1 :=
    cutTestSet_bounded hModulus hTest
  have hCapError : |zmodAverage hModulus (fun value =>
      (capped value - codegree value) * test value)| ≤ capTolerance := by
    calc
      |zmodAverage hModulus (fun value =>
          (capped value - codegree value) * test value)| ≤
          zmodAverage hModulus loss := by
        apply (abs_zmodAverage_le_average_abs hModulus _).trans
        apply zmodAverage_mono hModulus
        intro value
        rw [show capped value - codegree value = -loss value by
          dsimp only [loss]
          ring, abs_mul, abs_neg, abs_of_nonneg (hLossNonnegative value)]
        exact mul_le_of_le_one_right (hLossNonnegative value) (hTestBounded value)
      _ ≤ capTolerance := hLossAverage
  have hInduction := hComparison test hTest
  rw [show (fun value => (capped value - reference value) * test value) =
      (fun value => (capped value - codegree value) * test value +
        (codegree value - reference value) * test value) by
    funext value
    ring]
  rw [zmodAverage_add]
  exact (abs_add_le _ _).trans (add_le_add hCapError hInduction)

end Submission.APFamilyCap
