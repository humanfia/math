import Submission.APHybridStep
import Submission.CutConvolutionClosure
import Submission.ClosedTestDenseModel

namespace Submission.APHybridDiscrepancy

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.APLinearFormsBudget
open Submission.APDensificationCap
open Submission.GeneralizedVonNeumann
open Submission.APHybridCap
open Submission.CutConvolutionClosure
open Submission.ClosedTestDenseModel

theorem cappedHybridDual_discrepancy
    {rank modulus cut : ℕ} [Fact modulus.Prime]
    (hRank : 0 < rank) (hLengthModulus : rank + 2 < modulus)
    {error capTolerance inductionTolerance : ℝ}
    {majorant sparse model : ZMod modulus → ℝ}
    (hError : error ≤ 1) (hCapTolerance : 0 ≤ capTolerance)
    (hErrorTolerance : 21 * error ≤ capTolerance ^ 2)
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hModelNonnegative : ∀ value, 0 ≤ model value)
    (hModelBounded : ∀ value, model value ≤ 1)
    (coordinate : Fin (rank + 2))
    (hComparison : TestDiscrepancy (Fact.out : modulus.Prime).pos
      (cutTestSet rank modulus (Fact.out : modulus.Prime).pos)
      (dualAP (Fact.out : modulus.Prime).pos coordinate
        (hybridDualFunctions cut sparse model))
      (dualAP (Fact.out : modulus.Prime).pos coordinate (fun _ => model))
      inductionTolerance) :
    TestDiscrepancy (Fact.out : modulus.Prime).pos
      (cutTestSet rank modulus (Fact.out : modulus.Prime).pos)
      (cappedAtOne (dualAP (Fact.out : modulus.Prime).pos coordinate
        (hybridDualFunctions cut sparse model)))
      (dualAP (Fact.out : modulus.Prime).pos coordinate (fun _ => model))
      (capTolerance + inductionTolerance) := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let codegree := dualAP hModulus coordinate (hybridDualFunctions cut sparse model)
  let capped := cappedAtOne codegree
  let loss : ZMod modulus → ℝ := fun value => codegree value - capped value
  have hLossNonnegative : ∀ value, 0 ≤ loss value := by
    intro value
    exact sub_cappedAtOne_nonnegative codegree value
  have hEnvelope := hybridDual_cappedAtOne_envelopeMeanLoss_sq_le
    (show 2 ≤ rank + 2 by omega) hLengthModulus hError hMajorantNonnegative
    hLinearForms hSparseNonnegative hSparseMajorized hModelNonnegative hModelBounded
    coordinate (cut := cut)
  have hLossAverageNonnegative : 0 ≤ zmodAverage hModulus loss :=
    zmodAverage_nonneg hModulus hLossNonnegative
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
          ring, abs_mul, abs_neg,
          abs_of_nonneg (hLossNonnegative value)]
        exact mul_le_of_le_one_right (hLossNonnegative value) (hTestBounded value)
      _ ≤ capTolerance := hLossAverage
  have hInduction := hComparison test hTest
  rw [show (fun value => (capped value -
      dualAP hModulus coordinate (fun _ => model) value) * test value) =
      (fun value => (capped value - codegree value) * test value +
        (codegree value - dualAP hModulus coordinate (fun _ => model) value) *
          test value) by
    funext value
    ring]
  rw [zmodAverage_add]
  exact (abs_add_le _ _).trans (add_le_add hCapError hInduction)

end Submission.APHybridDiscrepancy
