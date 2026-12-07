import Submission.APHybridCap

namespace Submission.APHybridStep

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.APLinearFormsBudget
open Submission.APDensificationCap
open Submission.GeneralizedVonNeumann
open Submission.APHybridCap

theorem hybridDual_capLoss_pairing_le
    {length modulus cut : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hLengthModulus : length < modulus)
    {error capTolerance : ℝ} {majorant sparse model : ZMod modulus → ℝ}
    (hError : error ≤ 1) (hCapTolerance : 0 ≤ capTolerance)
    (hErrorTolerance : 21 * error ≤ capTolerance ^ 2)
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hModelNonnegative : ∀ value, 0 ≤ model value)
    (hModelBounded : ∀ value, model value ≤ 1)
    (coordinate : Fin length) :
    |zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      (sparse value - model value) *
        (dualAP (Fact.out : modulus.Prime).pos coordinate
            (hybridDualFunctions cut sparse model) value -
          cappedAtOne (dualAP (Fact.out : modulus.Prime).pos coordinate
            (hybridDualFunctions cut sparse model)) value))| ≤ capTolerance := by
  have hSquare := hybridDual_capLoss_pairing_sq_le hLength hLengthModulus hError
    hMajorantNonnegative hLinearForms hSparseNonnegative hSparseMajorized
    hModelNonnegative hModelBounded coordinate (cut := cut)
  exact (sq_le_sq₀ (abs_nonneg _) hCapTolerance).mp (hSquare.trans hErrorTolerance)

theorem hybridAPDifference_le_cappedPairing_add
    {length modulus cut : ℕ} [Fact modulus.Prime]
    (hLength : 2 ≤ length) (hCut : cut < length)
    (hLengthModulus : length < modulus)
    {error cappedTolerance capTolerance : ℝ}
    {majorant sparse model : ZMod modulus → ℝ}
    (hError : error ≤ 1) (hCapTolerance : 0 ≤ capTolerance)
    (hErrorTolerance : 21 * error ≤ capTolerance ^ 2)
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget length)
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (hSparseNonnegative : ∀ value, 0 ≤ sparse value)
    (hSparseMajorized : ∀ value, sparse value ≤ majorant value)
    (hModelNonnegative : ∀ value, 0 ≤ model value)
    (hModelBounded : ∀ value, model value ≤ 1)
    (hCappedPairing :
      |zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
        (sparse value - model value) *
          cappedAtOne (dualAP (Fact.out : modulus.Prime).pos
            (⟨cut, hCut⟩ : Fin length) (hybridDualFunctions cut sparse model)) value)| ≤
        cappedTolerance) :
    |hybridAPCount (length := length) (Fact.out : modulus.Prime).pos cut sparse model -
        hybridAPCount (length := length) (Fact.out : modulus.Prime).pos
          (cut + 1) sparse model| ≤ cappedTolerance + capTolerance := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let coordinate : Fin length := ⟨cut, hCut⟩
  let codegree := dualAP hModulus coordinate (hybridDualFunctions cut sparse model)
  let capped := cappedAtOne codegree
  have hLoss := hybridDual_capLoss_pairing_le hLength hLengthModulus hError
    hCapTolerance hErrorTolerance hMajorantNonnegative hLinearForms
    hSparseNonnegative hSparseMajorized hModelNonnegative hModelBounded coordinate
    (cut := cut)
  rw [hybridAPDifference_as_dual hModulus hCut]
  rw [show (fun value => (sparse value - model value) * codegree value) =
      (fun value => (sparse value - model value) * capped value +
        (sparse value - model value) * (codegree value - capped value)) by
    funext value
    ring]
  rw [zmodAverage_add]
  calc
    |zmodAverage hModulus (fun value => (sparse value - model value) * capped value) +
        zmodAverage hModulus (fun value =>
          (sparse value - model value) * (codegree value - capped value))| ≤
        |zmodAverage hModulus (fun value =>
          (sparse value - model value) * capped value)| +
        |zmodAverage hModulus (fun value =>
          (sparse value - model value) * (codegree value - capped value))| :=
      abs_add_le _ _
    _ ≤ cappedTolerance + capTolerance := by
      apply add_le_add
      · simpa only [capped, codegree, coordinate, hModulus] using hCappedPairing
      · simpa only [capped, codegree, coordinate, hModulus] using hLoss

end Submission.APHybridStep
