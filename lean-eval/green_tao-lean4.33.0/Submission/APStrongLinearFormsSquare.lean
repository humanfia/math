import Submission.APStrongLinearFormsMasked

namespace Submission.APStrongLinearFormsSquare

noncomputable section

open Submission.FiniteAverage
open Submission.Pseudorandom
open Submission.Transference
open Submission.APLinearFormsBudget
open Submission.APLinearFormsCenteredBox
open Submission.APMaskedFamily
open Submission.APStrongLinearFormsMasked

theorem weightedDualDifference_square_abs_le
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hRank : 0 < rank) (hLengthModulus : rank + 2 < modulus)
    {error tolerance pairTolerance : ℝ}
    (hErrorNonnegative : 0 ≤ error) (hError : error ≤ 1)
    (hTolerance : 0 ≤ tolerance)
    {active : Finset (Fin (rank + 2))} {majorant : ZMod modulus → ℝ}
    {sparse model : Fin (rank + 2) → ZMod modulus → ℝ}
    (hMajorantNonnegative : ∀ value, 0 ≤ majorant value)
    (hLinearForms : LinearFormsConditionWithin (apLinearFormsBudget (rank + 2))
      error modulus (Fact.out : modulus.Prime).pos majorant)
    (hFamily : IsMaskedFamily (Fact.out : modulus.Prime).pos
      active majorant sparse model pairTolerance)
    (coordinate : Fin (rank + 2))
    (hPowerTolerance :
      (2 : ℝ) ^
            (2 ^ ((Finset.univ : Finset (Fin (rank + 2))).erase coordinate).card - 1) *
          ((centeredBoxExpansionCount (rank + 2) : ℝ) * error) ≤
        tolerance ^
          (2 ^ ((Finset.univ : Finset (Fin (rank + 2))).erase coordinate).card)) :
    |zmodAverage (Fact.out : modulus.Prime).pos (fun value =>
      (majorant value - 1) *
        (dualAP (Fact.out : modulus.Prime).pos coordinate sparse value -
          dualAP (Fact.out : modulus.Prime).pos coordinate model value) ^ 2)| ≤
      4 * tolerance := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let sparseDual := dualAP hModulus coordinate sparse
  let modelDual := dualAP hModulus coordinate model
  let sparseSparse := zmodAverage hModulus (fun value =>
    (majorant value - 1) * sparseDual value * sparseDual value)
  let sparseModel := zmodAverage hModulus (fun value =>
    (majorant value - 1) * sparseDual value * modelDual value)
  let modelSparse := zmodAverage hModulus (fun value =>
    (majorant value - 1) * modelDual value * sparseDual value)
  let modelModel := zmodAverage hModulus (fun value =>
    (majorant value - 1) * modelDual value * modelDual value)
  have hSparseSparseRaw := weightedSelectedDualProduct_abs_le hRank hLengthModulus
    hErrorNonnegative hError hTolerance hMajorantNonnegative hLinearForms hFamily coordinate
    ![true, true] hPowerTolerance
  have hSparseModelRaw := weightedSelectedDualProduct_abs_le hRank hLengthModulus
    hErrorNonnegative hError hTolerance hMajorantNonnegative hLinearForms hFamily coordinate
    ![true, false] hPowerTolerance
  have hModelSparseRaw := weightedSelectedDualProduct_abs_le hRank hLengthModulus
    hErrorNonnegative hError hTolerance hMajorantNonnegative hLinearForms hFamily coordinate
    ![false, true] hPowerTolerance
  have hModelModelRaw := weightedSelectedDualProduct_abs_le hRank hLengthModulus
    hErrorNonnegative hError hTolerance hMajorantNonnegative hLinearForms hFamily coordinate
    ![false, false] hPowerTolerance
  have hTT0 : selectedDualFunctions ![true, true] sparse model 0 = sparse := by
    funext index value
    rfl
  have hTT1 : selectedDualFunctions ![true, true] sparse model 1 = sparse := by
    funext index value
    rfl
  have hTF0 : selectedDualFunctions ![true, false] sparse model 0 = sparse := by
    funext index value
    rfl
  have hTF1 : selectedDualFunctions ![true, false] sparse model 1 = model := by
    funext index value
    rfl
  have hFT0 : selectedDualFunctions ![false, true] sparse model 0 = model := by
    funext index value
    rfl
  have hFT1 : selectedDualFunctions ![false, true] sparse model 1 = sparse := by
    funext index value
    rfl
  have hFF0 : selectedDualFunctions ![false, false] sparse model 0 = model := by
    funext index value
    rfl
  have hFF1 : selectedDualFunctions ![false, false] sparse model 1 = model := by
    funext index value
    rfl
  have hSparseSparse : |sparseSparse| ≤ tolerance := by
    rw [hTT0, hTT1] at hSparseSparseRaw
    exact hSparseSparseRaw
  have hSparseModel : |sparseModel| ≤ tolerance := by
    rw [hTF0, hTF1] at hSparseModelRaw
    exact hSparseModelRaw
  have hModelSparse : |modelSparse| ≤ tolerance := by
    rw [hFT0, hFT1] at hModelSparseRaw
    exact hModelSparseRaw
  have hModelModel : |modelModel| ≤ tolerance := by
    rw [hFF0, hFF1] at hModelModelRaw
    exact hModelModelRaw
  have hExpansion :
      zmodAverage hModulus (fun value =>
        (majorant value - 1) * (sparseDual value - modelDual value) ^ 2) =
        sparseSparse - sparseModel - modelSparse + modelModel := by
    rw [show (fun value =>
        (majorant value - 1) * (sparseDual value - modelDual value) ^ 2) =
      (fun value =>
        ((majorant value - 1) * sparseDual value * sparseDual value -
          (majorant value - 1) * sparseDual value * modelDual value) -
          (majorant value - 1) * modelDual value * sparseDual value +
          (majorant value - 1) * modelDual value * modelDual value) by
      funext value
      ring]
    rw [zmodAverage_add, zmodAverage_sub, zmodAverage_sub]
  rw [show (fun value =>
      (majorant value - 1) *
        (dualAP hModulus coordinate sparse value -
          dualAP hModulus coordinate model value) ^ 2) =
      (fun value =>
        (majorant value - 1) * (sparseDual value - modelDual value) ^ 2) by rfl]
  rw [hExpansion]
  calc
    |sparseSparse - sparseModel - modelSparse + modelModel| ≤
        |sparseSparse - sparseModel - modelSparse| + |modelModel| := abs_add_le _ _
    _ ≤ (|sparseSparse - sparseModel| + |modelSparse|) + |modelModel| := by
      linarith [abs_sub (sparseSparse - sparseModel) modelSparse]
    _ ≤ ((|sparseSparse| + |sparseModel|) + |modelSparse|) + |modelModel| := by
      linarith [abs_sub sparseSparse sparseModel]
    _ ≤ 4 * tolerance := by linarith

end

end Submission.APStrongLinearFormsSquare
