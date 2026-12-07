import Submission.APHybridStep
import Submission.CutDenseModel

namespace Submission.APHybridTerminal

open Submission.FiniteAverage
open Submission.Transference
open Submission.GeneralizedVonNeumann
open Submission.ClosedTestDenseModel
open Submission.CutConvolutionClosure
open Submission.APBoundedCut

lemma terminalHybridDual_eq_modelDual
    {rank modulus : ℕ} (hModulus : 0 < modulus)
    (sparse model : ZMod modulus → ℝ) :
    dualAP hModulus (Fin.last (rank + 1))
        (hybridDualFunctions (rank + 1) sparse model) =
      dualAP hModulus (Fin.last (rank + 1)) (fun _ => model) := by
  funext value
  unfold dualAP
  apply congrArg (zmodAverage hModulus)
  funext step
  apply Finset.prod_congr rfl
  intro index hIndex
  have hDifferent : index ≠ Fin.last (rank + 1) := Finset.ne_of_mem_erase hIndex
  have hBefore : index.val < rank + 1 := by
    by_contra hNotBefore
    have hValue : index.val = rank + 1 := by omega
    exact hDifferent (Fin.ext hValue)
  simp [hybridDualFunctions, hBefore]

theorem terminalHybridAPDifference_le
    {rank modulus : ℕ} [Fact modulus.Prime]
    (hRank : 0 < rank) (hLengthModulus : rank + 2 < modulus)
    {sparse model : ZMod modulus → ℝ} {density tolerance : ℝ}
    (hModel : IsTestDenseModel (Fact.out : modulus.Prime).pos
      (cutTestSet rank modulus (Fact.out : modulus.Prime).pos)
      sparse density tolerance model) :
    |hybridAPCount (length := rank + 2) (Fact.out : modulus.Prime).pos
          (rank + 1) sparse model -
        hybridAPCount (length := rank + 2) (Fact.out : modulus.Prime).pos
          (rank + 2) sparse model| ≤ tolerance := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let coordinate : Fin (rank + 2) := Fin.last (rank + 1)
  have hDual : dualAP hModulus coordinate
      (hybridDualFunctions (rank + 1) sparse model) =
      dualAP hModulus coordinate (fun _ => model) :=
    terminalHybridDual_eq_modelDual hModulus sparse model
  have hTest : dualAP hModulus coordinate (fun _ => model) ∈
      cutTestSet rank modulus hModulus := by
    rw [← apDual_eq_dualAP]
    exact apDual_mem_cutTestSet hRank hLengthModulus coordinate (fun _ => model)
      (fun _ value => ⟨hModel.nonnegative value, hModel.bounded value⟩)
  rw [hybridAPDifference_as_dual hModulus (by omega : rank + 1 < rank + 2)]
  change |zmodAverage hModulus (fun value =>
    (sparse value - model value) *
      dualAP hModulus coordinate (hybridDualFunctions (rank + 1) sparse model) value)| ≤
        tolerance
  rw [hDual]
  exact hModel.discrepancy _ hTest

end Submission.APHybridTerminal
