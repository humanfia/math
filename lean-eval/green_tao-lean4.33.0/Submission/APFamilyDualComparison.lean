import Submission.APFamilyCap
import Submission.CutTestCorrelation

open scoped BigOperators

namespace Submission.APFamilyDualComparison

open Finset
open Submission.FiniteAverage
open Submission.Transference
open Submission.GeneralizedVonNeumann
open Submission.APFamilyCount
open Submission.CutConvolution
open Submission.CutConvolutionClosure
open Submission.CutTestCorrelation
open Submission.ClosedTestDenseModel

lemma familyPoint_recenter {length modulus : ℕ} (coordinate index : Fin length)
    (value step : ZMod modulus) :
    value - (coordinate.val : ZMod modulus) * step +
        (index.val : ZMod modulus) * step =
      value + apOffset coordinate index * step := by
  simp only [apOffset, apOffsetInt]
  push_cast
  ring

theorem familyAPCount_as_dual {length modulus : ℕ} (hModulus : 0 < modulus)
    (coordinate : Fin length) (functions : Fin length → ZMod modulus → ℝ) :
    familyAPCount hModulus functions =
      zmodAverage hModulus (fun value =>
        functions coordinate value * dualAP hModulus coordinate functions value) := by
  rw [familyAPCount]
  rw [zmodProductAverage_recenter hModulus
    (fun step => (coordinate.val : ZMod modulus) * step)]
  unfold zmodProductAverage familyAPProduct dualAP
  apply congrArg (zmodAverage hModulus)
  funext value
  rw [← zmodAverage_smul]
  apply congrArg (zmodAverage hModulus)
  funext step
  change (∏ index : Fin length,
      functions index
        (value - (coordinate.val : ZMod modulus) * step +
          (index.val : ZMod modulus) * step)) = _
  rw [show (∏ index : Fin length,
      functions index
        (value - (coordinate.val : ZMod modulus) * step +
          (index.val : ZMod modulus) * step)) =
      functions coordinate value *
        ∏ index ∈ (Finset.univ : Finset (Fin length)).erase coordinate,
          functions index (value + apOffset coordinate index * step) by
    rw [← Finset.prod_erase_mul Finset.univ
      (fun index => functions index
        (value - (coordinate.val : ZMod modulus) * step +
          (index.val : ZMod modulus) * step))
      (Finset.mem_univ coordinate)]
    simp only [sub_add_cancel]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro index _hIndex
    rw [familyPoint_recenter coordinate index]]

lemma dualAP_update_self {length modulus : ℕ} (hModulus : 0 < modulus)
    (coordinate : Fin length) (functions : Fin length → ZMod modulus → ℝ)
    (replacement : ZMod modulus → ℝ) :
    dualAP hModulus coordinate (Function.update functions coordinate replacement) =
      dualAP hModulus coordinate functions := by
  classical
  funext value
  unfold dualAP
  apply congrArg (zmodAverage hModulus)
  funext step
  apply Finset.prod_congr rfl
  intro index hIndex
  have hDifferent : index ≠ coordinate := Finset.ne_of_mem_erase hIndex
  simp [Function.update, hDifferent]

theorem familyAPCount_update_as_dual {length modulus : ℕ} (hModulus : 0 < modulus)
    (coordinate : Fin length) (functions : Fin length → ZMod modulus → ℝ)
    (replacement : ZMod modulus → ℝ) :
    familyAPCount hModulus (Function.update functions coordinate replacement) =
      zmodAverage hModulus (fun value =>
        replacement value * dualAP hModulus coordinate functions value) := by
  classical
  rw [familyAPCount_as_dual hModulus coordinate]
  rw [dualAP_update_self hModulus coordinate functions replacement]
  apply congrArg (zmodAverage hModulus)
  funext value
  simp

theorem dualPairing_eq_updatedFamilyCount_sub
    {length modulus : ℕ} (hModulus : 0 < modulus)
    (coordinate : Fin length)
    (first second : Fin length → ZMod modulus → ℝ)
    (test : ZMod modulus → ℝ) :
    zmodAverage hModulus (fun value =>
      (dualAP hModulus coordinate first value -
        dualAP hModulus coordinate second value) * test value) =
      familyAPCount hModulus (Function.update first coordinate test) -
        familyAPCount hModulus (Function.update second coordinate test) := by
  rw [familyAPCount_update_as_dual, familyAPCount_update_as_dual,
    ← zmodAverage_sub]
  apply congrArg (zmodAverage hModulus)
  funext value
  ring

theorem dualAP_discrepancy_of_generator_countComparison
    {rank modulus : ℕ} [Fact modulus.Prime]
    (coordinate : Fin (rank + 2))
    (first second : Fin (rank + 2) → ZMod modulus → ℝ)
    {tolerance : ℝ}
    (hGeneratorComparison : ∀ test ∈
      cutGeneratorSet rank modulus (Fact.out : modulus.Prime).pos,
      |familyAPCount (Fact.out : modulus.Prime).pos
          (Function.update first coordinate test) -
        familyAPCount (Fact.out : modulus.Prime).pos
          (Function.update second coordinate test)| ≤ tolerance) :
    TestDiscrepancy (Fact.out : modulus.Prime).pos
      (cutTestSet rank modulus (Fact.out : modulus.Prime).pos)
      (dualAP (Fact.out : modulus.Prime).pos coordinate first)
      (dualAP (Fact.out : modulus.Prime).pos coordinate second)
      tolerance := by
  let hModulus := (Fact.out : modulus.Prime).pos
  let differenceWeight : ZMod modulus → ℝ := fun value =>
    dualAP hModulus coordinate first value -
      dualAP hModulus coordinate second value + 1
  have hGenerator : ∀ test ∈ cutGeneratorSet rank modulus hModulus,
      test ∈ correlationSublevel hModulus differenceWeight tolerance := by
    intro test hTest
    change |correlationValue hModulus differenceWeight test| ≤ tolerance
    rw [show correlationValue hModulus differenceWeight test =
        zmodAverage hModulus (fun value =>
          (dualAP hModulus coordinate first value -
            dualAP hModulus coordinate second value) * test value) by
      unfold correlationValue differenceWeight
      apply congrArg (zmodAverage hModulus)
      funext value
      ring]
    rw [dualPairing_eq_updatedFamilyCount_sub]
    exact hGeneratorComparison test hTest
  have hSigned : cutSignedGeneratorSet rank modulus hModulus ⊆
      correlationSublevel hModulus differenceWeight tolerance := by
    rintro test (hPositive | ⟨positive, hPositive, rfl⟩)
    · exact hGenerator test hPositive
    · have hControl := hGenerator positive hPositive
      change |correlationValue hModulus differenceWeight
        (fun value => -positive value)| ≤ tolerance
      have hNegation : correlationValue hModulus differenceWeight
          (fun value => -positive value) =
          -correlationValue hModulus differenceWeight positive := by
        rw [show (fun value => -positive value) = (-1 : ℝ) • positive by
          funext value
          simp]
        simpa using correlationValue_smul hModulus differenceWeight (-1) positive
      rw [hNegation, abs_neg]
      exact hControl
  intro test hTest
  change |zmodAverage hModulus (fun value =>
    (dualAP hModulus coordinate first value -
      dualAP hModulus coordinate second value) * test value)| ≤ tolerance
  have hMembership := closedConvexHull_min hSigned
    (convex_correlationSublevel hModulus differenceWeight tolerance)
    (isClosed_correlationSublevel hModulus differenceWeight tolerance) hTest
  simpa [correlationSublevel, correlationValue, differenceWeight] using hMembership

end Submission.APFamilyDualComparison
