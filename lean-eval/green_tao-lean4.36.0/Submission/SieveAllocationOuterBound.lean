import Submission.SieveAllocationResidualKernel

open scoped BigOperators

namespace Submission.SieveAllocationOuterBound

open Finset
open Submission.SieveAllocationResidualKernel
open Submission.SieveAllocationTransformBound
open Submission.SievePairAllocation
open Submission.SievePatternRescaling
open Submission.SieveSelectionPattern
open Submission.SieveSelbergEulerModel
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSignedSubsetExpansion

noncomputable def allocationEulerKernelBound
    (level wModulus : ℕ) (subset : Finset ℕ) (constant : ℝ) : ℝ :=
  (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
    (((assignmentSubsetPrimeProduct subset : ℕ) : ℝ) /
      Nat.totient (assignmentSubsetPrimeProduct subset)) ^ 2 *
    ((2 : ℝ) ^ subset.card *
      coprimeSquarefreeTotientReciprocalSum level
        (wModulus * assignmentSubsetPrimeProduct subset))

lemma allocationEulerKernelBound_nonnegative
    (level wModulus : ℕ) (subset : Finset ℕ) (constant : ℝ) :
    0 ≤ allocationEulerKernelBound level wModulus subset constant := by
  unfold allocationEulerKernelBound
  exact mul_nonneg
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (pow_nonneg (by norm_num) _)
      (coprimeSquarefreeTotientReciprocalSum_nonnegative level _))

lemma card_patternPairAllocations_le
    {forms : ℕ} (subset : Finset ℕ)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    (patternPairAllocations subset pattern index).card ≤ 4 ^ subset.card := by
  classical
  calc
    (patternPairAllocations subset pattern index).card ≤
        (Finset.univ : Finset (PatternPairAllocation subset)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = 4 ^ subset.card := by
      simp [PatternPairAllocation]

theorem abs_rescaledConditionedOneFormSelbergFactor_le
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    |rescaledConditionedOneFormSelbergFactor
        level wModulus subset pattern index| ≤
      (4 : ℝ) ^ subset.card *
        allocationEulerKernelBound level wModulus subset constant := by
  classical
  rw [rescaledConditionedOneFormSelbergFactor_eq_allocationSum hSubsetRange]
  let allocations := patternPairAllocations subset pattern index
  let bound := allocationEulerKernelBound level wModulus subset constant
  calc
    |∑ allocation ∈ allocations,
        ∑ pair ∈ allocationConditionedPairSupport
            level wModulus subset pattern index allocation,
          Submission.SieveExpansion.divisorPairCoefficient level pair *
            Submission.SieveRescaledPairDensity.rescaledQuotientPairDensity
              pattern index pair| ≤
      ∑ allocation ∈ allocations,
        |∑ pair ∈ allocationConditionedPairSupport
            level wModulus subset pattern index allocation,
          Submission.SieveExpansion.divisorPairCoefficient level pair *
            Submission.SieveRescaledPairDensity.rescaledQuotientPairDensity
              pattern index pair| := by
        exact Finset.abs_sum_le_sum_abs _ allocations
    _ ≤ ∑ _allocation ∈ allocations, bound := by
      apply Finset.sum_le_sum
      intro allocation hAllocation
      exact allocationQuotientDensitySum_abs_le_eulerKernel hSubsetRange
        hSubsetCoprime hW hConstant hEnvelope pattern index allocation
          (Finset.mem_filter.mp hAllocation).2
    _ = (allocations.card : ℝ) * bound := by simp
    _ ≤ (4 : ℝ) ^ subset.card * bound := by
      apply mul_le_mul_of_nonneg_right _
        (allocationEulerKernelBound_nonnegative level wModulus subset constant)
      exact_mod_cast card_patternPairAllocations_le subset pattern index

theorem abs_rescaledConditionedPatternFiberValue_le
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (pattern : PrimeSelectionPattern forms subset) :
    |rescaledConditionedPatternFiberValue
        level wModulus subset pattern| ≤
      ((4 : ℝ) ^ subset.card *
        allocationEulerKernelBound level wModulus subset constant) ^ forms := by
  classical
  unfold rescaledConditionedPatternFiberValue
  by_cases hPattern : Submission.SievePatternFiber.SelectionPatternNonempty pattern
  · rw [if_pos hPattern, Finset.abs_prod]
    calc
      (∏ index : Fin forms,
          |rescaledConditionedOneFormSelbergFactor
            level wModulus subset pattern index|) ≤
          ∏ _index : Fin forms,
            ((4 : ℝ) ^ subset.card *
              allocationEulerKernelBound level wModulus subset constant) := by
        apply Finset.prod_le_prod₀
        · intro index hIndex
          exact abs_nonneg _
        · intro index hIndex
          exact abs_rescaledConditionedOneFormSelbergFactor_le hSubsetRange
            hSubsetCoprime hW hConstant hEnvelope pattern index
      _ = ((4 : ℝ) ^ subset.card *
          allocationEulerKernelBound level wModulus subset constant) ^ forms := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg hPattern, abs_zero]
    exact pow_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
      (allocationEulerKernelBound_nonnegative level wModulus subset constant)) _

lemma card_primeSelectionPatterns
    (forms : ℕ) (subset : Finset ℕ) :
    Fintype.card (PrimeSelectionPattern forms subset) =
      (2 ^ forms) ^ subset.card := by
  simp [PrimeSelectionPattern]

theorem fixedSubsetSignedInteraction_abs_le_allocationEulerKernel
    {arity level forms wModulus residue : ℕ}
    (family : Fin forms → Submission.LinearForms.AffineForm arity)
    {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hFamily : ∀ prime ∈ subset,
      Submission.LinearForms.AffineForm.AdmissibleFamilyMod (N := prime) family)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    |Submission.SieveSelectionPattern.fixedSubsetSignedInteraction
        level wModulus residue family subset| ≤
      (((2 : ℝ) ^ forms) ^ subset.card) *
        (∏ prime : {prime // prime ∈ subset},
          2 * ((1 : ℝ) / (prime : ℕ)) ^ 2) *
        (((4 : ℝ) ^ subset.card *
          allocationEulerKernelBound level wModulus subset constant) ^ forms) := by
  classical
  rw [fixedSubsetSignedInteraction_eq_rescaledPatternProducts
    family hSubsetRange]
  let decay := ∏ prime : {prime // prime ∈ subset},
    2 * ((1 : ℝ) / (prime : ℕ)) ^ 2
  let fiberBound := ((4 : ℝ) ^ subset.card *
    allocationEulerKernelBound level wModulus subset constant) ^ forms
  have hPrime : ∀ prime ∈ subset, prime.Prime :=
    fun prime hPrime =>
      Submission.SieveFixedSubsetDecay.prime_of_mem_assignmentPrimeSubsetRange
        hSubsetRange hPrime
  have hDecay : 0 ≤ decay := by
    unfold decay
    positivity
  have hFiberBound : 0 ≤ fiberBound := by
    unfold fiberBound
    exact pow_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
      (allocationEulerKernelBound_nonnegative level wModulus subset constant)) _
  calc
    |∑ pattern : PrimeSelectionPattern forms subset,
        selectionPatternDifferenceProduct wModulus residue family subset pattern *
          rescaledConditionedPatternFiberValue
            level wModulus subset pattern| ≤
      ∑ pattern : PrimeSelectionPattern forms subset,
        |selectionPatternDifferenceProduct wModulus residue family subset pattern *
          rescaledConditionedPatternFiberValue
            level wModulus subset pattern| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _pattern : PrimeSelectionPattern forms subset,
        decay * fiberBound := by
      apply Finset.sum_le_sum
      intro pattern hPattern
      rw [abs_mul]
      exact mul_le_mul
        (Submission.SieveSelectionDensityDecay.selectionPatternDifferenceProduct_abs_le_primeDecay
          family subset hPrime hSubsetCoprime hFamily pattern)
        (abs_rescaledConditionedPatternFiberValue_le hSubsetRange hSubsetCoprime
          hW hConstant hEnvelope pattern)
        (abs_nonneg _) hDecay
    _ = (Fintype.card (PrimeSelectionPattern forms subset) : ℝ) *
        (decay * fiberBound) := by simp
    _ = (((2 : ℝ) ^ forms) ^ subset.card) * decay * fiberBound := by
      rw [card_primeSelectionPatterns]
      push_cast
      ring
    _ = _ := by ring

end Submission.SieveAllocationOuterBound
