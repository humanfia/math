import Submission.SieveAllocationOuterBound
import Submission.SieveShiftedSelectionPairEnvelope

open scoped BigOperators

namespace Submission.SieveShiftedFixedSubsetBound

open Finset
open Submission.SieveAllocationOuterBound
open Submission.SieveFixedSubsetDecay
open Submission.SievePatternRescaling
open Submission.SieveSelectionPattern
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedSelectionPairEnvelope
open Submission.SieveSignedSubsetExpansion

theorem shifted_fixedSubsetSignedInteraction_abs_le_allocationEulerKernel
    {ambient terms level wModulus residue : ℕ}
    (shifts : Fin terms → ZMod ambient) {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level terms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    |fixedSubsetSignedInteraction level wModulus residue
        (shiftedFamily shifts) subset| ≤
      (((2 : ℝ) ^ terms) ^ subset.card) *
        (∏ prime : {prime // prime ∈ subset},
          shiftedPatternPrimeEnvelope (prime : ℕ) shifts) *
        (((4 : ℝ) ^ subset.card *
          allocationEulerKernelBound
            level wModulus subset constant) ^ terms) := by
  classical
  rw [fixedSubsetSignedInteraction_eq_rescaledPatternProducts
    (shiftedFamily shifts) hSubsetRange]
  let primeProduct := ∏ prime : {prime // prime ∈ subset},
    shiftedPatternPrimeEnvelope (prime : ℕ) shifts
  let fiberBound := ((4 : ℝ) ^ subset.card *
    allocationEulerKernelBound level wModulus subset constant) ^ terms
  have hPrime : ∀ prime ∈ subset, prime.Prime :=
    fun prime hPrime => prime_of_mem_assignmentPrimeSubsetRange
      hSubsetRange hPrime
  have hPrimeProduct : 0 ≤ primeProduct := by
    unfold primeProduct
    exact Finset.prod_nonneg fun prime hPrimeMember =>
      shiftedPatternPrimeEnvelope_nonnegative shifts
  have hFiberBound : 0 ≤ fiberBound := by
    unfold fiberBound
    exact pow_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
      (allocationEulerKernelBound_nonnegative
        level wModulus subset constant)) _
  calc
    |∑ pattern : PrimeSelectionPattern terms subset,
        selectionPatternDifferenceProduct wModulus residue
            (shiftedFamily shifts) subset pattern *
          rescaledConditionedPatternFiberValue
            level wModulus subset pattern| ≤
        ∑ pattern : PrimeSelectionPattern terms subset,
          |selectionPatternDifferenceProduct wModulus residue
              (shiftedFamily shifts) subset pattern *
            rescaledConditionedPatternFiberValue
              level wModulus subset pattern| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _pattern : PrimeSelectionPattern terms subset,
          primeProduct * fiberBound := by
      apply Finset.sum_le_sum
      intro pattern hPattern
      rw [abs_mul]
      exact mul_le_mul
        (shifted_selectionPatternDifferenceProduct_abs_le_pairEnvelopeProduct
          shifts subset hPrime hSubsetCoprime pattern)
        (abs_rescaledConditionedPatternFiberValue_le
          hSubsetRange hSubsetCoprime hW hConstant hEnvelope pattern)
        (abs_nonneg _) hPrimeProduct
    _ = (Fintype.card (PrimeSelectionPattern terms subset) : ℝ) *
        (primeProduct * fiberBound) := by
      simp
    _ = (((2 : ℝ) ^ terms) ^ subset.card) *
        primeProduct * fiberBound := by
      rw [card_primeSelectionPatterns]
      push_cast
      ring
    _ = _ := by
      rfl

end Submission.SieveShiftedFixedSubsetBound
