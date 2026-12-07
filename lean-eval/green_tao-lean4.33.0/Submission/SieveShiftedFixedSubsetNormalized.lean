import Submission.SieveAllocationNormalizedBound
import Submission.SieveShiftedFixedSubsetBound

open scoped BigOperators

namespace Submission.SieveShiftedFixedSubsetNormalized

open Finset
open Submission.SieveAllocationNormalizedBound
open Submission.SieveAllocationOuterBound
open Submission.SieveConditionedFactorBound
open Submission.SieveExpansion
open Submission.SieveSelectionPattern
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedFixedSubsetBound
open Submission.SieveShiftedSelectionPairEnvelope
open Submission.SieveSignedSubsetExpansion

theorem normalized_shifted_fixedSubsetSignedInteraction_abs_le_allocationEulerKernel
    {ambient terms level wModulus residue : ℕ}
    (shifts : Fin terms → ZMod ambient) {subset : Finset ℕ}
    (hLevel : 3 ≤ level)
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level terms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        majorantNormalizer wModulus level) ^ terms) *
      |fixedSubsetSignedInteraction level wModulus residue
        (shiftedFamily shifts) subset| ≤
      (((2 : ℝ) ^ terms) ^ subset.card) *
        (∏ prime : {prime // prime ∈ subset},
          shiftedPatternPrimeEnvelope (prime : ℕ) shifts) *
        (((4 : ℝ) ^ subset.card *
          normalizedAllocationEulerKernelBound
            wModulus subset constant) ^ terms) := by
  let scale := ((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
    majorantNormalizer wModulus level
  let patternCount := ((2 : ℝ) ^ terms) ^ subset.card
  let primeProduct := ∏ prime : {prime // prime ∈ subset},
    shiftedPatternPrimeEnvelope (prime : ℕ) shifts
  let allocationCount := (4 : ℝ) ^ subset.card
  let kernel := allocationEulerKernelBound level wModulus subset constant
  let normalizedKernel := normalizedAllocationEulerKernelBound
    wModulus subset constant
  have hScale : 0 ≤ scale := by
    unfold scale
    exact mul_nonneg (sq_nonneg _)
      (majorantNormalizer_nonnegative hLevel hW)
  have hPatternCount : 0 ≤ patternCount := by
    unfold patternCount
    positivity
  have hPrimeProduct : 0 ≤ primeProduct := by
    unfold primeProduct
    exact Finset.prod_nonneg fun prime hPrime =>
      shiftedPatternPrimeEnvelope_nonnegative shifts
  have hAllocationCount : 0 ≤ allocationCount := by
    unfold allocationCount
    positivity
  have hKernel : 0 ≤ kernel := by
    exact allocationEulerKernelBound_nonnegative
      level wModulus subset constant
  have hNormalizedKernel : 0 ≤ normalizedKernel := by
    exact normalizedAllocationEulerKernelBound_nonnegative
      wModulus subset constant
  have hNormalize : scale * kernel ≤ normalizedKernel := by
    exact majorantScale_mul_allocationEulerKernelBound_le
      hLevel hSubsetRange hSubsetCoprime hW constant
  have hFixed := shifted_fixedSubsetSignedInteraction_abs_le_allocationEulerKernel
    (residue := residue) shifts hSubsetRange hSubsetCoprime
      hW hConstant hEnvelope
  calc
    scale ^ terms *
        |fixedSubsetSignedInteraction level wModulus residue
          (shiftedFamily shifts) subset| ≤
      scale ^ terms *
        (patternCount * primeProduct *
          (allocationCount * kernel) ^ terms) :=
      mul_le_mul_of_nonneg_left hFixed (pow_nonneg hScale terms)
    _ = patternCount * primeProduct *
        (allocationCount * (scale * kernel)) ^ terms := by
      ring
    _ ≤ patternCount * primeProduct *
        (allocationCount * normalizedKernel) ^ terms := by
      gcongr
    _ = _ := by
      rfl

end Submission.SieveShiftedFixedSubsetNormalized
