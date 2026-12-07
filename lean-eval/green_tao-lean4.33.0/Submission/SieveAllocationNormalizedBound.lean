import Submission.SieveAllocationOuterBound
import Submission.SievePatternEulerNorm

open scoped BigOperators

namespace Submission.SieveAllocationNormalizedBound

open Finset
open Submission.SieveAllocationOuterBound
open Submission.SieveAllocationResidualKernel
open Submission.SieveAllocationTransformBound
open Submission.SieveExpansion
open Submission.SievePatternEulerNorm
open Submission.SieveSelbergEulerModel
open Submission.SieveSelbergEulerProductBound
open Submission.SieveSelbergUniformEulerBound
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSignedSubsetExpansion

noncomputable def normalizedAllocationEulerKernelBound
    (wModulus : ℕ) (subset : Finset ℕ) (constant : ℝ) : ℝ :=
  2 * (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
    (2 : ℝ) ^ subset.card *
    ((wModulus : ℝ) / Nat.totient wModulus) *
    (((assignmentSubsetPrimeProduct subset : ℕ) : ℝ) /
      Nat.totient (assignmentSubsetPrimeProduct subset)) ^ 2 *
    reciprocalEulerGlobalNormBound
      (wModulus * assignmentSubsetPrimeProduct subset)

lemma normalizedAllocationEulerKernelBound_nonnegative
    (wModulus : ℕ) (subset : Finset ℕ) (constant : ℝ) :
    0 ≤ normalizedAllocationEulerKernelBound wModulus subset constant := by
  unfold normalizedAllocationEulerKernelBound
  exact mul_nonneg (by positivity)
    (reciprocalEulerGlobalNormBound_nonnegative _)

theorem majorantScale_mul_allocationEulerKernelBound_le
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hLevel : 3 ≤ level)
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) (constant : ℝ) :
    (((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        majorantNormalizer wModulus level) *
      allocationEulerKernelBound level wModulus subset constant ≤
        normalizedAllocationEulerKernelBound wModulus subset constant := by
  let product := assignmentSubsetPrimeProduct subset
  have hProduct : 0 < product := assignmentSubsetPrimeProduct_pos hSubsetRange
  have hCoprime : wModulus.Coprime product :=
    assignmentSubsetPrimeProduct_coprime hSubsetCoprime
  have hUniform := majorantNormalizer_mul_eulerModel_mul_squarefree_le_globalNorm
    hLevel hW hProduct hCoprime
  have hIdentity :
      (((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
          majorantNormalizer wModulus level) *
        allocationEulerKernelBound level wModulus subset constant =
      ((constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        (2 : ℝ) ^ subset.card) *
        (majorantNormalizer wModulus level *
          oneFormSelbergEulerModel level (wModulus * product)) := by
    unfold allocationEulerKernelBound oneFormSelbergEulerModel product
    rw [Nat.totient_mul hCoprime]
    push_cast
    ring
  rw [hIdentity]
  refine (mul_le_mul_of_nonneg_left hUniform ?_).trans_eq ?_
  · positivity
  · unfold normalizedAllocationEulerKernelBound product
    ring

theorem reciprocalEulerGlobalNormBound_mul_assignmentSubsetPrimeProduct
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) :
    reciprocalEulerGlobalNormBound
        (wModulus * assignmentSubsetPrimeProduct subset) =
      reciprocalEulerGlobalNormBound wModulus *
        ∏ prime : {prime // prime ∈ subset},
          (1 + ((prime : ℕ) : ℝ)⁻¹) := by
  have hProduct := assignmentSubsetPrimeProduct_pos hSubsetRange
  have hCoprime := assignmentSubsetPrimeProduct_coprime hSubsetCoprime
  rw [reciprocalEulerGlobalNormBound_mul hW hProduct hCoprime]
  unfold reciprocalEulerExceptionalNorm
  rw [assignmentSubsetPrimeProduct_primeFactors hSubsetRange]
  rw [← Finset.prod_coe_sort subset]

theorem normalizedAllocationEulerKernelBound_eq_primeProduct
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) (constant : ℝ) :
    normalizedAllocationEulerKernelBound wModulus subset constant =
      2 * (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        ((wModulus : ℝ) / Nat.totient wModulus) *
        reciprocalEulerGlobalNormBound wModulus *
        ((2 : ℝ) ^ subset.card *
          (((assignmentSubsetPrimeProduct subset : ℕ) : ℝ) /
            Nat.totient (assignmentSubsetPrimeProduct subset)) ^ 2 *
          (∏ prime : {prime // prime ∈ subset},
            (1 + ((prime : ℕ) : ℝ)⁻¹))) := by
  unfold normalizedAllocationEulerKernelBound
  rw [reciprocalEulerGlobalNormBound_mul_assignmentSubsetPrimeProduct
    hSubsetRange hSubsetCoprime hW]
  ring

theorem normalizedFixedSubsetSignedInteraction_abs_le_allocationEulerKernel
    {arity level forms wModulus residue : ℕ}
    (family : Fin forms → Submission.LinearForms.AffineForm arity)
    {subset : Finset ℕ}
    (hLevel : 3 ≤ level)
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hFamily : ∀ prime ∈ subset,
      Submission.LinearForms.AffineForm.AdmissibleFamilyMod (N := prime) family)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        majorantNormalizer wModulus level) ^ forms) *
      |Submission.SieveSelectionPattern.fixedSubsetSignedInteraction
        level wModulus residue family subset| ≤
      (((2 : ℝ) ^ forms) ^ subset.card) *
        (∏ prime : {prime // prime ∈ subset},
          2 * ((1 : ℝ) / (prime : ℕ)) ^ 2) *
        (((4 : ℝ) ^ subset.card *
          normalizedAllocationEulerKernelBound
            wModulus subset constant) ^ forms) := by
  let scale := ((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
    majorantNormalizer wModulus level
  let patternCount := ((2 : ℝ) ^ forms) ^ subset.card
  let decay := ∏ prime : {prime // prime ∈ subset},
    2 * ((1 : ℝ) / (prime : ℕ)) ^ 2
  let allocationCount := (4 : ℝ) ^ subset.card
  let kernel := allocationEulerKernelBound level wModulus subset constant
  let normalizedKernel := normalizedAllocationEulerKernelBound
    wModulus subset constant
  have hScale : 0 ≤ scale := by
    unfold scale
    exact mul_nonneg (sq_nonneg _)
      (Submission.SieveConditionedFactorBound.majorantNormalizer_nonnegative hLevel hW)
  have hPatternCount : 0 ≤ patternCount := by
    unfold patternCount
    positivity
  have hDecay : 0 ≤ decay := by
    unfold decay
    positivity
  have hAllocationCount : 0 ≤ allocationCount := by
    unfold allocationCount
    positivity
  have hKernel : 0 ≤ kernel := by
    exact allocationEulerKernelBound_nonnegative level wModulus subset constant
  have hNormalizedKernel : 0 ≤ normalizedKernel := by
    exact normalizedAllocationEulerKernelBound_nonnegative wModulus subset constant
  have hNormalize : scale * kernel ≤ normalizedKernel := by
    exact majorantScale_mul_allocationEulerKernelBound_le hLevel hSubsetRange
      hSubsetCoprime hW constant
  have hFixed := fixedSubsetSignedInteraction_abs_le_allocationEulerKernel
    (residue := residue) family hSubsetRange hSubsetCoprime hFamily hW hConstant hEnvelope
  calc
    scale ^ forms *
        |Submission.SieveSelectionPattern.fixedSubsetSignedInteraction
          level wModulus residue family subset| ≤
      scale ^ forms *
        (patternCount * decay * (allocationCount * kernel) ^ forms) :=
      mul_le_mul_of_nonneg_left hFixed (pow_nonneg hScale forms)
    _ = patternCount * decay *
        (allocationCount * (scale * kernel)) ^ forms := by ring
    _ ≤ patternCount * decay *
        (allocationCount * normalizedKernel) ^ forms := by
      gcongr
    _ = _ := by rfl

end Submission.SieveAllocationNormalizedBound
