import Submission.SievePrimorialTransformEnvelope
import Submission.SieveShiftedCoprimeCenteredEnvelope

open scoped BigOperators

namespace Submission.SieveShiftedCoprimeCenteredProduct

open Finset
open Submission.Pseudorandom
open Submission.SieveAllocationPrimewiseBound
open Submission.SieveCollisionPairBound
open Submission.SievePrimorialTransformEnvelope
open Submission.SieveShiftedCoprimeCenteredEnvelope
open Submission.SieveShiftedCoprimeEulerSeparation
open Submission.SieveShiftedEulerPairProduct
open Submission.SieveShiftedPairCorrelation

theorem prod_sub_one_le_sum_pow_card_sub_one
    {ι : Type*} (support : Finset ι) (hSupport : support.Nonempty)
    (weight : ι → ℝ) (hWeight : ∀ index ∈ support, 1 ≤ weight index) :
    (∏ index ∈ support, weight index) - 1 ≤
      ∑ index ∈ support, (weight index ^ support.card - 1) := by
  classical
  let values := support.image weight
  have hValues : values.Nonempty := hSupport.image weight
  let maximum := values.max' hValues
  have hEach : ∀ index ∈ support, weight index ≤ maximum := by
    intro index hIndex
    exact Finset.le_max' values (weight index)
      (Finset.mem_image.mpr ⟨index, hIndex, rfl⟩)
  have hProduct : (∏ index ∈ support, weight index) ≤
      maximum ^ support.card := by
    simpa using Finset.prod_le_prod₀
      (fun index hIndex => zero_le_one.trans (hWeight index hIndex)) hEach
  have hMaximumMem : maximum ∈ values := Finset.max'_mem values hValues
  obtain ⟨index, hIndex, hIndexMaximum⟩ := Finset.mem_image.mp hMaximumMem
  have hCentered : ∀ other ∈ support,
      0 ≤ weight other ^ support.card - 1 := by
    intro other hOther
    exact sub_nonneg.mpr (one_le_pow₀ (hWeight other hOther))
  have hSingle : maximum ^ support.card - 1 ≤
      ∑ other ∈ support, (weight other ^ support.card - 1) := by
    rw [← hIndexMaximum]
    exact Finset.single_le_sum hCentered hIndex
  exact (sub_le_sub_right hProduct 1).trans hSingle

theorem coprimeShiftedPairCollisionProduct_sub_one_le_pairCorrelationSum
    {ambient terms : ℕ} (hAmbient : 0 < ambient) (hTerms : 2 ≤ terms)
    (cutoff level : ℕ) (shifts : Fin terms → ZMod ambient) :
    (∏ pair ∈ distinctFormPairs terms,
        coprimeShiftedPairCollisionEulerProduct
          (primorial cutoff) level terms (shifts pair.1) (shifts pair.2)) - 1 ≤
      2 * PairCorrelationSum
        (coprimeShiftedPairCenteredPoweredEnvelope cutoff level terms) shifts := by
  let support := distinctFormPairs terms
  let weight := fun pair : Fin terms × Fin terms =>
    coprimeShiftedPairCollisionEulerProduct
      (primorial cutoff) level terms (shifts pair.1) (shifts pair.2)
  have hSupport : support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmpty
    have hCountZero : shiftedOrderedDistinctPairCount terms = 0 := by
      simp [shiftedOrderedDistinctPairCount, support, hEmpty]
    exact (Nat.ne_of_gt (shiftedOrderedDistinctPairCount_pos hTerms)) hCountZero
  have hWeight : ∀ pair ∈ support, 1 ≤ weight pair := by
    intro pair hPair
    exact one_le_coprimeShiftedPairCollisionEulerProduct
      (primorial cutoff) level terms (shifts pair.1) (shifts pair.2)
  have hProduct := prod_sub_one_le_sum_pow_card_sub_one
    support hSupport weight hWeight
  have hCentered :
      (∑ pair ∈ support, (weight pair ^ support.card - 1)) ≤
        ∑ pair ∈ support,
          coprimeShiftedPairCenteredPoweredEnvelope cutoff level terms
            (shifts pair.1 - shifts pair.2) := by
    apply Finset.sum_le_sum
    intro pair hPair
    simpa only [support, weight, shiftedOrderedDistinctPairCount] using
      coprimeShiftedPairCollisionEulerProduct_pow_sub_one_le_centered
        hAmbient cutoff level terms (shifts pair.1) (shifts pair.2)
  calc
    (∏ pair ∈ distinctFormPairs terms,
        coprimeShiftedPairCollisionEulerProduct
          (primorial cutoff) level terms (shifts pair.1) (shifts pair.2)) - 1 ≤
      ∑ pair ∈ support, (weight pair ^ support.card - 1) := by
        simpa only [support, weight] using hProduct
    _ ≤ ∑ pair ∈ support,
        coprimeShiftedPairCenteredPoweredEnvelope cutoff level terms
          (shifts pair.1 - shifts pair.2) := hCentered
    _ = 2 * PairCorrelationSum
        (coprimeShiftedPairCenteredPoweredEnvelope cutoff level terms) shifts := by
      simpa only [support] using
        orderedDistinctPairSum_eq_two_mul_pairCorrelationSum
          (coprimeShiftedPairCenteredPoweredEnvelope cutoff level terms)
          (coprimeShiftedPairCenteredPoweredEnvelope_neg cutoff level terms) shifts

noncomputable def normalizedCoprimeShiftedCollisionWitness
    (cutoff level terms : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) : ℝ :=
  2 * normalizedAllocationFixedKernel (primorial cutoff)
      (primorialTransformEnvelopeConstant cutoff) ^ terms *
    coprimeShiftedPairCenteredPoweredEnvelope
      cutoff level terms difference

lemma normalizedCoprimeShiftedCollisionWitness_nonnegative
    (cutoff level terms : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) :
    0 ≤ normalizedCoprimeShiftedCollisionWitness
      cutoff level terms difference := by
  unfold normalizedCoprimeShiftedCollisionWitness
  exact mul_nonneg
    (mul_nonneg (by norm_num) <| pow_nonneg
      (normalizedAllocationFixedKernel_nonnegative
        (primorial cutoff) (primorialTransformEnvelopeConstant cutoff)) terms)
    (coprimeShiftedPairCenteredPoweredEnvelope_nonnegative
      cutoff level terms difference)

theorem normalized_coprimeShiftedCollisionProduct_sub_one_le_pairCorrelationSum
    {ambient terms : ℕ} (hAmbient : 0 < ambient) (hTerms : 2 ≤ terms)
    (cutoff level : ℕ) (shifts : Fin terms → ZMod ambient) :
    normalizedAllocationFixedKernel (primorial cutoff)
          (primorialTransformEnvelopeConstant cutoff) ^ terms *
        ((∏ pair ∈ distinctFormPairs terms,
          coprimeShiftedPairCollisionEulerProduct
            (primorial cutoff) level terms (shifts pair.1) (shifts pair.2)) - 1) ≤
      PairCorrelationSum
        (normalizedCoprimeShiftedCollisionWitness cutoff level terms) shifts := by
  have hKernelNonnegative :
      0 ≤ normalizedAllocationFixedKernel (primorial cutoff)
        (primorialTransformEnvelopeConstant cutoff) ^ terms :=
    pow_nonneg (normalizedAllocationFixedKernel_nonnegative
      (primorial cutoff) (primorialTransformEnvelopeConstant cutoff)) terms
  have hProduct := coprimeShiftedPairCollisionProduct_sub_one_le_pairCorrelationSum
    hAmbient hTerms cutoff level shifts
  calc
    normalizedAllocationFixedKernel (primorial cutoff)
          (primorialTransformEnvelopeConstant cutoff) ^ terms *
        ((∏ pair ∈ distinctFormPairs terms,
          coprimeShiftedPairCollisionEulerProduct
            (primorial cutoff) level terms (shifts pair.1) (shifts pair.2)) - 1) ≤
      normalizedAllocationFixedKernel (primorial cutoff)
          (primorialTransformEnvelopeConstant cutoff) ^ terms *
        (2 * PairCorrelationSum
          (coprimeShiftedPairCenteredPoweredEnvelope cutoff level terms) shifts) :=
      mul_le_mul_of_nonneg_left hProduct hKernelNonnegative
    _ = PairCorrelationSum
        (normalizedCoprimeShiftedCollisionWitness cutoff level terms) shifts := by
      unfold PairCorrelationSum normalizedCoprimeShiftedCollisionWitness
      simp_rw [Finset.mul_sum]
      ring_nf

end Submission.SieveShiftedCoprimeCenteredProduct
