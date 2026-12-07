import Submission.SieveShiftedEulerEvenEnvelope

noncomputable section

open scoped BigOperators

namespace Submission.SieveShiftedEulerPairProduct

open Finset
open Submission.Pseudorandom
open Submission.SieveCollisionPairBound
open Submission.SieveShiftedEulerEvenEnvelope
open Submission.SieveShiftedEulerSeparation
open Submission.SieveShiftedPairCorrelation
open Submission.SieveSignedPrimeOuter

def shiftedOrderedDistinctPairCount (terms : ℕ) : ℕ :=
  (distinctFormPairs terms).card

lemma shiftedOrderedDistinctPairCount_pos
    {terms : ℕ} (hTerms : 2 ≤ terms) :
    0 < shiftedOrderedDistinctPairCount terms := by
  unfold shiftedOrderedDistinctPairCount
  apply Finset.card_pos.mpr
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp [distinctFormPairs]

lemma shiftedOrderedDistinctPairCount_le_square (terms : ℕ) :
    shiftedOrderedDistinctPairCount terms ≤ terms ^ 2 := by
  unfold shiftedOrderedDistinctPairCount distinctFormPairs
  calc
    ((Finset.univ ×ˢ Finset.univ).filter fun pair : Fin terms × Fin terms =>
        pair.1 ≠ pair.2).card ≤ (Finset.univ ×ˢ Finset.univ).card :=
      Finset.card_filter_le _ _
    _ = terms ^ 2 := by simp [pow_two]

lemma prod_le_sum_pow_card_of_nonnegative
    {ι : Type*} (support : Finset ι) (hSupport : support.Nonempty)
    (weight : ι → ℝ) (hWeight : ∀ index ∈ support, 0 ≤ weight index) :
    (∏ index ∈ support, weight index) ≤
      ∑ index ∈ support, weight index ^ support.card := by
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
    simpa using Finset.prod_le_prod₀ hWeight hEach
  have hMaximumMem : maximum ∈ values := Finset.max'_mem values hValues
  obtain ⟨index, hIndex, hIndexMaximum⟩ := Finset.mem_image.mp hMaximumMem
  have hSingle : maximum ^ support.card ≤
      ∑ index ∈ support, weight index ^ support.card := by
    rw [← hIndexMaximum]
    exact Finset.single_le_sum
      (fun other hOther => pow_nonneg (hWeight other hOther) support.card) hIndex
  exact hProduct.trans hSingle

noncomputable def shiftedPairPoweredEulerEnvelope
    (level terms : ℕ) {ambient : ℕ} (difference : ZMod ambient) : ℝ :=
  shiftedPairEvenNaturalEulerEnvelope terms
      (assignmentPrimeRange level terms) difference ^
    shiftedOrderedDistinctPairCount terms

lemma shiftedPairPoweredEulerEnvelope_nonnegative
    (level terms : ℕ) {ambient : ℕ} (difference : ZMod ambient) :
    0 ≤ shiftedPairPoweredEulerEnvelope level terms difference := by
  unfold shiftedPairPoweredEulerEnvelope
  exact pow_nonneg
    (shiftedPairEvenNaturalEulerEnvelope_nonnegative terms
      (assignmentPrimeRange level terms) difference) _

lemma shiftedPairPoweredEulerEnvelope_neg
    (level terms : ℕ) {ambient : ℕ} (difference : ZMod ambient) :
    shiftedPairPoweredEulerEnvelope level terms (-difference) =
      shiftedPairPoweredEulerEnvelope level terms difference := by
  unfold shiftedPairPoweredEulerEnvelope
  rw [shiftedPairEvenNaturalEulerEnvelope_neg]

theorem shifted_pairCollisionEulerProduct_prod_le_pairCorrelationSum
    {ambient terms : ℕ} (hAmbient : 0 < ambient) (hTerms : 2 ≤ terms)
    (level : ℕ) (shifts : Fin terms → ZMod ambient) :
    (∏ pair ∈ distinctFormPairs terms,
      shiftedPairCollisionEulerProduct level terms
        (shifts pair.1) (shifts pair.2)) ≤
      2 * PairCorrelationSum
        (shiftedPairPoweredEulerEnvelope level terms) shifts := by
  let support := distinctFormPairs terms
  let envelope := fun difference : ZMod ambient =>
    shiftedPairEvenNaturalEulerEnvelope terms
      (assignmentPrimeRange level terms) difference
  have hSupport : support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmpty
    have hCountZero : shiftedOrderedDistinctPairCount terms = 0 := by
      simp [shiftedOrderedDistinctPairCount, support, hEmpty]
    exact (Nat.ne_of_gt (shiftedOrderedDistinctPairCount_pos hTerms)) hCountZero
  have hProductEnvelope :
      (∏ pair ∈ support,
        shiftedPairCollisionEulerProduct level terms
          (shifts pair.1) (shifts pair.2)) ≤
        ∏ pair ∈ support, envelope (shifts pair.1 - shifts pair.2) := by
    apply Finset.prod_le_prod₀
    · intro pair hPair
      exact zero_le_one.trans
        (one_le_shiftedPairCollisionEulerProduct level terms
          (shifts pair.1) (shifts pair.2))
    · intro pair hPair
      exact shiftedPairCollisionEulerProduct_le_evenEnvelope hAmbient level terms
        (shifts pair.1) (shifts pair.2)
  calc
    (∏ pair ∈ distinctFormPairs terms,
        shiftedPairCollisionEulerProduct level terms
          (shifts pair.1) (shifts pair.2)) ≤
      ∏ pair ∈ support, envelope (shifts pair.1 - shifts pair.2) := by
        simpa only [support] using hProductEnvelope
    _ ≤ ∑ pair ∈ support,
        envelope (shifts pair.1 - shifts pair.2) ^ support.card :=
      prod_le_sum_pow_card_of_nonnegative support hSupport
        (fun pair => envelope (shifts pair.1 - shifts pair.2))
        (fun pair hPair => shiftedPairEvenNaturalEulerEnvelope_nonnegative
          terms (assignmentPrimeRange level terms) _)
    _ = 2 * PairCorrelationSum
        (shiftedPairPoweredEulerEnvelope level terms) shifts := by
      change (∑ pair ∈ distinctFormPairs terms,
          shiftedPairPoweredEulerEnvelope level terms
            (shifts pair.1 - shifts pair.2)) = _
      exact orderedDistinctPairSum_eq_two_mul_pairCorrelationSum
        (shiftedPairPoweredEulerEnvelope level terms)
        (shiftedPairPoweredEulerEnvelope_neg level terms) shifts

end Submission.SieveShiftedEulerPairProduct
