import Submission.SieveShiftedSignedSubsetEuler

open scoped BigOperators

namespace Submission.SieveShiftedEulerSeparation

open Finset
open Submission.SieveAllocationPrimeDecay
open Submission.SieveCollisionPairBound
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedPairCollisionBonus
open Submission.SieveShiftedSignedSubsetEuler
open Submission.SieveSignedPrimeOuter

lemma one_add_sum_le_prod_one_add_of_nonnegative
    {ι : Type*} (support : Finset ι) (weight : ι → ℝ)
    (hWeight : ∀ index ∈ support, 0 ≤ weight index) :
    1 + ∑ index ∈ support, weight index ≤
      ∏ index ∈ support, (1 + weight index) := by
  classical
  induction support using Finset.induction_on with
  | empty => simp
  | @insert index support hIndex ih =>
      rw [Finset.sum_insert hIndex, Finset.prod_insert hIndex]
      have hIndexWeight : 0 ≤ weight index := hWeight index (by simp)
      have hSupportWeight : 0 ≤ ∑ value ∈ support, weight value :=
        Finset.sum_nonneg fun value hValue => hWeight value (by simp [hValue])
      have hInduction :
          1 + ∑ value ∈ support, weight value ≤
            ∏ value ∈ support, (1 + weight value) := by
        exact ih fun value hValue => hWeight value (by simp [hValue])
      calc
        1 + (weight index + ∑ value ∈ support, weight value) ≤
            (1 + weight index) *
              (1 + ∑ value ∈ support, weight value) := by
          nlinarith
        _ ≤ (1 + weight index) *
            ∏ value ∈ support, (1 + weight value) := by
          exact mul_le_mul_of_nonneg_left hInduction (by positivity)

noncomputable def shiftedGenericDecayEulerProduct
    (level terms : ℕ) : ℝ :=
  ∏ prime ∈ assignmentPrimeRange level terms,
    (1 + normalizedAllocationLocalWeightConstant terms *
      ((1 : ℝ) / prime) ^ 2)

noncomputable def shiftedPairCollisionEulerProduct
    {ambient : ℕ} (level terms : ℕ)
    (first second : ZMod ambient) : ℝ :=
  ∏ prime ∈ assignmentPrimeRange level terms,
    (1 + normalizedAllocationLocalWeightConstant terms *
      if prime ∣ shiftRepresentativeDifference first second then
        (1 : ℝ) / prime
      else 0)

lemma one_le_shiftedGenericDecayEulerProduct (level terms : ℕ) :
    1 ≤ shiftedGenericDecayEulerProduct level terms := by
  unfold shiftedGenericDecayEulerProduct
  exact Finset.one_le_prod₀ fun prime hPrime => by
    exact le_add_of_nonneg_right
      (mul_nonneg (normalizedAllocationLocalWeightConstant_nonnegative terms)
        (sq_nonneg _))

lemma one_le_shiftedPairCollisionEulerProduct
    {ambient : ℕ} (level terms : ℕ) (first second : ZMod ambient) :
    1 ≤ shiftedPairCollisionEulerProduct level terms first second := by
  unfold shiftedPairCollisionEulerProduct
  exact Finset.one_le_prod₀ fun prime hPrime => by
    apply le_add_of_nonneg_right
    exact mul_nonneg (normalizedAllocationLocalWeightConstant_nonnegative terms)
      (by split_ifs <;> positivity)

theorem one_add_shiftedAllocationPrimeDecayWeight_le_separated
    {ambient terms prime : ℕ} (shifts : Fin terms → ZMod ambient) :
    1 + shiftedAllocationPrimeDecayWeight prime shifts ≤
      (1 + normalizedAllocationLocalWeightConstant terms *
        ((1 : ℝ) / prime) ^ 2) *
      ∏ pair ∈ distinctFormPairs terms,
        (1 + normalizedAllocationLocalWeightConstant terms *
          if prime ∣ shiftRepresentativeDifference
              (shifts pair.1) (shifts pair.2) then
            (1 : ℝ) / prime
          else 0) := by
  let constant := normalizedAllocationLocalWeightConstant terms
  let generic := constant * ((1 : ℝ) / prime) ^ 2
  let pairWeight := fun pair : Fin terms × Fin terms =>
    constant *
      if prime ∣ shiftRepresentativeDifference
          (shifts pair.1) (shifts pair.2) then
        (1 : ℝ) / prime
      else 0
  have hConstant : 0 ≤ constant :=
    normalizedAllocationLocalWeightConstant_nonnegative terms
  have hGeneric : 0 ≤ generic := by
    exact mul_nonneg hConstant (sq_nonneg _)
  have hPairWeight : ∀ pair ∈ distinctFormPairs terms,
      0 ≤ pairWeight pair := by
    intro pair hPair
    dsimp only [pairWeight]
    exact mul_nonneg hConstant (by split_ifs <;> positivity)
  have hPairSum : 0 ≤ ∑ pair ∈ distinctFormPairs terms, pairWeight pair :=
    Finset.sum_nonneg hPairWeight
  calc
    1 + shiftedAllocationPrimeDecayWeight prime shifts =
        1 + generic +
          ∑ pair ∈ distinctFormPairs terms, pairWeight pair := by
      unfold shiftedAllocationPrimeDecayWeight
        shiftedPrimePairCollisionEnvelope
      dsimp only [generic, pairWeight, constant]
      rw [← Finset.mul_sum]
      ring
    _ ≤ (1 + generic) *
        (1 + ∑ pair ∈ distinctFormPairs terms, pairWeight pair) := by
      nlinarith
    _ ≤ (1 + generic) *
        ∏ pair ∈ distinctFormPairs terms, (1 + pairWeight pair) := by
      exact mul_le_mul_of_nonneg_left
        (one_add_sum_le_prod_one_add_of_nonnegative
          (distinctFormPairs terms) pairWeight hPairWeight)
        (by positivity)
    _ = _ := by
      rfl

theorem shifted_decayEulerProduct_le_generic_mul_pairProducts
    {ambient terms : ℕ} (level : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    (∏ prime ∈ assignmentPrimeRange level terms,
        (1 + shiftedAllocationPrimeDecayWeight prime shifts)) ≤
      shiftedGenericDecayEulerProduct level terms *
        ∏ pair ∈ distinctFormPairs terms,
          shiftedPairCollisionEulerProduct level terms
            (shifts pair.1) (shifts pair.2) := by
  calc
    (∏ prime ∈ assignmentPrimeRange level terms,
        (1 + shiftedAllocationPrimeDecayWeight prime shifts)) ≤
      ∏ prime ∈ assignmentPrimeRange level terms,
        ((1 + normalizedAllocationLocalWeightConstant terms *
            ((1 : ℝ) / prime) ^ 2) *
          ∏ pair ∈ distinctFormPairs terms,
            (1 + normalizedAllocationLocalWeightConstant terms *
              if prime ∣ shiftRepresentativeDifference
                  (shifts pair.1) (shifts pair.2) then
                (1 : ℝ) / prime
              else 0)) := by
      apply Finset.prod_le_prod₀
      · intro prime hPrime
        exact add_nonneg (by norm_num)
          (shiftedAllocationPrimeDecayWeight_nonnegative prime shifts)
      · intro prime hPrime
        exact one_add_shiftedAllocationPrimeDecayWeight_le_separated shifts
    _ = shiftedGenericDecayEulerProduct level terms *
        ∏ prime ∈ assignmentPrimeRange level terms,
          ∏ pair ∈ distinctFormPairs terms,
            (1 + normalizedAllocationLocalWeightConstant terms *
              if prime ∣ shiftRepresentativeDifference
                  (shifts pair.1) (shifts pair.2) then
                (1 : ℝ) / prime
              else 0) := by
      unfold shiftedGenericDecayEulerProduct
      rw [Finset.prod_mul_distrib]
    _ = _ := by
      unfold shiftedPairCollisionEulerProduct
      rw [Finset.prod_comm]

theorem shifted_decayEulerProduct_sub_one_le_generic_mul_pairProducts_sub_one
    {ambient terms : ℕ} (level : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    (∏ prime ∈ assignmentPrimeRange level terms,
        (1 + shiftedAllocationPrimeDecayWeight prime shifts)) - 1 ≤
      shiftedGenericDecayEulerProduct level terms *
        (∏ pair ∈ distinctFormPairs terms,
          shiftedPairCollisionEulerProduct level terms
            (shifts pair.1) (shifts pair.2)) - 1 := by
  exact sub_le_sub_right
    (shifted_decayEulerProduct_le_generic_mul_pairProducts level shifts) 1

end Submission.SieveShiftedEulerSeparation
