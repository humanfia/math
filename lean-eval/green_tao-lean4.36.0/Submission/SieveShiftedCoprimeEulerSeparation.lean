import Submission.SieveAllocationCoprimeOuter
import Submission.SieveShiftedCoprimeSubsetEuler
import Submission.SieveShiftedEulerSeparation

open scoped BigOperators

namespace Submission.SieveShiftedCoprimeEulerSeparation

open Finset
open Submission.SieveAllocationCoprimeOuter
open Submission.SieveAllocationPrimeDecay
open Submission.SieveAllocationSubsetOuter
open Submission.SieveCollisionPairBound
open Submission.SieveShiftedCoprimeSubsetEuler
open Submission.SieveShiftedEulerSeparation
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedSignedSubsetEuler
open Submission.SieveSignedPrimeOuter

noncomputable def coprimeShiftedPairCollisionPrimeWeight
    {ambient : ℕ} (wModulus terms prime : ℕ)
    (first second : ZMod ambient) : ℝ :=
  if wModulus.Coprime prime then
    normalizedAllocationLocalWeightConstant terms *
      if prime ∣ shiftRepresentativeDifference first second then
        (1 : ℝ) / prime
      else 0
  else 0

lemma coprimeShiftedPairCollisionPrimeWeight_nonnegative
    {ambient : ℕ} (wModulus terms prime : ℕ)
    (first second : ZMod ambient) :
    0 ≤ coprimeShiftedPairCollisionPrimeWeight
      wModulus terms prime first second := by
  by_cases hCoprime : wModulus.Coprime prime
  · by_cases hCollision : prime ∣ shiftRepresentativeDifference first second
    · rw [coprimeShiftedPairCollisionPrimeWeight, if_pos hCoprime,
        if_pos hCollision]
      have hPrimeNonnegative : (0 : ℝ) ≤ (prime : ℝ) := Nat.cast_nonneg prime
      exact mul_nonneg
        (normalizedAllocationLocalWeightConstant_nonnegative terms)
        (div_nonneg (by norm_num) hPrimeNonnegative)
    · rw [coprimeShiftedPairCollisionPrimeWeight, if_pos hCoprime,
        if_neg hCollision, mul_zero]
  · rw [coprimeShiftedPairCollisionPrimeWeight, if_neg hCoprime]

noncomputable def coprimeShiftedPairCollisionEulerProduct
    {ambient : ℕ} (wModulus level terms : ℕ)
    (first second : ZMod ambient) : ℝ :=
  ∏ prime ∈ assignmentPrimeRange level terms,
    (1 + coprimeShiftedPairCollisionPrimeWeight
      wModulus terms prime first second)

lemma one_le_coprimeShiftedPairCollisionEulerProduct
    {ambient : ℕ} (wModulus level terms : ℕ)
    (first second : ZMod ambient) :
    1 ≤ coprimeShiftedPairCollisionEulerProduct
      wModulus level terms first second := by
  unfold coprimeShiftedPairCollisionEulerProduct
  exact Finset.one_le_prod₀ fun prime hPrime =>
    le_add_of_nonneg_right
      (coprimeShiftedPairCollisionPrimeWeight_nonnegative
        wModulus terms prime first second)

lemma coprimeShiftedPairCollisionPrimeWeight_le
    {ambient : ℕ} (wModulus terms prime : ℕ)
    (first second : ZMod ambient) :
    coprimeShiftedPairCollisionPrimeWeight
        wModulus terms prime first second ≤
      normalizedAllocationLocalWeightConstant terms *
        if prime ∣ shiftRepresentativeDifference first second then
          (1 : ℝ) / prime
        else 0 := by
  by_cases hCoprime : wModulus.Coprime prime
  · rw [coprimeShiftedPairCollisionPrimeWeight, if_pos hCoprime]
  · rw [coprimeShiftedPairCollisionPrimeWeight, if_neg hCoprime]
    exact mul_nonneg
      (normalizedAllocationLocalWeightConstant_nonnegative terms)
      (by split_ifs <;> positivity)

theorem coprimeShiftedPairCollisionEulerProduct_le
    {ambient : ℕ} (wModulus level terms : ℕ)
    (first second : ZMod ambient) :
    coprimeShiftedPairCollisionEulerProduct
        wModulus level terms first second ≤
      shiftedPairCollisionEulerProduct level terms first second := by
  unfold coprimeShiftedPairCollisionEulerProduct
    shiftedPairCollisionEulerProduct
  apply Finset.prod_le_prod₀
  · intro prime hPrime
    exact add_nonneg (by norm_num)
      (coprimeShiftedPairCollisionPrimeWeight_nonnegative
        wModulus terms prime first second)
  · intro prime hPrime
    simpa only [add_comm] using add_le_add_left
      (coprimeShiftedPairCollisionPrimeWeight_le
        wModulus terms prime first second) 1

theorem one_add_coprimeShiftedAllocationPrimeDecayWeight_le_separated
    {ambient terms wModulus prime : ℕ}
    (shifts : Fin terms → ZMod ambient) :
    1 + coprimeShiftedAllocationPrimeDecayWeight
        wModulus prime shifts ≤
      (1 + coprimeAllocationPrimeDecayWeight
        wModulus terms prime) *
      ∏ pair ∈ distinctFormPairs terms,
        (1 + coprimeShiftedPairCollisionPrimeWeight
          wModulus terms prime (shifts pair.1) (shifts pair.2)) := by
  by_cases hCoprime : wModulus.Coprime prime
  · simpa only [coprimeShiftedAllocationPrimeDecayWeight,
      coprimeShiftedPairCollisionPrimeWeight,
      coprimeAllocationPrimeDecayWeight, allocationPrimeDecayWeight,
      if_pos hCoprime] using
        one_add_shiftedAllocationPrimeDecayWeight_le_separated
          (prime := prime) shifts
  · simp only [coprimeShiftedAllocationPrimeDecayWeight,
      coprimeShiftedPairCollisionPrimeWeight,
      coprimeAllocationPrimeDecayWeight, if_neg hCoprime,
      add_zero, Finset.prod_const_one, mul_one, le_refl]

theorem coprimeShifted_decayEulerProduct_le_generic_mul_pairProducts
    {ambient terms : ℕ} (wModulus level : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    (∏ prime ∈ assignmentPrimeRange level terms,
        (1 + coprimeShiftedAllocationPrimeDecayWeight
          wModulus prime shifts)) ≤
      (∏ prime ∈ assignmentPrimeRange level terms,
        (1 + coprimeAllocationPrimeDecayWeight
          wModulus terms prime)) *
        ∏ pair ∈ distinctFormPairs terms,
          coprimeShiftedPairCollisionEulerProduct
            wModulus level terms (shifts pair.1) (shifts pair.2) := by
  calc
    (∏ prime ∈ assignmentPrimeRange level terms,
        (1 + coprimeShiftedAllocationPrimeDecayWeight
          wModulus prime shifts)) ≤
      ∏ prime ∈ assignmentPrimeRange level terms,
        ((1 + coprimeAllocationPrimeDecayWeight
            wModulus terms prime) *
          ∏ pair ∈ distinctFormPairs terms,
            (1 + coprimeShiftedPairCollisionPrimeWeight
              wModulus terms prime
                (shifts pair.1) (shifts pair.2))) := by
      apply Finset.prod_le_prod₀
      · intro prime hPrime
        exact add_nonneg (by norm_num)
          (coprimeShiftedAllocationPrimeDecayWeight_nonnegative
            wModulus prime shifts)
      · intro prime hPrime
        exact one_add_coprimeShiftedAllocationPrimeDecayWeight_le_separated
          (wModulus := wModulus) shifts
    _ = (∏ prime ∈ assignmentPrimeRange level terms,
          (1 + coprimeAllocationPrimeDecayWeight
            wModulus terms prime)) *
        ∏ prime ∈ assignmentPrimeRange level terms,
          ∏ pair ∈ distinctFormPairs terms,
            (1 + coprimeShiftedPairCollisionPrimeWeight
              wModulus terms prime
                (shifts pair.1) (shifts pair.2)) := by
      rw [Finset.prod_mul_distrib]
    _ = _ := by
      unfold coprimeShiftedPairCollisionEulerProduct
      rw [Finset.prod_comm]

theorem coprimeShifted_decayEulerProduct_sub_one_le_generic_mul_pairProducts_sub_one
    {ambient terms : ℕ} (wModulus level : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    (∏ prime ∈ assignmentPrimeRange level terms,
        (1 + coprimeShiftedAllocationPrimeDecayWeight
          wModulus prime shifts)) - 1 ≤
      (∏ prime ∈ assignmentPrimeRange level terms,
        (1 + coprimeAllocationPrimeDecayWeight
          wModulus terms prime)) *
        (∏ pair ∈ distinctFormPairs terms,
          coprimeShiftedPairCollisionEulerProduct
            wModulus level terms (shifts pair.1) (shifts pair.2)) - 1 := by
  exact sub_le_sub_right
    (coprimeShifted_decayEulerProduct_le_generic_mul_pairProducts
      wModulus level shifts) 1

end Submission.SieveShiftedCoprimeEulerSeparation
