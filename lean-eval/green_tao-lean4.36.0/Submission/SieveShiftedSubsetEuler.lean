import Submission.SieveShiftedChoiceDecay

open scoped BigOperators

namespace Submission.SieveShiftedSubsetEuler

open Finset
open Submission.SieveShiftedChoiceDecay
open Submission.SieveShiftedDistinguishedSubset
open Submission.SieveShiftedPairChoiceEnvelope
open Submission.SieveShiftedRefinedDecomposition
open Submission.SieveShiftedRefinedSubsetExpansion

noncomputable def shiftedChoiceDecayedEulerCoefficient
    {terms : ℕ} (support : Finset ℕ)
    (assignment : Fin terms → ℕ × ℕ) : ℝ :=
  ∏ prime ∈ support,
    (shiftedChoiceMultiplicitySqrtDecay terms prime +
      shiftedPrimeGenericBaseline prime assignment)

lemma shiftedChoiceDecayedEulerCoefficient_nonnegative
    {terms : ℕ} (support : Finset ℕ)
    (assignment : Fin terms → ℕ × ℕ) :
    0 ≤ shiftedChoiceDecayedEulerCoefficient support assignment := by
  unfold shiftedChoiceDecayedEulerCoefficient
  exact Finset.prod_nonneg fun prime hPrime =>
    add_nonneg (shiftedChoiceMultiplicitySqrtDecay_nonnegative terms prime)
      (shiftedPrimeGenericBaseline_nonnegative assignment)

lemma shiftedDistinguishedGenericSubsetFactor_eq_two_mul_collisionSubsetFactor
    {ambient terms : ℕ} (support : Finset ℕ) (prime : ℕ)
    (subset : Finset ℕ) (hPrime : prime ∈ support)
    (hSubset : subset ⊆ support.erase prime)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    shiftedDistinguishedGenericSubsetFactor support prime subset shifts assignment =
      2 * shiftedCollisionSubsetFactor support subset shifts assignment := by
  have hPrimeNotSubset : prime ∉ subset := by
    intro h
    exact (Finset.mem_erase.mp (hSubset h)).1 rfl
  have hDifference : support \ subset =
      insert prime (support.erase prime \ subset) := by
    ext other
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro h
      by_cases hEq : other = prime
      · exact Or.inl hEq
      · exact Or.inr ⟨⟨hEq, h.1⟩, h.2⟩
    · rintro (hEq | hRest)
      · subst other
        exact ⟨hPrime, hPrimeNotSubset⟩
      · exact ⟨hRest.1.2, hRest.2⟩
  have hPrimeNotRest : prime ∉ support.erase prime \ subset := by
    simp
  unfold shiftedDistinguishedGenericSubsetFactor shiftedCollisionSubsetFactor
  rw [hDifference, Finset.prod_insert hPrimeNotRest]
  ring

lemma shiftedDistinguishedCollisionSubsetFactor_eq_two_mul_insert
    {ambient terms : ℕ} (support : Finset ℕ) (prime : ℕ)
    (subset : Finset ℕ) (hSubset : subset ⊆ support.erase prime)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    shiftedDistinguishedCollisionSubsetFactor support prime subset shifts assignment =
      2 * shiftedCollisionSubsetFactor support (insert prime subset) shifts assignment := by
  have hPrimeNotSubset : prime ∉ subset := by
    intro h
    exact (Finset.mem_erase.mp (hSubset h)).1 rfl
  have hDifference : support \ insert prime subset =
      support.erase prime \ subset := by
    ext other
    simp only [Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]
    tauto
  unfold shiftedDistinguishedCollisionSubsetFactor shiftedCollisionSubsetFactor
  rw [Finset.prod_insert hPrimeNotSubset, hDifference]
  ring

theorem shifted_distinguishedSubsetSum_eq_two_mul_collisionSubsetSum
    {ambient terms : ℕ} (support : Finset ℕ) (prime : ℕ)
    (hPrime : prime ∈ support) (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    (∑ subset ∈ (support.erase prime).powerset,
        (shiftedDistinguishedGenericSubsetFactor
            support prime subset shifts assignment +
          shiftedDistinguishedCollisionSubsetFactor
            support prime subset shifts assignment)) =
      2 * ∑ subset ∈ support.powerset,
        shiftedCollisionSubsetFactor support subset shifts assignment := by
  rw [← Finset.insert_erase hPrime,
    Finset.sum_powerset_insert (Finset.notMem_erase prime support),
    Finset.erase_insert (Finset.notMem_erase prime support)]
  calc
    (∑ subset ∈ (support.erase prime).powerset,
        (shiftedDistinguishedGenericSubsetFactor
            (insert prime (support.erase prime)) prime subset shifts assignment +
          shiftedDistinguishedCollisionSubsetFactor
            (insert prime (support.erase prime)) prime subset shifts assignment)) =
        ∑ subset ∈ (support.erase prime).powerset,
          (2 * shiftedCollisionSubsetFactor
              (insert prime (support.erase prime)) subset shifts assignment +
            2 * shiftedCollisionSubsetFactor
              (insert prime (support.erase prime)) (insert prime subset)
                shifts assignment) := by
      apply Finset.sum_congr rfl
      intro subset hSubset
      have hSubsetRest := Finset.mem_powerset.mp hSubset
      have hSubsetInsert :
          subset ⊆ (insert prime (support.erase prime)).erase prime := by
        simpa [Finset.erase_insert (Finset.notMem_erase prime support)] using hSubsetRest
      rw [shiftedDistinguishedGenericSubsetFactor_eq_two_mul_collisionSubsetFactor
          _ _ _ (Finset.mem_insert_self _ _) hSubsetInsert,
        shiftedDistinguishedCollisionSubsetFactor_eq_two_mul_insert
          _ _ _ hSubsetInsert]
    _ = 2 *
        ((∑ subset ∈ (support.erase prime).powerset,
            shiftedCollisionSubsetFactor
              (insert prime (support.erase prime)) subset shifts assignment) +
          ∑ subset ∈ (support.erase prime).powerset,
            shiftedCollisionSubsetFactor
              (insert prime (support.erase prime)) (insert prime subset)
                shifts assignment) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring

theorem shiftedChoiceDecayedEulerCoefficient_eq_subsetSum
    {terms : ℕ} (support : Finset ℕ)
    (assignment : Fin terms → ℕ × ℕ) :
    shiftedChoiceDecayedEulerCoefficient support assignment =
      ∑ subset ∈ support.powerset,
        shiftedChoiceDecayedSubsetCoefficient support subset assignment := by
  unfold shiftedChoiceDecayedEulerCoefficient
    shiftedChoiceDecayedSubsetCoefficient
  exact Finset.prod_add
    (fun prime => shiftedChoiceMultiplicitySqrtDecay terms prime)
    (fun prime => shiftedPrimeGenericBaseline prime assignment) support

theorem shifted_collisionSubsetSum_le_choiceDecayedEuler
    {ambient terms : ℕ} (support : Finset ℕ)
    (hPrimes : ∀ prime ∈ support, prime.Prime)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    (∑ subset ∈ support.powerset,
        shiftedCollisionSubsetFactor support subset shifts assignment) ≤
      shiftedChoiceDecayedEulerCoefficient support assignment *
        shiftedSqrtPairDivisorEnvelopeProduct shifts := by
  calc
    (∑ subset ∈ support.powerset,
        shiftedCollisionSubsetFactor support subset shifts assignment) ≤
        ∑ subset ∈ support.powerset,
          shiftedChoiceDecayedSubsetCoefficient support subset assignment *
            shiftedSqrtPairDivisorEnvelopeProduct shifts := by
      apply Finset.sum_le_sum
      intro subset hSubset
      apply shiftedCollisionSubsetFactor_le_choiceDecay
      intro prime hPrime
      exact hPrimes prime (Finset.mem_powerset.mp hSubset hPrime)
    _ = (∑ subset ∈ support.powerset,
          shiftedChoiceDecayedSubsetCoefficient support subset assignment) *
        shiftedSqrtPairDivisorEnvelopeProduct shifts := by
      rw [Finset.sum_mul]
    _ = shiftedChoiceDecayedEulerCoefficient support assignment *
          shiftedSqrtPairDivisorEnvelopeProduct shifts := by
      rw [shiftedChoiceDecayedEulerCoefficient_eq_subsetSum]

theorem shifted_distinguishedSubsetSum_le_choiceDecayedEuler
    {ambient terms : ℕ} (support : Finset ℕ) (prime : ℕ)
    (hPrime : prime ∈ support) (hPrimes : ∀ other ∈ support, other.Prime)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    (∑ subset ∈ (support.erase prime).powerset,
        (shiftedDistinguishedGenericSubsetFactor
            support prime subset shifts assignment +
          shiftedDistinguishedCollisionSubsetFactor
            support prime subset shifts assignment)) ≤
      2 * (shiftedChoiceDecayedEulerCoefficient support assignment *
        shiftedSqrtPairDivisorEnvelopeProduct shifts) := by
  rw [shifted_distinguishedSubsetSum_eq_two_mul_collisionSubsetSum
    support prime hPrime shifts assignment]
  exact mul_le_mul_of_nonneg_left
    (shifted_collisionSubsetSum_le_choiceDecayedEuler
      support hPrimes shifts assignment) (by norm_num)

end Submission.SieveShiftedSubsetEuler
