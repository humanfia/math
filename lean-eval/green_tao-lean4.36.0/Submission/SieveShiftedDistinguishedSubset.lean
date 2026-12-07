import Submission.SieveShiftedRefinedSubsetExpansion

open scoped BigOperators

namespace Submission.SieveShiftedDistinguishedSubset

open Finset
open Submission.SieveCollisionDensityBound
open Submission.SieveExpansion
open Submission.SieveLocalPrime
open Submission.SieveShiftedLocalBound
open Submission.SieveShiftedRefinedDecomposition
open Submission.SieveShiftedRefinedMajorant
open Submission.SieveShiftedRefinedSubsetExpansion

noncomputable def shiftedDistinguishedGenericSubsetFactor
    {ambient terms : ℕ} (support : Finset ℕ) (prime : ℕ) (subset : Finset ℕ)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) : ℝ :=
  (2 * shiftedPrimeGenericBaseline prime assignment) *
    shiftedCollisionSubsetFactor (support.erase prime) subset shifts assignment

noncomputable def shiftedDistinguishedCollisionSubsetFactor
    {ambient terms : ℕ} (support : Finset ℕ) (prime : ℕ) (subset : Finset ℕ)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) : ℝ :=
  (2 * shiftedPrimeCollisionBonus prime shifts assignment) *
    shiftedCollisionSubsetFactor (support.erase prime) subset shifts assignment

lemma shiftedDistinguishedGenericSubsetFactor_nonnegative
    {ambient terms : ℕ} (support : Finset ℕ) (prime : ℕ) (subset : Finset ℕ)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    0 ≤ shiftedDistinguishedGenericSubsetFactor support prime subset shifts assignment := by
  unfold shiftedDistinguishedGenericSubsetFactor
  exact mul_nonneg
    (mul_nonneg (by norm_num) (shiftedPrimeGenericBaseline_nonnegative assignment))
    (shiftedCollisionSubsetFactor_nonnegative _ _ shifts assignment)

lemma shiftedDistinguishedCollisionSubsetFactor_nonnegative
    {ambient terms : ℕ} (support : Finset ℕ) (prime : ℕ) (subset : Finset ℕ)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    0 ≤ shiftedDistinguishedCollisionSubsetFactor support prime subset shifts assignment := by
  unfold shiftedDistinguishedCollisionSubsetFactor
  exact mul_nonneg
    (mul_nonneg (by norm_num) (shiftedPrimeCollisionBonus_nonnegative shifts assignment))
    (shiftedCollisionSubsetFactor_nonnegative _ _ shifts assignment)

theorem shifted_interaction_mul_refinedProduct_le_distinguishedSubsetSum
    {ambient terms prime : ℕ} (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ)
    (hPrime : prime ∈ collisionPrimeSupport assignment) :
    shiftedPrimeLocalInteractionBound prime shifts assignment *
        (∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
          shiftedPrimeRefinedMajorant other shifts assignment) ≤
      ∑ subset ∈ ((assignmentLcm assignment).primeFactors.erase prime).powerset,
        (shiftedDistinguishedGenericSubsetFactor
            (assignmentLcm assignment).primeFactors prime subset shifts assignment +
          shiftedDistinguishedCollisionSubsetFactor
            (assignmentLcm assignment).primeFactors prime subset shifts assignment) := by
  have hTwo : 2 ≤ (primeSelectedIndices prime assignment).card :=
    (Finset.mem_filter.mp hPrime).2
  calc
    shiftedPrimeLocalInteractionBound prime shifts assignment *
        (∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
          shiftedPrimeRefinedMajorant other shifts assignment) ≤
        shiftedPrimeLocalInteractionBound prime shifts assignment *
          ∑ subset ∈ ((assignmentLcm assignment).primeFactors.erase prime).powerset,
            shiftedCollisionSubsetFactor
              ((assignmentLcm assignment).primeFactors.erase prime)
              subset shifts assignment := by
      apply mul_le_mul_of_nonneg_left
        (shifted_refinedMajorant_erase_product_le_subsetSum shifts assignment)
      exact shiftedPrimeLocalInteractionBound_nonnegative shifts assignment
    _ = ∑ subset ∈ ((assignmentLcm assignment).primeFactors.erase prime).powerset,
          (shiftedDistinguishedGenericSubsetFactor
              (assignmentLcm assignment).primeFactors prime subset shifts assignment +
            shiftedDistinguishedCollisionSubsetFactor
              (assignmentLcm assignment).primeFactors prime subset shifts assignment) := by
      rw [shiftedPrimeLocalInteractionBound_eq_generic_add_collision
        shifts assignment hTwo, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro subset hSubset
      unfold shiftedDistinguishedGenericSubsetFactor
        shiftedDistinguishedCollisionSubsetFactor
      ring

end Submission.SieveShiftedDistinguishedSubset
