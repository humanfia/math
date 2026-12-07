import Submission.SieveShiftedPairCollisionBonus

open scoped BigOperators

namespace Submission.SieveShiftedPairAllocatedSubset

open Finset
open Submission.SieveShiftedPairCollisionBonus
open Submission.SieveShiftedRefinedDecomposition
open Submission.SieveShiftedRefinedSubsetExpansion

noncomputable def shiftedPairAllocatedSubsetFactor
    {ambient terms : ℕ} (support subset : Finset ℕ)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) : ℝ :=
  (∏ prime ∈ subset, shiftedPrimePairCollisionEnvelope prime shifts) *
    ∏ prime ∈ support \ subset,
      shiftedPrimeGenericBaseline prime assignment

lemma shiftedPairAllocatedSubsetFactor_nonnegative
    {ambient terms : ℕ} (support subset : Finset ℕ)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    0 ≤ shiftedPairAllocatedSubsetFactor support subset shifts assignment := by
  unfold shiftedPairAllocatedSubsetFactor
  exact mul_nonneg
    (Finset.prod_nonneg fun prime hPrime =>
      shiftedPrimePairCollisionEnvelope_nonnegative prime shifts)
    (Finset.prod_nonneg fun prime hPrime =>
      shiftedPrimeGenericBaseline_nonnegative assignment)

theorem shifted_collisionBonus_product_le_pairEnvelopeProduct
    {ambient terms : ℕ} (subset : Finset ℕ)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    (∏ prime ∈ subset, shiftedPrimeCollisionBonus prime shifts assignment) ≤
      ∏ prime ∈ subset, shiftedPrimePairCollisionEnvelope prime shifts := by
  apply Finset.prod_le_prod₀
  · intro prime hPrime
    exact shiftedPrimeCollisionBonus_nonnegative shifts assignment
  · intro prime hPrime
    exact shiftedPrimeCollisionBonus_le_pairCollisionEnvelope shifts assignment

theorem shiftedCollisionSubsetFactor_le_pairAllocated
    {ambient terms : ℕ} (support subset : Finset ℕ)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    shiftedCollisionSubsetFactor support subset shifts assignment ≤
      shiftedPairAllocatedSubsetFactor support subset shifts assignment := by
  unfold shiftedCollisionSubsetFactor shiftedPairAllocatedSubsetFactor
  apply mul_le_mul_of_nonneg_right
    (shifted_collisionBonus_product_le_pairEnvelopeProduct subset shifts assignment)
  exact Finset.prod_nonneg fun prime hPrime =>
    shiftedPrimeGenericBaseline_nonnegative assignment

end Submission.SieveShiftedPairAllocatedSubset
