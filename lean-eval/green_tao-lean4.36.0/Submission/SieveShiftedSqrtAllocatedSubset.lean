import Submission.SieveShiftedSqrtPairEnvelope

open scoped BigOperators

namespace Submission.SieveShiftedSqrtAllocatedSubset

open Finset
open Submission.SieveShiftedRefinedDecomposition
open Submission.SieveShiftedRefinedSubsetExpansion
open Submission.SieveShiftedSqrtPairEnvelope

noncomputable def shiftedSqrtPairAllocatedSubsetFactor
    {ambient terms : ℕ} (support subset : Finset ℕ)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) : ℝ :=
  ((∏ prime ∈ subset, shiftedPrimeCollisionSqrtDecay prime) *
      ∏ prime ∈ subset, shiftedPrimeSqrtPairCollisionEnvelope prime shifts) *
    ∏ prime ∈ support \ subset,
      shiftedPrimeGenericBaseline prime assignment

lemma shiftedSqrtPairAllocatedSubsetFactor_nonnegative
    {ambient terms : ℕ} (support subset : Finset ℕ)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    0 ≤ shiftedSqrtPairAllocatedSubsetFactor support subset shifts assignment := by
  unfold shiftedSqrtPairAllocatedSubsetFactor
  exact mul_nonneg
    (mul_nonneg
      (Finset.prod_nonneg fun prime hPrime =>
        shiftedPrimeCollisionSqrtDecay_nonnegative prime)
      (Finset.prod_nonneg fun prime hPrime =>
        shiftedPrimeSqrtPairCollisionEnvelope_nonnegative prime shifts))
    (Finset.prod_nonneg fun prime hPrime =>
      shiftedPrimeGenericBaseline_nonnegative assignment)

theorem shifted_collisionBonus_product_le_sqrtDecay_mul_pairEnvelopeProducts
    {ambient terms : ℕ} (subset : Finset ℕ)
    (hPrimes : ∀ prime ∈ subset, prime.Prime)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    (∏ prime ∈ subset, shiftedPrimeCollisionBonus prime shifts assignment) ≤
      (∏ prime ∈ subset, shiftedPrimeCollisionSqrtDecay prime) *
        ∏ prime ∈ subset, shiftedPrimeSqrtPairCollisionEnvelope prime shifts := by
  calc
    (∏ prime ∈ subset, shiftedPrimeCollisionBonus prime shifts assignment) ≤
        ∏ prime ∈ subset,
          (shiftedPrimeCollisionSqrtDecay prime *
            shiftedPrimeSqrtPairCollisionEnvelope prime shifts) := by
      apply Finset.prod_le_prod₀
      · intro prime hPrime
        exact shiftedPrimeCollisionBonus_nonnegative shifts assignment
      · intro prime hPrime
        exact shiftedPrimeCollisionBonus_le_sqrtDecay_mul_pairEnvelope
          (hPrimes prime hPrime) shifts assignment
    _ = (∏ prime ∈ subset, shiftedPrimeCollisionSqrtDecay prime) *
          ∏ prime ∈ subset, shiftedPrimeSqrtPairCollisionEnvelope prime shifts := by
      rw [Finset.prod_mul_distrib]

theorem shiftedCollisionSubsetFactor_le_sqrtPairAllocated
    {ambient terms : ℕ} (support subset : Finset ℕ)
    (hPrimes : ∀ prime ∈ subset, prime.Prime)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    shiftedCollisionSubsetFactor support subset shifts assignment ≤
      shiftedSqrtPairAllocatedSubsetFactor support subset shifts assignment := by
  unfold shiftedCollisionSubsetFactor shiftedSqrtPairAllocatedSubsetFactor
  apply mul_le_mul_of_nonneg_right
    (shifted_collisionBonus_product_le_sqrtDecay_mul_pairEnvelopeProducts
      subset hPrimes shifts assignment)
  exact Finset.prod_nonneg fun prime hPrime =>
    shiftedPrimeGenericBaseline_nonnegative assignment

end Submission.SieveShiftedSqrtAllocatedSubset
