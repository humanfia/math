import Submission.SieveShiftedRefinedDecomposition

open scoped BigOperators

namespace Submission.SieveShiftedRefinedSubsetExpansion

open Finset
open Submission.SieveShiftedRefinedDecomposition
open Submission.SieveShiftedRefinedMajorant

noncomputable def shiftedCollisionSubsetFactor
    {ambient terms : ℕ} (support subset : Finset ℕ)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) : ℝ :=
  (∏ prime ∈ subset,
      shiftedPrimeCollisionBonus prime shifts assignment) *
    ∏ prime ∈ support \ subset,
      shiftedPrimeGenericBaseline prime assignment

lemma shiftedCollisionSubsetFactor_nonnegative
    {ambient terms : ℕ} (support subset : Finset ℕ)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    0 ≤ shiftedCollisionSubsetFactor support subset shifts assignment := by
  unfold shiftedCollisionSubsetFactor
  exact mul_nonneg
    (Finset.prod_nonneg fun prime hPrime =>
      shiftedPrimeCollisionBonus_nonnegative shifts assignment)
    (Finset.prod_nonneg fun prime hPrime =>
      shiftedPrimeGenericBaseline_nonnegative assignment)

theorem shifted_generic_add_collision_product_eq_subsetSum
    {ambient terms : ℕ} (support : Finset ℕ)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    (∏ prime ∈ support,
        (shiftedPrimeGenericBaseline prime assignment +
          shiftedPrimeCollisionBonus prime shifts assignment)) =
      ∑ subset ∈ support.powerset,
        shiftedCollisionSubsetFactor support subset shifts assignment := by
  unfold shiftedCollisionSubsetFactor
  calc
    (∏ prime ∈ support,
        (shiftedPrimeGenericBaseline prime assignment +
          shiftedPrimeCollisionBonus prime shifts assignment)) =
        ∏ prime ∈ support,
          (shiftedPrimeCollisionBonus prime shifts assignment +
            shiftedPrimeGenericBaseline prime assignment) := by
      apply Finset.prod_congr rfl
      intro prime hPrime
      rw [add_comm]
    _ = ∑ subset ∈ support.powerset,
          (∏ prime ∈ subset,
            shiftedPrimeCollisionBonus prime shifts assignment) *
          ∏ prime ∈ support \ subset,
            shiftedPrimeGenericBaseline prime assignment := by
      exact Finset.prod_add _ _ support

theorem shifted_refinedMajorant_product_le_subsetSum
    {ambient terms : ℕ} (support : Finset ℕ)
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    (∏ prime ∈ support,
        shiftedPrimeRefinedMajorant prime shifts assignment) ≤
      ∑ subset ∈ support.powerset,
        shiftedCollisionSubsetFactor support subset shifts assignment := by
  calc
    (∏ prime ∈ support,
        shiftedPrimeRefinedMajorant prime shifts assignment) ≤
        ∏ prime ∈ support,
          (shiftedPrimeGenericBaseline prime assignment +
            shiftedPrimeCollisionBonus prime shifts assignment) := by
      apply Finset.prod_le_prod₀
      · intro prime hPrime
        exact shiftedPrimeRefinedMajorant_nonnegative shifts assignment
      · intro prime hPrime
        exact shiftedPrimeRefinedMajorant_le_generic_add_collision shifts assignment
    _ = ∑ subset ∈ support.powerset,
          shiftedCollisionSubsetFactor support subset shifts assignment :=
      shifted_generic_add_collision_product_eq_subsetSum support shifts assignment

theorem shifted_refinedMajorant_erase_product_le_subsetSum
    {ambient terms prime : ℕ} (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    (∏ other ∈ (Submission.SieveExpansion.assignmentLcm assignment).primeFactors.erase prime,
        shiftedPrimeRefinedMajorant other shifts assignment) ≤
      ∑ subset ∈ ((Submission.SieveExpansion.assignmentLcm assignment).primeFactors.erase
          prime).powerset,
        shiftedCollisionSubsetFactor
          ((Submission.SieveExpansion.assignmentLcm assignment).primeFactors.erase prime)
          subset shifts assignment := by
  exact shifted_refinedMajorant_product_le_subsetSum _ shifts assignment

end Submission.SieveShiftedRefinedSubsetExpansion
