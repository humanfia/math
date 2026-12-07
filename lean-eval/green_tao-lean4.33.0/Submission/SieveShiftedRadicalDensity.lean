import Submission.SieveShiftedPrimeOuterEnvelope

open scoped BigOperators

namespace Submission.SieveShiftedRadicalDensity

open Finset
open Submission.SieveCollisionSupport
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveShiftedPairAllocation
open Submission.SieveShiftedPrimeProduct

noncomputable def shiftedAssignmentRadicalDensity {terms : ℕ}
    (assignment : Fin terms → ℕ × ℕ) : ℝ :=
  ∏ prime ∈ (assignmentLcm assignment).primeFactors, (1 : ℝ) / prime

lemma shiftedPrimeLocalMajorant_eq_one_div_of_mem_primeFactors
    {level terms prime : ℕ} {assignment : Fin terms → ℕ × ℕ}
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms)
    (hPrime : prime ∈ (assignmentLcm assignment).primeFactors) :
    shiftedPrimeLocalMajorant prime assignment = (1 : ℝ) / prime := by
  unfold shiftedPrimeLocalMajorant
  rw [if_neg]
  exact Finset.card_ne_zero.mpr
    (selectedIndices_nonempty_of_primeFactor hAssignment ⟨prime, hPrime⟩)

lemma shiftedPrimeLocalMajorant_product_eq_radicalDensity
    {level terms : ℕ} {assignment : Fin terms → ℕ × ℕ}
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms) :
    (∏ prime ∈ (assignmentLcm assignment).primeFactors,
        shiftedPrimeLocalMajorant prime assignment) =
      shiftedAssignmentRadicalDensity assignment := by
  unfold shiftedAssignmentRadicalDensity
  apply Finset.prod_congr rfl
  intro prime hPrime
  exact shiftedPrimeLocalMajorant_eq_one_div_of_mem_primeFactors hAssignment hPrime

theorem shiftedExceptionalCollisionPrimeWeight_eq_two_mul_radicalDensity
    {level terms prime : ℕ} {assignment : Fin terms → ℕ × ℕ}
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level terms)
    (hPrime : prime ∈ (assignmentLcm assignment).primeFactors) :
    shiftedExceptionalCollisionPrimeWeight assignment prime =
      2 * shiftedAssignmentRadicalDensity assignment := by
  unfold shiftedExceptionalCollisionPrimeWeight
  rw [← shiftedPrimeLocalMajorant_product_eq_radicalDensity hAssignment]
  rw [← Finset.prod_erase_mul _ _ hPrime]
  rw [shiftedPrimeLocalMajorant_eq_one_div_of_mem_primeFactors hAssignment hPrime]
  ring

end Submission.SieveShiftedRadicalDensity
