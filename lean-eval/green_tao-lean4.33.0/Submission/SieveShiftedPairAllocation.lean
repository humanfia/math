import Submission.SieveCollisionPairBound
import Submission.SieveShiftedAssignmentSum

open scoped BigOperators

namespace Submission.SieveShiftedPairAllocation

open Finset
open Submission.SieveCollisionDensityBound
open Submission.SieveCollisionPairBound
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveLocalPrime
open Submission.SieveShiftedAssignmentSum
open Submission.SieveShiftedFamilyLocal
open Submission.SieveShiftedLocalBound
open Submission.SieveShiftedPrimeProduct

noncomputable def shiftedGenericCollisionPrimeWeight {terms : ℕ}
    (assignment : Fin terms → ℕ × ℕ) (prime : ℕ) : ℝ :=
  (2 * ((1 : ℝ) / prime) ^ 2) *
    ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
      shiftedPrimeLocalMajorant other assignment

noncomputable def shiftedExceptionalCollisionPrimeWeight {terms : ℕ}
    (assignment : Fin terms → ℕ × ℕ) (prime : ℕ) : ℝ :=
  (2 * ((1 : ℝ) / prime)) *
    ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
      shiftedPrimeLocalMajorant other assignment

lemma shiftedGenericCollisionPrimeWeight_nonnegative {terms : ℕ}
    (assignment : Fin terms → ℕ × ℕ) (prime : ℕ) :
    0 ≤ shiftedGenericCollisionPrimeWeight assignment prime := by
  unfold shiftedGenericCollisionPrimeWeight
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun other hOther =>
    shiftedPrimeLocalMajorant_nonnegative assignment)

lemma shiftedExceptionalCollisionPrimeWeight_nonnegative {terms : ℕ}
    (assignment : Fin terms → ℕ × ℕ) (prime : ℕ) :
    0 ≤ shiftedExceptionalCollisionPrimeWeight assignment prime := by
  unfold shiftedExceptionalCollisionPrimeWeight
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun other hOther =>
    shiftedPrimeLocalMajorant_nonnegative assignment)

noncomputable def shiftedExceptionalCollisionTerm {ambient terms : ℕ}
    (prime : ℕ) (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) : ℝ := by
  classical
  exact if SelectedShiftCollisionAtPrime prime shifts assignment then
    shiftedExceptionalCollisionPrimeWeight assignment prime
  else 0

noncomputable def shiftedPairPrimeSupport {ambient terms : ℕ}
    (shifts : Fin terms → ZMod ambient) (assignment : Fin terms → ℕ × ℕ)
    (pair : Fin terms × Fin terms) : Finset ℕ :=
  (assignmentLcm assignment).primeFactors.filter fun prime =>
    pair.1 ∈ primeSelectedIndices prime assignment ∧
      pair.2 ∈ primeSelectedIndices prime assignment ∧
        ((shifts pair.1).val : ZMod prime) = (shifts pair.2).val

noncomputable def shiftedPairwiseExceptionalExpansion {ambient terms : ℕ}
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) : ℝ := by
  classical
  exact ∑ prime ∈ (assignmentLcm assignment).primeFactors,
    ∑ pair ∈ distinctFormPairs terms,
      if pair.1 ∈ primeSelectedIndices prime assignment ∧
          pair.2 ∈ primeSelectedIndices prime assignment ∧
          ((shifts pair.1).val : ZMod prime) = (shifts pair.2).val then
        shiftedExceptionalCollisionPrimeWeight assignment prime
      else 0

lemma shiftedPairwiseExceptionalExpansion_nonnegative {ambient terms : ℕ}
    (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    0 ≤ shiftedPairwiseExceptionalExpansion shifts assignment := by
  classical
  unfold shiftedPairwiseExceptionalExpansion
  apply Finset.sum_nonneg
  intro prime hPrime
  apply Finset.sum_nonneg
  intro pair hPair
  split_ifs
  · exact shiftedExceptionalCollisionPrimeWeight_nonnegative assignment prime
  · exact le_rfl

theorem shiftedCollisionPrimeSum_eq_generic_add_exceptional
    {ambient terms : ℕ} (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    (∑ prime ∈ collisionPrimeSupport assignment,
        shiftedPrimeLocalInteractionBound prime shifts assignment *
          ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
            shiftedPrimeLocalMajorant other assignment) =
      (∑ prime ∈ collisionPrimeSupport assignment,
        shiftedGenericCollisionPrimeWeight assignment prime) +
      ∑ prime ∈ collisionPrimeSupport assignment,
        shiftedExceptionalCollisionTerm prime shifts assignment := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro prime hPrime
  unfold shiftedPrimeLocalInteractionBound shiftedGenericCollisionPrimeWeight
    shiftedExceptionalCollisionTerm shiftedExceptionalCollisionPrimeWeight
  by_cases hCollision : SelectedShiftCollisionAtPrime prime shifts assignment
  · rw [if_pos hCollision, if_pos hCollision]
    ring
  · rw [if_neg hCollision, if_neg hCollision, add_zero]
    ring

theorem shiftedExceptionalCollisionSum_le_pairwiseExpansion
    {ambient terms : ℕ} (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    (∑ prime ∈ collisionPrimeSupport assignment,
        shiftedExceptionalCollisionTerm prime shifts assignment) ≤
      shiftedPairwiseExceptionalExpansion shifts assignment := by
  classical
  unfold collisionPrimeSupport shiftedPairwiseExceptionalExpansion
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro prime hPrimeFactor
  by_cases hTwo : 2 ≤ (primeSelectedIndices prime assignment).card
  · rw [if_pos hTwo]
    unfold shiftedExceptionalCollisionTerm
    by_cases hCollision : SelectedShiftCollisionAtPrime prime shifts assignment
    · rw [if_pos hCollision]
      obtain ⟨first, hFirst, second, hSecond, hNe, hShift⟩ := hCollision
      have hPair : (first, second) ∈ distinctFormPairs terms := by
        simp [distinctFormPairs, hNe]
      apply le_trans _ (Finset.single_le_sum
        (fun pair hPair => by
          split_ifs
          · exact shiftedExceptionalCollisionPrimeWeight_nonnegative assignment prime
          · exact le_rfl)
        hPair)
      rw [if_pos ⟨hFirst, hSecond, hShift⟩]
    · rw [if_neg hCollision]
      exact Finset.sum_nonneg fun pair hPair => by
        split_ifs
        · exact shiftedExceptionalCollisionPrimeWeight_nonnegative assignment prime
        · exact le_rfl
  · rw [if_neg hTwo]
    exact Finset.sum_nonneg fun pair hPair => by
      split_ifs
      · exact shiftedExceptionalCollisionPrimeWeight_nonnegative assignment prime
      · exact le_rfl

theorem shiftedPairwiseExceptionalExpansion_eq_pairSums
    {ambient terms : ℕ} (shifts : Fin terms → ZMod ambient)
    (assignment : Fin terms → ℕ × ℕ) :
    shiftedPairwiseExceptionalExpansion shifts assignment =
      ∑ pair ∈ distinctFormPairs terms,
        ∑ prime ∈ shiftedPairPrimeSupport shifts assignment pair,
          shiftedExceptionalCollisionPrimeWeight assignment prime := by
  classical
  unfold shiftedPairwiseExceptionalExpansion shiftedPairPrimeSupport
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]

noncomputable def shiftedSignedGenericCollisionBound
    (level terms wModulus : ℕ) : ℝ :=
  ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level terms wModulus,
    |assignmentCoefficient level assignment| *
      ∑ prime ∈ collisionPrimeSupport assignment,
        shiftedGenericCollisionPrimeWeight assignment prime

noncomputable def shiftedSignedPairExceptionalBound
    {ambient terms : ℕ} (level wModulus : ℕ)
    (shifts : Fin terms → ZMod ambient) : ℝ :=
  ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level terms wModulus,
    |assignmentCoefficient level assignment| *
      shiftedPairwiseExceptionalExpansion shifts assignment

theorem shiftedSignedAssignmentInteractionBound_le_generic_add_pair
    {ambient terms : ℕ} (level wModulus : ℕ)
    (shifts : Fin terms → ZMod ambient) :
    shiftedSignedAssignmentInteractionBound level wModulus shifts ≤
      shiftedSignedGenericCollisionBound level terms wModulus +
        shiftedSignedPairExceptionalBound level wModulus shifts := by
  unfold shiftedSignedAssignmentInteractionBound shiftedSignedGenericCollisionBound
    shiftedSignedPairExceptionalBound
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro assignment hAssignment
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [shiftedCollisionPrimeSum_eq_generic_add_exceptional]
  exact add_le_add_right
    (shiftedExceptionalCollisionSum_le_pairwiseExpansion shifts assignment) _

end Submission.SieveShiftedPairAllocation
