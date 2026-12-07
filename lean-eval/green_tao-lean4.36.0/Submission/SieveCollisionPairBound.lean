import Submission.SieveCollisionInteractionBound

noncomputable section

open scoped BigOperators

namespace Submission.SieveCollisionPairBound

open Finset
open Submission.SieveCollisionDensityBound
open Submission.SieveCollisionInteractionBound
open Submission.SieveEulerLocalProduct
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveLocalPrime

def distinctFormPairs (forms : ℕ) : Finset (Fin forms × Fin forms) :=
  (Finset.univ ×ˢ Finset.univ).filter fun pair => pair.1 ≠ pair.2

def pairSharedPrimeSupport {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) (pair : Fin forms × Fin forms) : Finset ℕ :=
  (assignmentLcm assignment).primeFactors.filter fun prime =>
    pair.1 ∈ primeSelectedIndices prime assignment ∧
      pair.2 ∈ primeSelectedIndices prime assignment

noncomputable def collisionPrimeWeight {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) (prime : ℕ) : ℝ :=
  (2 * ((1 : ℝ) / prime) ^ 2) *
    ∏ other ∈ (assignmentLcm assignment).primeFactors.erase prime,
      primeLocalCardinalityBound other assignment

lemma collisionPrimeWeight_nonnegative {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) (prime : ℕ) :
    0 ≤ collisionPrimeWeight assignment prime := by
  unfold collisionPrimeWeight
  apply mul_nonneg
  · positivity
  · exact prod_nonneg fun other hOther =>
      primeLocalCardinalityBound_nonnegative assignment

noncomputable def pairwiseCollisionPrimeExpansion {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) : ℝ :=
  ∑ prime ∈ (assignmentLcm assignment).primeFactors,
    ∑ pair ∈ distinctFormPairs forms,
      if pair.1 ∈ primeSelectedIndices prime assignment ∧
          pair.2 ∈ primeSelectedIndices prime assignment then
        collisionPrimeWeight assignment prime
      else
        0

lemma pairwiseCollisionPrimeExpansion_nonnegative {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) :
    0 ≤ pairwiseCollisionPrimeExpansion assignment := by
  unfold pairwiseCollisionPrimeExpansion
  apply sum_nonneg
  intro prime hPrime
  apply sum_nonneg
  intro pair hPair
  split_ifs
  · exact collisionPrimeWeight_nonnegative assignment prime
  · exact le_rfl

theorem collisionPrimeSum_le_pairwiseExpansion {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) :
    (∑ prime ∈ collisionPrimeSupport assignment,
        collisionPrimeWeight assignment prime) ≤
      pairwiseCollisionPrimeExpansion assignment := by
  unfold collisionPrimeSupport pairwiseCollisionPrimeExpansion
  rw [sum_filter]
  apply sum_le_sum
  intro prime hPrime
  by_cases hCollision : 2 ≤ (primeSelectedIndices prime assignment).card
  · rw [if_pos hCollision]
    obtain ⟨first, hFirst, second, hSecond, hDifferent⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (primeSelectedIndices prime assignment).card)
    have hPair : (first, second) ∈ distinctFormPairs forms := by
      simp [distinctFormPairs, hDifferent]
    apply le_trans _ (Finset.single_le_sum
      (fun pair hPair => by
        split_ifs
        · exact collisionPrimeWeight_nonnegative assignment prime
        · exact le_rfl)
      hPair)
    rw [if_pos ⟨hFirst, hSecond⟩]
  · rw [if_neg hCollision]
    exact sum_nonneg fun pair hPair => by
      split_ifs
      · exact collisionPrimeWeight_nonnegative assignment prime
      · exact le_rfl

theorem pairwiseCollisionPrimeExpansion_eq_sharedPrimeSums {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) :
    pairwiseCollisionPrimeExpansion assignment =
      ∑ pair ∈ distinctFormPairs forms,
        ∑ prime ∈ pairSharedPrimeSupport assignment pair,
          collisionPrimeWeight assignment prime := by
  unfold pairwiseCollisionPrimeExpansion pairSharedPrimeSupport
  simp_rw [sum_filter]
  rw [sum_comm]

noncomputable def signedAssignmentPairCollisionBound
    (level forms wModulus : ℕ) : ℝ :=
  ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
    |assignmentCoefficient level assignment| *
      pairwiseCollisionPrimeExpansion assignment

lemma signedAssignmentPairCollisionBound_nonnegative
    (level forms wModulus : ℕ) :
    0 ≤ signedAssignmentPairCollisionBound level forms wModulus := by
  unfold signedAssignmentPairCollisionBound
  exact sum_nonneg fun assignment hAssignment =>
    mul_nonneg (abs_nonneg _) (pairwiseCollisionPrimeExpansion_nonnegative assignment)

theorem signedAssignmentCollisionPrimeBound_le_pairBound
    (level forms wModulus : ℕ) :
    signedAssignmentCollisionPrimeBound level forms wModulus ≤
      signedAssignmentPairCollisionBound level forms wModulus := by
  unfold signedAssignmentCollisionPrimeBound signedAssignmentPairCollisionBound
  apply sum_le_sum
  intro assignment hAssignment
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [collisionPrimeWeight] using
    collisionPrimeSum_le_pairwiseExpansion assignment

end Submission.SieveCollisionPairBound
