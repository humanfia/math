import Submission.SieveCollisionPairBound

noncomputable section

open scoped BigOperators

namespace Submission.SieveCollisionComponentBound

open Finset
open Submission.SieveCollisionInteractionBound
open Submission.SieveCollisionPairBound
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveLocalPrime

def assignmentComponent {forms : ℕ} (assignment : Fin forms → ℕ × ℕ)
    (index : Fin forms) (side : Bool) : ℕ :=
  bif side then (assignment index).2 else (assignment index).1

def componentChoices : Finset (Bool × Bool) :=
  Finset.univ ×ˢ Finset.univ

lemma mem_primeSelectedIndices_iff_exists_component
    {forms prime : ℕ} {assignment : Fin forms → ℕ × ℕ} {index : Fin forms} :
    index ∈ primeSelectedIndices prime assignment ↔
      ∃ side : Bool, prime ∣ assignmentComponent assignment index side := by
  rw [mem_primeSelectedIndices]
  constructor
  · rintro (hFirst | hSecond)
    · exact ⟨false, by simpa [assignmentComponent] using hFirst⟩
    · exact ⟨true, by simpa [assignmentComponent] using hSecond⟩
  · rintro ⟨side, hSide⟩
    cases side
    · exact Or.inl (by simpa [assignmentComponent] using hSide)
    · exact Or.inr (by simpa [assignmentComponent] using hSide)

def componentSharedPrimeSupport {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) (pair : Fin forms × Fin forms)
    (choice : Bool × Bool) : Finset ℕ :=
  (assignmentLcm assignment).primeFactors.filter fun prime =>
    prime ∣ assignmentComponent assignment pair.1 choice.1 ∧
      prime ∣ assignmentComponent assignment pair.2 choice.2

noncomputable def componentwisePairPrimeExpansion {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) (pair : Fin forms × Fin forms) : ℝ :=
  ∑ prime ∈ (assignmentLcm assignment).primeFactors,
    ∑ choice ∈ componentChoices,
      if prime ∣ assignmentComponent assignment pair.1 choice.1 ∧
          prime ∣ assignmentComponent assignment pair.2 choice.2 then
        collisionPrimeWeight assignment prime
      else
        0

lemma componentwisePairPrimeExpansion_nonnegative {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) (pair : Fin forms × Fin forms) :
    0 ≤ componentwisePairPrimeExpansion assignment pair := by
  unfold componentwisePairPrimeExpansion
  apply sum_nonneg
  intro prime hPrime
  apply sum_nonneg
  intro choice hChoice
  split_ifs
  · exact collisionPrimeWeight_nonnegative assignment prime
  · exact le_rfl

theorem pairSharedPrimeSum_le_componentwiseExpansion {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) (pair : Fin forms × Fin forms) :
    (∑ prime ∈ pairSharedPrimeSupport assignment pair,
        collisionPrimeWeight assignment prime) ≤
      componentwisePairPrimeExpansion assignment pair := by
  unfold pairSharedPrimeSupport componentwisePairPrimeExpansion
  rw [sum_filter]
  apply sum_le_sum
  intro prime hPrime
  by_cases hShared : pair.1 ∈ primeSelectedIndices prime assignment ∧
      pair.2 ∈ primeSelectedIndices prime assignment
  · rw [if_pos hShared]
    obtain ⟨firstSide, hFirstSide⟩ :=
      mem_primeSelectedIndices_iff_exists_component.mp hShared.1
    obtain ⟨secondSide, hSecondSide⟩ :=
      mem_primeSelectedIndices_iff_exists_component.mp hShared.2
    have hChoice : (firstSide, secondSide) ∈ componentChoices := by
      simp [componentChoices]
    apply le_trans _ (Finset.single_le_sum
      (fun choice hChoice => by
        split_ifs
        · exact collisionPrimeWeight_nonnegative assignment prime
        · exact le_rfl)
      hChoice)
    rw [if_pos ⟨hFirstSide, hSecondSide⟩]
  · rw [if_neg hShared]
    exact sum_nonneg fun choice hChoice => by
      split_ifs
      · exact collisionPrimeWeight_nonnegative assignment prime
      · exact le_rfl

theorem componentwisePairPrimeExpansion_eq_supportSums {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) (pair : Fin forms × Fin forms) :
    componentwisePairPrimeExpansion assignment pair =
      ∑ choice ∈ componentChoices,
        ∑ prime ∈ componentSharedPrimeSupport assignment pair choice,
          collisionPrimeWeight assignment prime := by
  unfold componentwisePairPrimeExpansion componentSharedPrimeSupport
  simp_rw [sum_filter]
  rw [sum_comm]

noncomputable def signedAssignmentComponentCollisionBound
    (level forms wModulus : ℕ) : ℝ :=
  ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
    |assignmentCoefficient level assignment| *
      ∑ pair ∈ distinctFormPairs forms,
        componentwisePairPrimeExpansion assignment pair

lemma signedAssignmentComponentCollisionBound_nonnegative
    (level forms wModulus : ℕ) :
    0 ≤ signedAssignmentComponentCollisionBound level forms wModulus := by
  unfold signedAssignmentComponentCollisionBound
  exact sum_nonneg fun assignment hAssignment =>
    mul_nonneg (abs_nonneg _) (sum_nonneg fun pair hPair =>
      componentwisePairPrimeExpansion_nonnegative assignment pair)

theorem signedAssignmentPairCollisionBound_le_componentBound
    (level forms wModulus : ℕ) :
    signedAssignmentPairCollisionBound level forms wModulus ≤
      signedAssignmentComponentCollisionBound level forms wModulus := by
  unfold signedAssignmentPairCollisionBound signedAssignmentComponentCollisionBound
  apply sum_le_sum
  intro assignment hAssignment
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [pairwiseCollisionPrimeExpansion_eq_sharedPrimeSums]
  exact sum_le_sum fun pair hPair =>
    pairSharedPrimeSum_le_componentwiseExpansion assignment pair

end Submission.SieveCollisionComponentBound
