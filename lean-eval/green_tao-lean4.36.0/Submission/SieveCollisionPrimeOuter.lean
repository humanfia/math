import Submission.SieveCollisionComponentBound

noncomputable section

open scoped BigOperators

namespace Submission.SieveCollisionPrimeOuter

open Finset
open Submission.SieveCollisionComponentBound
open Submission.SieveCollisionPairBound
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveIndependentMain

def collisionPrimeRange (level : ℕ) : Finset ℕ :=
  (Icc 2 level).filter Nat.Prime

lemma assignmentComponent_bounds
    {level forms : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (index : Fin forms) (side : Bool) :
    1 ≤ assignmentComponent assignment index side ∧
      assignmentComponent assignment index side ≤ level := by
  obtain ⟨hFirstOne, hFirstLevel, hSecondOne, hSecondLevel⟩ :=
    assignment_bounds (mem_squarefreeDivisorAssignments.mp hAssignment).1 index
  cases side
  · exact ⟨hFirstOne, hFirstLevel⟩
  · exact ⟨hSecondOne, hSecondLevel⟩

theorem componentSharedPrimeSupport_subset_range
    {level forms : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (pair : Fin forms × Fin forms) (choice : Bool × Bool) :
    componentSharedPrimeSupport assignment pair choice ⊆
      collisionPrimeRange level := by
  intro prime hPrime
  rw [componentSharedPrimeSupport, mem_filter] at hPrime
  have hPrimeValue := Nat.prime_of_mem_primeFactors hPrime.1
  have hBounds := assignmentComponent_bounds hAssignment pair.1 choice.1
  have hPrimeLevel : prime ≤ level :=
    le_trans (Nat.le_of_dvd (by omega) hPrime.2.1) hBounds.2
  simp [collisionPrimeRange, hPrimeValue.two_le, hPrimeLevel, hPrimeValue]

theorem componentSharedPrimeSum_eq_fixedRange
    {level forms : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (pair : Fin forms × Fin forms) (choice : Bool × Bool) :
    (∑ prime ∈ componentSharedPrimeSupport assignment pair choice,
        collisionPrimeWeight assignment prime) =
      ∑ prime ∈ collisionPrimeRange level,
        if prime ∈ componentSharedPrimeSupport assignment pair choice then
          collisionPrimeWeight assignment prime
        else
          0 := by
  rw [← sum_filter]
  apply sum_congr
  · apply Finset.Subset.antisymm
    · intro prime hPrime
      exact Finset.mem_filter.mpr
        ⟨componentSharedPrimeSupport_subset_range hAssignment pair choice hPrime, hPrime⟩
    · intro prime hPrime
      exact (Finset.mem_filter.mp hPrime).2
  · intro prime hPrime
    rfl

noncomputable def signedAssignmentPrimeOuterCollisionBound
    (level forms wModulus : ℕ) : ℝ :=
  ∑ pair ∈ distinctFormPairs forms,
    ∑ choice ∈ componentChoices,
      ∑ prime ∈ collisionPrimeRange level,
        ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
          |assignmentCoefficient level assignment| *
            if prime ∈ componentSharedPrimeSupport assignment pair choice then
              collisionPrimeWeight assignment prime
            else
              0

theorem signedAssignmentComponentCollisionBound_eq_primeOuter
    (level forms wModulus : ℕ) :
    signedAssignmentComponentCollisionBound level forms wModulus =
      signedAssignmentPrimeOuterCollisionBound level forms wModulus := by
  unfold signedAssignmentComponentCollisionBound
    signedAssignmentPrimeOuterCollisionBound
  calc
    (∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
        |assignmentCoefficient level assignment| *
          ∑ pair ∈ distinctFormPairs forms,
            componentwisePairPrimeExpansion assignment pair) =
        ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
          |assignmentCoefficient level assignment| *
            ∑ pair ∈ distinctFormPairs forms,
              ∑ choice ∈ componentChoices,
                ∑ prime ∈ collisionPrimeRange level,
                  if prime ∈ componentSharedPrimeSupport assignment pair choice then
                    collisionPrimeWeight assignment prime
                  else
                    0 := by
      apply sum_congr rfl
      intro assignment hAssignment
      apply congrArg (fun value : ℝ => |assignmentCoefficient level assignment| * value)
      apply sum_congr rfl
      intro pair hPair
      rw [componentwisePairPrimeExpansion_eq_supportSums]
      apply sum_congr rfl
      intro choice hChoice
      exact componentSharedPrimeSum_eq_fixedRange
        (mem_wCoprimeSquarefreeDivisorAssignments.mp hAssignment).1 pair choice
    _ = ∑ pair ∈ distinctFormPairs forms,
          ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
            |assignmentCoefficient level assignment| *
              ∑ choice ∈ componentChoices,
                ∑ prime ∈ collisionPrimeRange level,
                  if prime ∈ componentSharedPrimeSupport assignment pair choice then
                    collisionPrimeWeight assignment prime
                  else
                    0 := by
      simp_rw [mul_sum]
      rw [sum_comm]
    _ = ∑ pair ∈ distinctFormPairs forms,
          ∑ choice ∈ componentChoices,
            ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
              ∑ prime ∈ collisionPrimeRange level,
                |assignmentCoefficient level assignment| *
                  if prime ∈ componentSharedPrimeSupport assignment pair choice then
                    collisionPrimeWeight assignment prime
                  else
                    0 := by
      apply sum_congr rfl
      intro pair hPair
      simp_rw [mul_sum]
      rw [sum_comm]
    _ = ∑ pair ∈ distinctFormPairs forms,
          ∑ choice ∈ componentChoices,
            ∑ prime ∈ collisionPrimeRange level,
              ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
                |assignmentCoefficient level assignment| *
                  if prime ∈ componentSharedPrimeSupport assignment pair choice then
                    collisionPrimeWeight assignment prime
                  else
                    0 := by
      apply sum_congr rfl
      intro pair hPair
      apply sum_congr rfl
      intro choice hChoice
      rw [sum_comm]

end Submission.SieveCollisionPrimeOuter
