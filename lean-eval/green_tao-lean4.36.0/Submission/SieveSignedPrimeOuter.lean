import Submission.SieveCollisionPrimeOuter

noncomputable section

open scoped BigOperators

namespace Submission.SieveSignedPrimeOuter

open Finset
open Submission.LinearForms
open Submission.SieveCollisionDensityBound
open Submission.SieveCollisionSupport
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveLocal
open Submission.SieveSignedPattern

noncomputable def orderedMixedPrimeProduct
    {arity forms : ℕ} (wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ) (distinguished : ℕ) : ℝ :=
  (∏ prime ∈ (assignmentLcm assignment).primeFactors.filter (fun prime => prime < distinguished),
      assignmentPrimeLocalDensity wModulus residue family assignment prime) *
    ∏ prime ∈ (assignmentLcm assignment).primeFactors.filter
        (fun prime => distinguished < prime),
      assignmentPrimeIndependentDensity assignment prime

noncomputable def signedPrimeInteractionTerm
    {arity forms : ℕ} (wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ) (prime : ℕ) : ℝ :=
  (assignmentPrimeLocalDensity wModulus residue family assignment prime -
      assignmentPrimeIndependentDensity assignment prime) *
    orderedMixedPrimeProduct wModulus residue family assignment prime

theorem assignmentDensityDifference_eq_orderedPrimeSum
    {arity forms level wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hCoprime : AssignmentWCoprime wModulus assignment) :
    assignmentLocalDensity wModulus residue family assignment
          (mem_squarefreeDivisorAssignments.mp hAssignment).1 -
        independentAssignmentDensity wModulus assignment =
      ∑ prime ∈ (assignmentLcm assignment).primeFactors,
        signedPrimeInteractionTerm wModulus residue family assignment prime := by
  rw [assignmentLocalDensity_eq_primeProduct family assignment hAssignment,
    independentAssignmentDensity_eq_primeProduct hAssignment hCoprime]
  let actual := fun prime =>
    assignmentPrimeLocalDensity wModulus residue family assignment prime
  let independent := fun prime => assignmentPrimeIndependentDensity assignment prime
  have hLocal (prime : ℕ) :
      independent prime + (actual prime - independent prime) = actual prime := by
    ring
  have hExpansion := Finset.prod_add_ordered
    (assignmentLcm assignment).primeFactors independent
      (fun prime => actual prime - independent prime)
  simp_rw [hLocal] at hExpansion
  rw [hExpansion]
  unfold signedPrimeInteractionTerm orderedMixedPrimeProduct actual independent
  ring_nf

def assignmentPrimeRange (level forms : ℕ) : Finset ℕ :=
  (Icc 2 (level ^ (2 * forms))).filter Nat.Prime

theorem assignmentPrimeFactors_subset_range
    {level forms : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms) :
    (assignmentLcm assignment).primeFactors ⊆ assignmentPrimeRange level forms := by
  intro prime hPrime
  have hPrimeValue := Nat.prime_of_mem_primeFactors hPrime
  have hAssignmentPositive := assignmentLcm_pos
    (mem_squarefreeDivisorAssignments.mp hAssignment).1
  have hPrimeLcm : prime ≤ assignmentLcm assignment :=
    Nat.le_of_dvd hAssignmentPositive (Nat.dvd_of_mem_primeFactors hPrime)
  have hLcmLevel := assignmentLcm_le_level_pow
    (mem_squarefreeDivisorAssignments.mp hAssignment).1
  simp [assignmentPrimeRange, hPrimeValue.two_le, le_trans hPrimeLcm hLcmLevel,
    hPrimeValue]

theorem sum_assignmentPrimeFactors_eq_range
    {level forms : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (term : ℕ → ℝ) :
    (∑ prime ∈ (assignmentLcm assignment).primeFactors, term prime) =
      ∑ prime ∈ assignmentPrimeRange level forms,
        if prime ∈ (assignmentLcm assignment).primeFactors then term prime else 0 := by
  rw [← sum_filter]
  apply sum_congr
  · apply Finset.Subset.antisymm
    · intro prime hPrime
      exact Finset.mem_filter.mpr
        ⟨assignmentPrimeFactors_subset_range hAssignment hPrime, hPrime⟩
    · intro prime hPrime
      exact (Finset.mem_filter.mp hPrime).2
  · intro prime hPrime
    rfl

noncomputable def signedPrimeOuterInteractionError
    {arity forms : ℕ} (level wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity) : ℝ :=
  ∑ prime ∈ assignmentPrimeRange level forms,
    ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
      if prime ∈ (assignmentLcm assignment).primeFactors then
        assignmentCoefficient level assignment *
          signedPrimeInteractionTerm wModulus residue family assignment prime
      else
        0

theorem signedAssignmentInteractionError_eq_primeOuter
    {arity forms level wModulus residue : ℕ}
    (hResidue : residue.Coprime wModulus)
    (family : Fin forms → AffineForm arity) :
    signedAssignmentInteractionError level wModulus residue family =
      signedPrimeOuterInteractionError level wModulus residue family := by
  rw [signedAssignmentInteractionError_eq_wCoprime_sum hResidue family]
  unfold signedPrimeOuterInteractionError
  calc
    (∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
        assignmentCoefficient level assignment *
          (totalAssignmentLocalDensity level wModulus residue family assignment -
            independentAssignmentDensity wModulus assignment)) =
        ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
          ∑ prime ∈ (assignmentLcm assignment).primeFactors,
            assignmentCoefficient level assignment *
              signedPrimeInteractionTerm wModulus residue family assignment prime := by
      apply sum_congr rfl
      intro assignment hAssignment
      have hData := mem_wCoprimeSquarefreeDivisorAssignments.mp hAssignment
      rw [totalAssignmentLocalDensity_eq family assignment
        (mem_squarefreeDivisorAssignments.mp hData.1).1,
        assignmentDensityDifference_eq_orderedPrimeSum family assignment hData.1 hData.2,
        mul_sum]
    _ = ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
          ∑ prime ∈ assignmentPrimeRange level forms,
            if prime ∈ (assignmentLcm assignment).primeFactors then
              assignmentCoefficient level assignment *
                signedPrimeInteractionTerm wModulus residue family assignment prime
            else
              0 := by
      apply sum_congr rfl
      intro assignment hAssignment
      exact sum_assignmentPrimeFactors_eq_range
        (mem_wCoprimeSquarefreeDivisorAssignments.mp hAssignment).1 _
    _ = ∑ prime ∈ assignmentPrimeRange level forms,
          ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
            if prime ∈ (assignmentLcm assignment).primeFactors then
              assignmentCoefficient level assignment *
                signedPrimeInteractionTerm wModulus residue family assignment prime
            else
              0 := by
      rw [sum_comm]

end Submission.SieveSignedPrimeOuter
