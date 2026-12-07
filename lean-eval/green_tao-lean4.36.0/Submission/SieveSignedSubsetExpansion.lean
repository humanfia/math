import Submission.SieveSignedPrimeOuter

noncomputable section

open scoped BigOperators

namespace Submission.SieveSignedSubsetExpansion

open Finset
open Submission.LinearForms
open Submission.SieveCollisionDensityBound
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveLocal
open Submission.SieveSignedPattern
open Submission.SieveSignedPrimeOuter

noncomputable def signedPrimeSubsetInteractionTerm
    {arity forms : ℕ} (wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ) (subset : Finset ℕ) : ℝ :=
  (∏ prime ∈ subset,
      (assignmentPrimeLocalDensity wModulus residue family assignment prime -
        assignmentPrimeIndependentDensity assignment prime)) *
    ∏ prime ∈ (assignmentLcm assignment).primeFactors \ subset,
      assignmentPrimeIndependentDensity assignment prime

def assignmentNonemptyPrimeSubsets {forms : ℕ}
    (assignment : Fin forms → ℕ × ℕ) : Finset (Finset ℕ) :=
  (assignmentLcm assignment).primeFactors.powerset.erase ∅

theorem assignmentDensityDifference_eq_primeSubsetSum
    {arity forms level wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hCoprime : AssignmentWCoprime wModulus assignment) :
    assignmentLocalDensity wModulus residue family assignment
          (mem_squarefreeDivisorAssignments.mp hAssignment).1 -
        independentAssignmentDensity wModulus assignment =
      ∑ subset ∈ assignmentNonemptyPrimeSubsets assignment,
        signedPrimeSubsetInteractionTerm wModulus residue family assignment subset := by
  rw [assignmentLocalDensity_eq_primeProduct family assignment hAssignment,
    independentAssignmentDensity_eq_primeProduct hAssignment hCoprime]
  let factors := (assignmentLcm assignment).primeFactors
  let actual := fun prime =>
    assignmentPrimeLocalDensity wModulus residue family assignment prime
  let independent := fun prime => assignmentPrimeIndependentDensity assignment prime
  let difference := fun prime => actual prime - independent prime
  let subsetTerm := fun subset : Finset ℕ =>
    (∏ prime ∈ subset, difference prime) *
      ∏ prime ∈ factors \ subset, independent prime
  have hLocal (prime : ℕ) : difference prime + independent prime = actual prime := by
    unfold difference
    ring
  have hExpansion := Finset.prod_add difference independent factors
  simp_rw [hLocal] at hExpansion
  have hEmpty : (∅ : Finset ℕ) ∈ factors.powerset := by simp
  change (∏ prime ∈ factors, actual prime) - (∏ prime ∈ factors, independent prime) = _
  change _ = ∑ subset ∈ factors.powerset.erase ∅, subsetTerm subset
  calc
    (∏ prime ∈ factors, actual prime) - (∏ prime ∈ factors, independent prime) =
        (∑ subset ∈ factors.powerset, subsetTerm subset) - subsetTerm ∅ := by
      rw [← hExpansion]
      simp [subsetTerm]
    _ = ∑ subset ∈ factors.powerset.erase ∅, subsetTerm subset := by
      rw [← Finset.sum_erase_add factors.powerset subsetTerm hEmpty]
      ring

def assignmentPrimeSubsetRange (level forms : ℕ) : Finset (Finset ℕ) :=
  (assignmentPrimeRange level forms).powerset.erase ∅

theorem assignmentNonemptyPrimeSubsets_subset_range
    {level forms : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms) :
    assignmentNonemptyPrimeSubsets assignment ⊆
      assignmentPrimeSubsetRange level forms := by
  intro subset hSubset
  rw [assignmentNonemptyPrimeSubsets, mem_erase, mem_powerset] at hSubset
  rw [assignmentPrimeSubsetRange, mem_erase, mem_powerset]
  exact ⟨hSubset.1, hSubset.2.trans (assignmentPrimeFactors_subset_range hAssignment)⟩

theorem sum_assignmentPrimeSubsets_eq_range
    {level forms : ℕ} {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (term : Finset ℕ → ℝ) :
    (∑ subset ∈ assignmentNonemptyPrimeSubsets assignment, term subset) =
      ∑ subset ∈ assignmentPrimeSubsetRange level forms,
        if subset ∈ assignmentNonemptyPrimeSubsets assignment then term subset else 0 := by
  rw [← sum_filter]
  apply sum_congr
  · apply Finset.Subset.antisymm
    · intro subset hSubset
      exact Finset.mem_filter.mpr
        ⟨assignmentNonemptyPrimeSubsets_subset_range hAssignment hSubset, hSubset⟩
    · intro subset hSubset
      exact (Finset.mem_filter.mp hSubset).2
  · intro subset hSubset
    rfl

noncomputable def signedPrimeSubsetOuterInteractionError
    {arity forms : ℕ} (level wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity) : ℝ :=
  ∑ subset ∈ assignmentPrimeSubsetRange level forms,
    ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
      if subset ∈ assignmentNonemptyPrimeSubsets assignment then
        assignmentCoefficient level assignment *
          signedPrimeSubsetInteractionTerm wModulus residue family assignment subset
      else
        0

theorem signedAssignmentInteractionError_eq_primeSubsetOuter
    {arity forms level wModulus residue : ℕ}
    (hResidue : residue.Coprime wModulus)
    (family : Fin forms → AffineForm arity) :
    signedAssignmentInteractionError level wModulus residue family =
      signedPrimeSubsetOuterInteractionError level wModulus residue family := by
  rw [signedAssignmentInteractionError_eq_wCoprime_sum hResidue family]
  unfold signedPrimeSubsetOuterInteractionError
  calc
    (∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
        assignmentCoefficient level assignment *
          (totalAssignmentLocalDensity level wModulus residue family assignment -
            independentAssignmentDensity wModulus assignment)) =
        ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
          ∑ subset ∈ assignmentNonemptyPrimeSubsets assignment,
            assignmentCoefficient level assignment *
              signedPrimeSubsetInteractionTerm wModulus residue family assignment subset := by
      apply sum_congr rfl
      intro assignment hAssignment
      have hData := mem_wCoprimeSquarefreeDivisorAssignments.mp hAssignment
      rw [totalAssignmentLocalDensity_eq family assignment
        (mem_squarefreeDivisorAssignments.mp hData.1).1,
        assignmentDensityDifference_eq_primeSubsetSum family assignment hData.1 hData.2,
        mul_sum]
    _ = ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
          ∑ subset ∈ assignmentPrimeSubsetRange level forms,
            if subset ∈ assignmentNonemptyPrimeSubsets assignment then
              assignmentCoefficient level assignment *
                signedPrimeSubsetInteractionTerm wModulus residue family assignment subset
            else
              0 := by
      apply sum_congr rfl
      intro assignment hAssignment
      exact sum_assignmentPrimeSubsets_eq_range
        (mem_wCoprimeSquarefreeDivisorAssignments.mp hAssignment).1 _
    _ = ∑ subset ∈ assignmentPrimeSubsetRange level forms,
          ∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
            if subset ∈ assignmentNonemptyPrimeSubsets assignment then
              assignmentCoefficient level assignment *
                signedPrimeSubsetInteractionTerm wModulus residue family assignment subset
            else
              0 := by
      rw [sum_comm]

end Submission.SieveSignedSubsetExpansion
