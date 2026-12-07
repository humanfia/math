import Submission.SieveSelectionPattern

noncomputable section

open scoped BigOperators

namespace Submission.SievePatternFiber

open Finset
open Submission.SieveCollisionDensityBound
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveLocal
open Submission.SieveLocalPrime
open Submission.SievePrimewise
open Submission.SieveSelectionPattern
open Submission.SieveSignedPrimeOuter
open Submission.SieveSignedSubsetExpansion

def SelectionPatternNonempty {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) : Prop :=
  ∀ prime, (pattern prime).Nonempty

noncomputable def selectionPatternPrimePowerCorrection
    {forms : ℕ} (subset : Finset ℕ)
    (pattern : PrimeSelectionPattern forms subset) : ℝ :=
  ∏ prime : {prime // prime ∈ subset},
    (prime : ℝ) ^ (pattern prime).card

noncomputable def conditionedDivisorPairSupport
    {forms : ℕ} (level wModulus : ℕ) (subset : Finset ℕ)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    Finset (ℕ × ℕ) :=
  (wCoprimeSquarefreeDivisorPairSupport level wModulus).filter fun pair =>
    ∀ prime : {prime // prime ∈ subset},
      (index ∈ pattern prime ↔ (prime : ℕ) ∣ pair.1 ∨ (prime : ℕ) ∣ pair.2)

theorem independentComplementProduct_eq_patternCorrection
    {level forms wModulus : ℕ}
    {assignment : Fin forms → ℕ × ℕ}
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (hCoprime : AssignmentWCoprime wModulus assignment)
    {subset : Finset ℕ} (hSubset : subset ⊆ (assignmentLcm assignment).primeFactors)
    (pattern : PrimeSelectionPattern forms subset)
    (hPattern : assignmentSelectionPattern subset assignment = pattern) :
    (∏ prime ∈ (assignmentLcm assignment).primeFactors \ subset,
        assignmentPrimeIndependentDensity assignment prime) =
      independentAssignmentDensity wModulus assignment *
        selectionPatternPrimePowerCorrection subset pattern := by
  let localDensity := fun prime => assignmentPrimeIndependentDensity assignment prime
  let correction := fun prime : ℕ =>
    (prime : ℝ) ^ (primeSelectedIndices prime assignment).card
  have hCancel :
      (∏ prime ∈ subset, localDensity prime) *
          (∏ prime ∈ subset, correction prime) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro prime hPrime
    have hPrimeValue := Nat.prime_of_mem_primeFactors (hSubset hPrime)
    have hPrimeReal : (prime : ℝ) ≠ 0 := by exact_mod_cast hPrimeValue.ne_zero
    unfold localDensity correction assignmentPrimeIndependentDensity
    rw [← mul_pow]
    simp [div_eq_mul_inv, hPrimeReal]
  have hCorrectionPattern :
      (∏ prime ∈ subset, correction prime) =
        selectionPatternPrimePowerCorrection subset pattern := by
    unfold selectionPatternPrimePowerCorrection correction
    rw [← Finset.prod_coe_sort subset]
    apply Fintype.prod_congr
    intro prime
    have hSelected := congrFun hPattern prime
    exact congrArg (fun selected : Finset (Fin forms) =>
      (prime : ℝ) ^ selected.card) hSelected
  have hSplit := Finset.prod_sdiff hSubset (f := localDensity)
  have hFull := independentAssignmentDensity_eq_primeProduct hAssignment hCoprime
  calc
    (∏ prime ∈ (assignmentLcm assignment).primeFactors \ subset,
        assignmentPrimeIndependentDensity assignment prime) =
        (∏ prime ∈ (assignmentLcm assignment).primeFactors \ subset,
          localDensity prime) * 1 := by simp [localDensity]
    _ = (∏ prime ∈ (assignmentLcm assignment).primeFactors \ subset,
          localDensity prime) *
        ((∏ prime ∈ subset, localDensity prime) *
          ∏ prime ∈ subset, correction prime) := by rw [hCancel]
    _ = (∏ prime ∈ (assignmentLcm assignment).primeFactors,
          localDensity prime) *
        ∏ prime ∈ subset, correction prime := by rw [← hSplit]; ring
    _ = independentAssignmentDensity wModulus assignment *
        selectionPatternPrimePowerCorrection subset pattern := by
      rw [hFull, hCorrectionPattern]

theorem selectionPatternDifferenceProduct_eq_zero_of_empty
    {arity forms wModulus residue : ℕ}
    (family : Fin forms → Submission.LinearForms.AffineForm arity)
    {subset : Finset ℕ} (pattern : PrimeSelectionPattern forms subset)
    (prime : {prime // prime ∈ subset}) (hEmpty : pattern prime = ∅) :
    selectionPatternDifferenceProduct wModulus residue family subset pattern = 0 := by
  unfold selectionPatternDifferenceProduct
  apply Finset.prod_eq_zero (Finset.mem_univ prime)
  rw [hEmpty]
  simp [selectedSetActualDensity, selectedSetIndependentDensity]

theorem selectionPatternFiber_eq_piFinset
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset)
    (hPatternNonempty : SelectionPatternNonempty pattern) :
    (subsetAssignmentSupport level forms wModulus subset).filter
        (fun assignment => assignmentSelectionPattern subset assignment = pattern) =
      Fintype.piFinset fun index =>
        conditionedDivisorPairSupport level wModulus subset pattern index := by
  apply Finset.ext
  intro assignment
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · intro hAssignment index
    have hSubsetSupport := Finset.mem_filter.mp hAssignment.1
    have hBase := mem_wCoprimeSquarefreeDivisorAssignments.mp hSubsetSupport.1
    rw [conditionedDivisorPairSupport, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · exact Fintype.mem_piFinset.mp
        (wCoprimeSquarefreeDivisorAssignments_eq_piFinset level forms wModulus ▸
          hSubsetSupport.1) index
    · intro prime
      rw [← mem_primeSelectedIndices]
      exact (Finset.ext_iff.mp (congrFun hAssignment.2 prime) index).symm
  · intro hAssignment
    have hPairBase : ∀ index,
        assignment index ∈ wCoprimeSquarefreeDivisorPairSupport level wModulus :=
      fun index => (Finset.mem_filter.mp (show assignment index ∈
        (wCoprimeSquarefreeDivisorPairSupport level wModulus).filter _ from
          hAssignment index)).1
    have hBasePi : assignment ∈ Fintype.piFinset
        (fun _ : Fin forms => wCoprimeSquarefreeDivisorPairSupport level wModulus) :=
      Fintype.mem_piFinset.mpr hPairBase
    have hBase : assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus := by
      rw [wCoprimeSquarefreeDivisorAssignments_eq_piFinset]
      exact hBasePi
    have hData := mem_wCoprimeSquarefreeDivisorAssignments.mp hBase
    have hPattern : assignmentSelectionPattern subset assignment = pattern := by
      funext prime
      apply Finset.ext
      intro index
      change index ∈ primeSelectedIndices prime assignment ↔ index ∈ pattern prime
      rw [mem_primeSelectedIndices]
      exact (Finset.mem_filter.mp (show assignment index ∈
        (wCoprimeSquarefreeDivisorPairSupport level wModulus).filter _ from
          hAssignment index)).2 prime |>.symm
    have hSubsetNonempty : subset ≠ ∅ :=
      (Finset.mem_erase.mp hSubsetRange).1
    have hSubsetFactors : subset ⊆ (assignmentLcm assignment).primeFactors := by
      intro prime hPrime
      let primeMember : {prime // prime ∈ subset} := ⟨prime, hPrime⟩
      obtain ⟨index, hIndex⟩ := hPatternNonempty primeMember
      have hDivides := ((Finset.mem_filter.mp (show assignment index ∈
        (wCoprimeSquarefreeDivisorPairSupport level wModulus).filter _ from
          hAssignment index)).2 primeMember).mp hIndex
      have hPrimeRange := (Finset.mem_powerset.mp
        (Finset.mem_erase.mp hSubsetRange).2) hPrime
      have hPrimeValue := (Finset.mem_filter.mp hPrimeRange).2
      rw [Nat.mem_primeFactors]
      refine ⟨hPrimeValue, ?_, (assignmentLcm_pos
        (mem_squarefreeDivisorAssignments.mp hData.1).1).ne'⟩
      rcases hDivides with hFirst | hSecond
      · exact hFirst.trans (assignment_first_dvd_lcm assignment index)
      · exact hSecond.trans (assignment_second_dvd_lcm assignment index)
    refine ⟨?_, hPattern⟩
    rw [subsetAssignmentSupport, Finset.mem_filter]
    exact ⟨hBase, Finset.mem_erase.mpr
      ⟨hSubsetNonempty, Finset.mem_powerset.mpr hSubsetFactors⟩⟩

end Submission.SievePatternFiber
