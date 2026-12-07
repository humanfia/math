import Submission.SievePatternFiber

open scoped BigOperators

namespace Submission.SievePatternProduct

open Finset
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SievePatternFiber
open Submission.SieveSelectionPattern
open Submission.SieveSignedSubsetExpansion

theorem sum_prod_piFinset_filter
    {indexType pairType : Type*} [Fintype indexType] [DecidableEq indexType]
    [DecidableEq pairType] (support : Finset pairType)
    (predicate : indexType → pairType → Prop) [∀ index pair, Decidable (predicate index pair)]
    (term : indexType → pairType → ℝ) :
    (∑ assignment ∈ Fintype.piFinset
        (fun index => support.filter (predicate index)),
        ∏ index, term index (assignment index)) =
      ∏ index, ∑ pair ∈ support.filter (predicate index), term index pair := by
  let filteredTerm := fun index pair =>
    if predicate index pair then term index pair else 0
  have hSubset : Fintype.piFinset (fun index => support.filter (predicate index)) ⊆
      Fintype.piFinset (fun _ : indexType => support) := by
    intro assignment hAssignment
    rw [Fintype.mem_piFinset] at hAssignment ⊢
    exact fun index => (Finset.mem_filter.mp (hAssignment index)).1
  calc
    (∑ assignment ∈ Fintype.piFinset
        (fun index => support.filter (predicate index)),
        ∏ index, term index (assignment index)) =
        ∑ assignment ∈ Fintype.piFinset
          (fun index => support.filter (predicate index)),
          ∏ index, filteredTerm index (assignment index) := by
      apply sum_congr rfl
      intro assignment hAssignment
      apply Fintype.prod_congr
      intro index
      dsimp only [filteredTerm]
      rw [if_pos (Finset.mem_filter.mp
        (Fintype.mem_piFinset.mp hAssignment index)).2]
    _ = ∑ assignment ∈ Fintype.piFinset (fun _ : indexType => support),
          ∏ index, filteredTerm index (assignment index) := by
      apply Finset.sum_subset hSubset
      intro assignment hAssignment hNotFiltered
      rw [Fintype.mem_piFinset] at hNotFiltered
      push Not at hNotFiltered
      obtain ⟨index, hIndex⟩ := hNotFiltered
      apply Finset.prod_eq_zero (Finset.mem_univ index)
      dsimp only [filteredTerm]
      rw [if_neg]
      intro hPredicate
      exact hIndex (Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mp hAssignment index, hPredicate⟩)
    _ = ∏ index, ∑ pair ∈ support, filteredTerm index pair :=
      Finset.sum_prod_piFinset support filteredTerm
    _ = ∏ index, ∑ pair ∈ support.filter (predicate index), term index pair := by
      apply Fintype.prod_congr
      intro index
      rw [sum_filter]

noncomputable def conditionedOneFormSelbergFactor
    {forms : ℕ} (level wModulus : ℕ) (subset : Finset ℕ)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) : ℝ :=
  ∑ pair ∈ conditionedDivisorPairSupport level wModulus subset pattern index,
    divisorPairCoefficient level pair * independentPairDensity wModulus pair

theorem validPatternResidualSum_eq_product
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (pattern : PrimeSelectionPattern forms subset)
    (hPatternNonempty : SelectionPatternNonempty pattern) :
    (∑ assignment ∈ (subsetAssignmentSupport level forms wModulus subset).filter
        (fun assignment => assignmentSelectionPattern subset assignment = pattern),
        independentComplementCoefficientTerm level assignment subset) =
      selectionPatternPrimePowerCorrection subset pattern *
        ∏ index,
          conditionedOneFormSelbergFactor level wModulus subset pattern index := by
  let fiber := (subsetAssignmentSupport level forms wModulus subset).filter
    (fun assignment => assignmentSelectionPattern subset assignment = pattern)
  let correction := selectionPatternPrimePowerCorrection subset pattern
  calc
    (∑ assignment ∈ fiber,
        independentComplementCoefficientTerm level assignment subset) =
        ∑ assignment ∈ fiber,
          correction *
            (assignmentCoefficient level assignment *
              independentAssignmentDensity wModulus assignment) := by
      apply sum_congr rfl
      intro assignment hAssignment
      have hFiber := Finset.mem_filter.mp hAssignment
      have hSubsetSupport := Finset.mem_filter.mp hFiber.1
      have hData := mem_wCoprimeSquarefreeDivisorAssignments.mp hSubsetSupport.1
      have hSubsetFactors := Finset.mem_powerset.mp
        (Finset.mem_erase.mp hSubsetSupport.2).2
      unfold independentComplementCoefficientTerm correction
      rw [independentComplementProduct_eq_patternCorrection hData.1 hData.2
        hSubsetFactors pattern hFiber.2]
      ring
    _ = correction *
        ∑ assignment ∈ fiber,
          assignmentCoefficient level assignment *
            independentAssignmentDensity wModulus assignment := by
      rw [Finset.mul_sum]
    _ = correction *
        ∑ assignment ∈ Fintype.piFinset fun index =>
            conditionedDivisorPairSupport level wModulus subset pattern index,
          ∏ index,
            (divisorPairCoefficient level (assignment index) *
              independentPairDensity wModulus (assignment index)) := by
      dsimp only [fiber]
      rw [selectionPatternFiber_eq_piFinset hSubsetRange pattern hPatternNonempty]
      apply congrArg (fun value : ℝ => correction * value)
      apply sum_congr rfl
      intro assignment hAssignment
      rw [assignmentCoefficient, independentAssignmentDensity,
        Finset.prod_mul_distrib]
    _ = correction *
        ∏ index,
          conditionedOneFormSelbergFactor level wModulus subset pattern index := by
      apply congrArg (fun value : ℝ => correction * value)
      unfold conditionedOneFormSelbergFactor conditionedDivisorPairSupport
      exact sum_prod_piFinset_filter
        (wCoprimeSquarefreeDivisorPairSupport level wModulus)
        (fun index pair => ∀ prime : {prime // prime ∈ subset},
          (index ∈ pattern prime ↔ (prime : ℕ) ∣ pair.1 ∨ (prime : ℕ) ∣ pair.2))
        (fun _ pair => divisorPairCoefficient level pair *
          independentPairDensity wModulus pair)

noncomputable def conditionedPatternFiberValue
    {forms : ℕ} (level wModulus : ℕ) (subset : Finset ℕ)
    (pattern : PrimeSelectionPattern forms subset) : ℝ := by
  classical
  exact if SelectionPatternNonempty pattern then
      selectionPatternPrimePowerCorrection subset pattern *
        ∏ index,
          conditionedOneFormSelbergFactor level wModulus subset pattern index
    else
      0

theorem fixedSubsetSignedInteraction_eq_patternProducts
    {arity forms level wModulus residue : ℕ}
    (family : Fin forms → Submission.LinearForms.AffineForm arity)
    {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms) :
    fixedSubsetSignedInteraction level wModulus residue family subset =
      ∑ pattern : PrimeSelectionPattern forms subset,
        selectionPatternDifferenceProduct wModulus residue family subset pattern *
          conditionedPatternFiberValue level wModulus subset pattern := by
  rw [fixedSubsetSignedInteraction_eq_patternFibers]
  apply Finset.sum_congr rfl
  intro pattern hPattern
  by_cases hNonempty : SelectionPatternNonempty pattern
  · rw [conditionedPatternFiberValue, if_pos hNonempty,
      validPatternResidualSum_eq_product hSubsetRange pattern hNonempty]
  · rw [conditionedPatternFiberValue, if_neg hNonempty, mul_zero]
    obtain ⟨prime, hPrime⟩ := Classical.not_forall.mp hNonempty
    rw [selectionPatternDifferenceProduct_eq_zero_of_empty family pattern prime
      (Finset.not_nonempty_iff_eq_empty.mp hPrime), zero_mul]

end Submission.SievePatternProduct
