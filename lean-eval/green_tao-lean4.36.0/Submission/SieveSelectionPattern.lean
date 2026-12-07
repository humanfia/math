import Submission.SieveSignedSubsetExpansion

noncomputable section

open scoped BigOperators

namespace Submission.SieveSelectionPattern

open Finset
open Submission.FiniteAverage
open Submission.LinearForms
open Submission.SieveCollisionDensityBound
open Submission.SieveEffective
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveLocalPrime
open Submission.SieveSignedSubsetExpansion

noncomputable def selectedSetActualDensity
    {arity forms : ℕ} (wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity) (prime : ℕ)
    (selected : Finset (Fin forms)) : ℝ :=
  if hPrime : prime.Prime then
    configurationAverage hPrime.pos fun point =>
      ∏ index ∈ selected,
        divisibilityIndicator prime
          (wTrickedFormValue wModulus residue family point index)
  else
    1

noncomputable def selectedSetIndependentDensity
    {forms : ℕ} (prime : ℕ) (selected : Finset (Fin forms)) : ℝ :=
  ((1 : ℝ) / prime) ^ selected.card

theorem assignmentPrimeLocalDensity_eq_selectedSet
    {arity forms level wModulus residue prime : ℕ}
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms) :
    assignmentPrimeLocalDensity wModulus residue family assignment prime =
      selectedSetActualDensity wModulus residue family prime
        (primeSelectedIndices prime assignment) := by
  unfold assignmentPrimeLocalDensity selectedSetActualDensity
  by_cases hPrime : prime.Prime
  · rw [dif_pos hPrime, dif_pos hPrime]
    unfold sieveConfigurationDensity simultaneousDivisibilityDensity
    apply congrArg (configurationAverage hPrime.pos)
    funext point
    rw [assignmentIndicator_primePowerAssignment hPrime assignment hAssignment]
  · rw [dif_neg hPrime, dif_neg hPrime]

theorem assignmentPrimeIndependentDensity_eq_selectedSet
    {forms prime : ℕ} (assignment : Fin forms → ℕ × ℕ) :
    assignmentPrimeIndependentDensity assignment prime =
      selectedSetIndependentDensity prime (primeSelectedIndices prime assignment) := by
  rfl

abbrev PrimeSelectionPattern (forms : ℕ) (subset : Finset ℕ) :=
  (prime : {prime // prime ∈ subset}) → Finset (Fin forms)

def assignmentSelectionPattern {forms : ℕ} (subset : Finset ℕ)
    (assignment : Fin forms → ℕ × ℕ) : PrimeSelectionPattern forms subset :=
  fun prime => primeSelectedIndices prime assignment

noncomputable def selectionPatternDifferenceProduct
    {arity forms : ℕ} (wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity) (subset : Finset ℕ)
    (pattern : PrimeSelectionPattern forms subset) : ℝ :=
  ∏ prime : {prime // prime ∈ subset},
    (selectedSetActualDensity wModulus residue family prime (pattern prime) -
      selectedSetIndependentDensity prime (pattern prime))

noncomputable def assignmentLocalDifferenceProduct
    {arity forms : ℕ} (wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ) (subset : Finset ℕ) : ℝ :=
  ∏ prime ∈ subset,
    (assignmentPrimeLocalDensity wModulus residue family assignment prime -
      assignmentPrimeIndependentDensity assignment prime)

theorem assignmentLocalDifferenceProduct_eq_pattern
    {arity forms level wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity)
    (assignment : Fin forms → ℕ × ℕ)
    (hAssignment : assignment ∈ squarefreeDivisorAssignments level forms)
    (subset : Finset ℕ) :
    assignmentLocalDifferenceProduct wModulus residue family assignment subset =
      selectionPatternDifferenceProduct wModulus residue family subset
        (assignmentSelectionPattern subset assignment) := by
  unfold assignmentLocalDifferenceProduct selectionPatternDifferenceProduct
    assignmentSelectionPattern
  rw [← Finset.prod_coe_sort subset]
  apply Fintype.prod_congr
  intro prime
  rw [assignmentPrimeLocalDensity_eq_selectedSet family assignment hAssignment,
    assignmentPrimeIndependentDensity_eq_selectedSet]

noncomputable def subsetAssignmentSupport
    (level forms wModulus : ℕ) (subset : Finset ℕ) :
    Finset (Fin forms → ℕ × ℕ) :=
  (wCoprimeSquarefreeDivisorAssignments level forms wModulus).filter fun assignment =>
    subset ∈ assignmentNonemptyPrimeSubsets assignment

noncomputable def independentComplementCoefficientTerm
    {forms : ℕ} (level : ℕ) (assignment : Fin forms → ℕ × ℕ)
    (subset : Finset ℕ) : ℝ :=
  assignmentCoefficient level assignment *
    ∏ prime ∈ (assignmentLcm assignment).primeFactors \ subset,
      assignmentPrimeIndependentDensity assignment prime

noncomputable def fixedSubsetSignedInteraction
    {arity forms : ℕ} (level wModulus residue : ℕ)
    (family : Fin forms → AffineForm arity) (subset : Finset ℕ) : ℝ :=
  ∑ assignment ∈ subsetAssignmentSupport level forms wModulus subset,
    assignmentCoefficient level assignment *
      signedPrimeSubsetInteractionTerm wModulus residue family assignment subset

theorem primeSubsetOuter_inner_eq_fixedSubset
    {arity forms level wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity) (subset : Finset ℕ) :
    (∑ assignment ∈ wCoprimeSquarefreeDivisorAssignments level forms wModulus,
        if subset ∈ assignmentNonemptyPrimeSubsets assignment then
          assignmentCoefficient level assignment *
            signedPrimeSubsetInteractionTerm wModulus residue family assignment subset
        else
          0) = fixedSubsetSignedInteraction level wModulus residue family subset := by
  unfold fixedSubsetSignedInteraction subsetAssignmentSupport
  rw [sum_filter]

theorem fixedSubsetSignedInteraction_eq_patternFibers
    {arity forms level wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity) (subset : Finset ℕ) :
    fixedSubsetSignedInteraction level wModulus residue family subset =
      ∑ pattern : PrimeSelectionPattern forms subset,
        selectionPatternDifferenceProduct wModulus residue family subset pattern *
          ∑ assignment ∈ (subsetAssignmentSupport level forms wModulus subset).filter
              (fun assignment => assignmentSelectionPattern subset assignment = pattern),
            independentComplementCoefficientTerm level assignment subset := by
  unfold fixedSubsetSignedInteraction
  rw [← Finset.sum_fiberwise
    (subsetAssignmentSupport level forms wModulus subset)
    (assignmentSelectionPattern subset)
    (fun assignment => assignmentCoefficient level assignment *
      signedPrimeSubsetInteractionTerm wModulus residue family assignment subset)]
  apply Finset.sum_congr rfl
  intro pattern hPattern
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment hAssignment
  have hSupport := Finset.mem_filter.mp hAssignment
  have hBase := (Finset.mem_filter.mp hSupport.1).1
  have hData := mem_wCoprimeSquarefreeDivisorAssignments.mp hBase
  unfold signedPrimeSubsetInteractionTerm independentComplementCoefficientTerm
  change assignmentCoefficient level assignment *
      (assignmentLocalDifferenceProduct wModulus residue family assignment subset *
        ∏ prime ∈ (assignmentLcm assignment).primeFactors \ subset,
          assignmentPrimeIndependentDensity assignment prime) = _
  rw [assignmentLocalDifferenceProduct_eq_pattern family assignment hData.1 subset,
    hSupport.2]
  ring

end Submission.SieveSelectionPattern
