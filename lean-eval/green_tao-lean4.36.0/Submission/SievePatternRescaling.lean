import Submission.SieveFixedSubsetDecay

open scoped BigOperators

namespace Submission.SievePatternRescaling

open Finset
open Submission.LinearForms
open Submission.SievePatternFiber
open Submission.SievePatternInclusionExclusion
open Submission.SievePatternProduct
open Submission.SieveSelectionPattern
open Submission.SieveSignedSubsetExpansion

noncomputable def selectedPatternPrimeScale
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) : ℝ :=
  ∏ prime ∈ selectedPatternPrimeSupport pattern index, ((prime : ℕ) : ℝ)

noncomputable def rescaledConditionedOneFormSelbergFactor
    {forms : ℕ} (level wModulus : ℕ) (subset : Finset ℕ)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) : ℝ :=
  selectedPatternPrimeScale pattern index *
    conditionedOneFormSelbergFactor level wModulus subset pattern index

noncomputable def rescaledConditionedPatternFiberValue
    {forms : ℕ} (level wModulus : ℕ) (subset : Finset ℕ)
    (pattern : PrimeSelectionPattern forms subset) : ℝ := by
  classical
  exact if SelectionPatternNonempty pattern then
    ∏ index,
      rescaledConditionedOneFormSelbergFactor
        level wModulus subset pattern index
  else
    0

theorem selectionPatternPrimePowerCorrection_eq_formScales
    {forms : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) :
    selectionPatternPrimePowerCorrection subset pattern =
      ∏ index, selectedPatternPrimeScale pattern index := by
  classical
  unfold selectionPatternPrimePowerCorrection
  calc
    (∏ prime : {prime // prime ∈ subset},
        (prime : ℝ) ^ (pattern prime).card) =
        ∏ prime : {prime // prime ∈ subset},
          ∏ index : Fin forms,
            if index ∈ pattern prime then (prime : ℝ) else 1 := by
      apply Fintype.prod_congr
      intro prime
      simp
    _ = ∏ index : Fin forms,
          ∏ prime : {prime // prime ∈ subset},
            if index ∈ pattern prime then (prime : ℝ) else 1 := by
      rw [Finset.prod_comm]
    _ = ∏ index, selectedPatternPrimeScale pattern index := by
      apply Fintype.prod_congr
      intro index
      simp [selectedPatternPrimeScale, selectedPatternPrimeSupport,
        Finset.prod_filter]

theorem correction_mul_conditionedProduct_eq_rescaledProduct
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) :
    selectionPatternPrimePowerCorrection subset pattern *
        (∏ index,
          conditionedOneFormSelbergFactor
            level wModulus subset pattern index) =
      ∏ index,
        rescaledConditionedOneFormSelbergFactor
          level wModulus subset pattern index := by
  rw [selectionPatternPrimePowerCorrection_eq_formScales]
  unfold rescaledConditionedOneFormSelbergFactor
  exact Finset.prod_mul_distrib.symm

theorem conditionedPatternFiberValue_eq_rescaled
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) :
    conditionedPatternFiberValue level wModulus subset pattern =
      rescaledConditionedPatternFiberValue level wModulus subset pattern := by
  unfold conditionedPatternFiberValue rescaledConditionedPatternFiberValue
  by_cases hPattern : SelectionPatternNonempty pattern
  · rw [if_pos hPattern, if_pos hPattern,
      correction_mul_conditionedProduct_eq_rescaledProduct]
  · rw [if_neg hPattern, if_neg hPattern]

theorem fixedSubsetSignedInteraction_eq_rescaledPatternProducts
    {arity forms level wModulus residue : ℕ}
    (family : Fin forms → AffineForm arity) {subset : Finset ℕ}
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms) :
    fixedSubsetSignedInteraction level wModulus residue family subset =
      ∑ pattern : PrimeSelectionPattern forms subset,
        selectionPatternDifferenceProduct wModulus residue family subset pattern *
          rescaledConditionedPatternFiberValue
            level wModulus subset pattern := by
  rw [fixedSubsetSignedInteraction_eq_patternProducts family hSubsetRange]
  apply Finset.sum_congr rfl
  intro pattern hPattern
  rw [conditionedPatternFiberValue_eq_rescaled]

end Submission.SievePatternRescaling
