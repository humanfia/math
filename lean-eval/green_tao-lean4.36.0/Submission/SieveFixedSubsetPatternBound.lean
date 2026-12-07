import Submission.SieveConditionedProductBound

open scoped BigOperators

namespace Submission.SieveFixedSubsetPatternBound

open Finset
open Submission.SieveConditionedFactorBound
open Submission.SieveConditionedProductBound
open Submission.SievePatternFiber
open Submission.SievePatternProduct
open Submission.SieveSelectionPattern
open Submission.SieveSelbergEulerProductBound
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSignedSubsetExpansion

noncomputable def fixedSubsetPatternEnvelope
    {arity forms : ℕ} (wModulus residue : ℕ)
    (family : Fin forms → Submission.LinearForms.AffineForm arity)
    (subset : Finset ℕ) : ℝ :=
  ∑ pattern : PrimeSelectionPattern forms subset,
    |selectionPatternDifferenceProduct wModulus residue family subset pattern| *
      selectionPatternPrimePowerCorrection subset pattern *
        conditionedPatternProductEnvelope wModulus pattern

lemma patternOneFormLocalEnvelope_nonnegative
    {forms wModulus : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) :
    0 ≤ patternOneFormLocalEnvelope wModulus pattern index avoided := by
  unfold patternOneFormLocalEnvelope
  have hNorm := reciprocalEulerGlobalNormBound_nonnegative wModulus
  positivity

lemma conditionedOneFormEnvelope_nonnegative
    {forms wModulus : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    0 ≤ conditionedOneFormEnvelope wModulus pattern index := by
  unfold conditionedOneFormEnvelope
  apply Finset.sum_nonneg
  intro avoided hAvoided
  exact patternOneFormLocalEnvelope_nonnegative pattern index avoided

lemma conditionedPatternProductEnvelope_nonnegative
    {forms wModulus : ℕ} {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) :
    0 ≤ conditionedPatternProductEnvelope wModulus pattern := by
  unfold conditionedPatternProductEnvelope
  apply Finset.prod_nonneg
  intro index hIndex
  exact conditionedOneFormEnvelope_nonnegative pattern index

theorem normalizedSelectionPatternTerm_abs_le_envelope
    {arity level forms wModulus residue : ℕ}
    (family : Fin forms → Submission.LinearForms.AffineForm arity)
    {subset : Finset ℕ}
    (hLevel : 3 ≤ level)
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (pattern : PrimeSelectionPattern forms subset) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms) *
      |selectionPatternDifferenceProduct wModulus residue family subset pattern *
        conditionedPatternFiberValue level wModulus subset pattern| ≤
    (((constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2) ^ forms) *
      (|selectionPatternDifferenceProduct wModulus residue family subset pattern| *
        selectionPatternPrimePowerCorrection subset pattern *
          conditionedPatternProductEnvelope wModulus pattern) := by
  by_cases hPattern : SelectionPatternNonempty pattern
  · have hFiber := normalizedConditionedPatternFiberValue_abs_le_envelope
      hLevel hSubsetRange hSubsetCoprime hW hConstant hEnvelope pattern hPattern
    have hDifference : 0 ≤
        |selectionPatternDifferenceProduct wModulus residue family subset pattern| :=
      abs_nonneg _
    calc
      ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
            Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms) *
          |selectionPatternDifferenceProduct wModulus residue family subset pattern *
            conditionedPatternFiberValue level wModulus subset pattern| =
        |selectionPatternDifferenceProduct wModulus residue family subset pattern| *
          (((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
              Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms) *
            |conditionedPatternFiberValue level wModulus subset pattern|) := by
        rw [abs_mul]
        ring
      _ ≤ |selectionPatternDifferenceProduct wModulus residue family subset pattern| *
          (selectionPatternPrimePowerCorrection subset pattern *
            ((((constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2) ^ forms) *
              conditionedPatternProductEnvelope wModulus pattern)) :=
        mul_le_mul_of_nonneg_left hFiber hDifference
      _ = _ := by ring
  · rw [conditionedPatternFiberValue, if_neg hPattern, mul_zero, abs_zero, mul_zero]
    exact mul_nonneg (pow_nonneg (sq_nonneg _) _)
      (mul_nonneg
        (mul_nonneg (abs_nonneg _)
          (selectionPatternPrimePowerCorrection_nonnegative subset pattern))
        (conditionedPatternProductEnvelope_nonnegative pattern))

theorem normalizedFixedSubsetSignedInteraction_abs_le_envelope
    {arity level forms wModulus residue : ℕ}
    (family : Fin forms → Submission.LinearForms.AffineForm arity)
    {subset : Finset ℕ}
    (hLevel : 3 ≤ level)
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms) *
      |fixedSubsetSignedInteraction level wModulus residue family subset| ≤
    (((constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2) ^ forms) *
      fixedSubsetPatternEnvelope wModulus residue family subset := by
  rw [fixedSubsetSignedInteraction_eq_patternProducts family hSubsetRange]
  let scale := ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
    Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms)
  have hScale : 0 ≤ scale := pow_nonneg
    (mul_nonneg (sq_nonneg _) (majorantNormalizer_nonnegative hLevel hW)) _
  calc
    scale * |∑ pattern : PrimeSelectionPattern forms subset,
        selectionPatternDifferenceProduct wModulus residue family subset pattern *
          conditionedPatternFiberValue level wModulus subset pattern| ≤
      scale * ∑ pattern : PrimeSelectionPattern forms subset,
        |selectionPatternDifferenceProduct wModulus residue family subset pattern *
          conditionedPatternFiberValue level wModulus subset pattern| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hScale
    _ = ∑ pattern : PrimeSelectionPattern forms subset,
        scale *
          |selectionPatternDifferenceProduct wModulus residue family subset pattern *
            conditionedPatternFiberValue level wModulus subset pattern| := by
      rw [Finset.mul_sum]
    _ ≤ ∑ pattern : PrimeSelectionPattern forms subset,
        (((constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2) ^ forms) *
          (|selectionPatternDifferenceProduct wModulus residue family subset pattern| *
            selectionPatternPrimePowerCorrection subset pattern *
              conditionedPatternProductEnvelope wModulus pattern) := by
      apply Finset.sum_le_sum
      intro pattern hPattern
      exact normalizedSelectionPatternTerm_abs_le_envelope
        family hLevel hSubsetRange hSubsetCoprime hW hConstant hEnvelope pattern
    _ = (((constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2) ^ forms) *
        fixedSubsetPatternEnvelope wModulus residue family subset := by
      unfold fixedSubsetPatternEnvelope
      rw [Finset.mul_sum]

end Submission.SieveFixedSubsetPatternBound
