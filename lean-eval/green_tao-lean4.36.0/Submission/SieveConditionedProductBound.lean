import Submission.SieveConditionedFactorBound

open scoped BigOperators

namespace Submission.SieveConditionedProductBound

open Finset
open Submission.SieveConditionedFactorBound
open Submission.SievePatternFiber
open Submission.SievePatternProduct
open Submission.SieveSelectionPattern
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSignedSubsetExpansion

noncomputable def conditionedPatternProductEnvelope
    {forms : ℕ} (wModulus : ℕ) {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) : ℝ :=
  ∏ index, conditionedOneFormEnvelope wModulus pattern index

lemma selectionPatternPrimePowerCorrection_nonnegative
    {forms : ℕ} (subset : Finset ℕ)
    (pattern : PrimeSelectionPattern forms subset) :
    0 ≤ selectionPatternPrimePowerCorrection subset pattern := by
  unfold selectionPatternPrimePowerCorrection
  positivity

theorem normalizedConditionedOneFormProduct_abs_le_envelope
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hLevel : 3 ≤ level)
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (pattern : PrimeSelectionPattern forms subset) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms) *
      |∏ index,
        conditionedOneFormSelbergFactor level wModulus subset pattern index| ≤
    ((constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2) ^ forms *
      conditionedPatternProductEnvelope wModulus pattern := by
  let scale := ((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
    Submission.SieveExpansion.majorantNormalizer wModulus level
  let bound := (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2
  let factor := fun index : Fin forms =>
    conditionedOneFormSelbergFactor level wModulus subset pattern index
  let envelope := fun index : Fin forms =>
    conditionedOneFormEnvelope wModulus pattern index
  have hScale : 0 ≤ scale := by
    unfold scale
    exact mul_nonneg (sq_nonneg _) (majorantNormalizer_nonnegative hLevel hW)
  have hEach : ∀ index : Fin forms,
      scale * |factor index| ≤ bound * envelope index := by
    intro index
    exact normalizedConditionedOneForm_abs_le_envelope
      hLevel hSubsetRange hSubsetCoprime hW hConstant hEnvelope pattern index
  have hProduct :
      (∏ index : Fin forms, scale * |factor index|) ≤
        ∏ index : Fin forms, bound * envelope index := by
    apply Finset.prod_le_prod₀
    · intro index hIndex
      exact mul_nonneg hScale (abs_nonneg _)
    · intro index hIndex
      exact hEach index
  calc
    (scale ^ forms) * |∏ index : Fin forms, factor index| =
        ∏ index : Fin forms, scale * |factor index| := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Finset.abs_prod]
    _ ≤ ∏ index : Fin forms, bound * envelope index := hProduct
    _ = bound ^ forms * ∏ index : Fin forms, envelope index := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    _ = _ := by rfl

theorem normalizedConditionedPatternFiberValue_abs_le_envelope
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hLevel : 3 ≤ level)
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (pattern : PrimeSelectionPattern forms subset)
    (hPattern : SelectionPatternNonempty pattern) :
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms) *
      |conditionedPatternFiberValue level wModulus subset pattern| ≤
    selectionPatternPrimePowerCorrection subset pattern *
      (((constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2) ^ forms *
        conditionedPatternProductEnvelope wModulus pattern) := by
  rw [conditionedPatternFiberValue, if_pos hPattern, abs_mul,
    abs_of_nonneg (selectionPatternPrimePowerCorrection_nonnegative subset pattern)]
  have hProduct := normalizedConditionedOneFormProduct_abs_le_envelope
    hLevel hSubsetRange hSubsetCoprime hW hConstant hEnvelope pattern
  have hCorrection := selectionPatternPrimePowerCorrection_nonnegative subset pattern
  calc
    ((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
          Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms) *
        (selectionPatternPrimePowerCorrection subset pattern *
          |∏ index,
            conditionedOneFormSelbergFactor level wModulus subset pattern index|) =
      selectionPatternPrimePowerCorrection subset pattern *
        (((((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
            Submission.SieveExpansion.majorantNormalizer wModulus level) ^ forms) *
          |∏ index,
            conditionedOneFormSelbergFactor level wModulus subset pattern index|) := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hProduct hCorrection

end Submission.SieveConditionedProductBound
