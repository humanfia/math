import Submission.SievePatternTotientRatio

open scoped BigOperators

namespace Submission.SieveConditionedFactorBound

open Finset
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SievePatternEnlargedModulus
open Submission.SievePatternFiber
open Submission.SievePatternInclusionExclusion
open Submission.SievePatternOneFormBound
open Submission.SievePatternProduct
open Submission.SievePatternTotientRatio
open Submission.SieveSelectionPattern
open Submission.SieveSelbergDiagonal
open Submission.SieveSelbergEulerProductBound
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSignedSubsetExpansion

noncomputable def patternOneFormLocalEnvelope
    {forms : ℕ} (wModulus : ℕ) {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) : ℝ :=
  2 * ((wModulus : ℝ) / Nat.totient wModulus) *
    (∏ prime ∈ patternAvoidancePrimeSupport pattern index avoided,
      ((prime : ℕ) : ℝ) / ((((prime : ℕ) - 1 : ℕ) : ℝ))) ^ 2 *
    (reciprocalEulerGlobalNormBound wModulus *
      ∏ prime ∈ patternAvoidancePrimeSupport pattern index avoided,
        (1 + ((prime : ℕ) : ℝ)⁻¹))

noncomputable def conditionedOneFormEnvelope
    {forms : ℕ} (wModulus : ℕ) {subset : Finset ℕ}
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) : ℝ :=
  ∑ avoided ∈ (selectedPatternPrimeSupport pattern index).powerset,
    patternOneFormLocalEnvelope wModulus pattern index avoided

lemma majorantNormalizer_nonnegative
    {level wModulus : ℕ} (hLevel : 3 ≤ level) (hW : 0 < wModulus) :
    0 ≤ majorantNormalizer wModulus level := by
  have hLog : 0 < Real.log (level : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < level by omega))
  unfold majorantNormalizer
  positivity

theorem normalizedPatternOneForm_le_localEnvelope
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hLevel : 3 ≤ level)
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms)
    (avoided : Finset {prime // prime ∈ subset}) :
    ((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        (majorantNormalizer wModulus level *
          oneFormSelbergFactor level
            (patternAvoidanceModulus wModulus pattern index avoided)) ≤
      (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        patternOneFormLocalEnvelope wModulus pattern index avoided := by
  have hOneForm := patternOneFormSelbergFactor_le_eulerModel
    hSubsetRange hSubsetCoprime hW hConstant hEnvelope pattern index avoided
  have hEuler := patternEulerModel_le_localProducts
    hLevel hSubsetRange hSubsetCoprime hW pattern index avoided
  have hNormalizer := majorantNormalizer_nonnegative hLevel hW
  unfold patternOneFormLocalEnvelope
  calc
    ((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
          (majorantNormalizer wModulus level *
            oneFormSelbergFactor level
              (patternAvoidanceModulus wModulus pattern index avoided)) =
        majorantNormalizer wModulus level *
          (((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
            oneFormSelbergFactor level
              (patternAvoidanceModulus wModulus pattern index avoided)) := by ring
    _ ≤ majorantNormalizer wModulus level *
        ((constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
          Submission.SieveSelbergEulerModel.oneFormSelbergEulerModel level
            (patternAvoidanceModulus wModulus pattern index avoided)) :=
      mul_le_mul_of_nonneg_left hOneForm hNormalizer
    _ = (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        (majorantNormalizer wModulus level *
          Submission.SieveSelbergEulerModel.oneFormSelbergEulerModel level
            (patternAvoidanceModulus wModulus pattern index avoided)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hEuler (sq_nonneg _)

theorem normalizedConditionedOneForm_abs_le_envelope
    {level forms wModulus : ℕ} {subset : Finset ℕ}
    (hLevel : 3 ≤ level)
    (hSubsetRange : subset ∈ assignmentPrimeSubsetRange level forms)
    (hSubsetCoprime : ∀ prime ∈ subset, wModulus.Coprime prime)
    (hW : 0 < wModulus) {constant : ℝ} (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (pattern : PrimeSelectionPattern forms subset) (index : Fin forms) :
    ((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        majorantNormalizer wModulus level *
          |conditionedOneFormSelbergFactor
            level wModulus subset pattern index| ≤
      (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        conditionedOneFormEnvelope wModulus pattern index := by
  have hTriangle :
      |conditionedOneFormSelbergFactor level wModulus subset pattern index| ≤
        ∑ avoided ∈ (selectedPatternPrimeSupport pattern index).powerset,
          oneFormSelbergFactor level
            (patternAvoidanceModulus wModulus pattern index avoided) := by
    rw [conditionedOneFormSelbergFactor_eq_enlargedModulusSum
      hSubsetRange]
    calc
      |∑ avoided ∈ (selectedPatternPrimeSupport pattern index).powerset,
          (-1 : ℝ) ^ avoided.card *
            oneFormSelbergFactor level
              (patternAvoidanceModulus wModulus pattern index avoided)| ≤
        ∑ avoided ∈ (selectedPatternPrimeSupport pattern index).powerset,
          |(-1 : ℝ) ^ avoided.card *
            oneFormSelbergFactor level
              (patternAvoidanceModulus wModulus pattern index avoided)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro avoided hAvoided
        rw [abs_mul, abs_neg_one_pow, one_mul,
          abs_of_nonneg (oneFormSelbergFactor_nonnegative _ _)]
  have hScale : 0 ≤
      ((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        majorantNormalizer wModulus level :=
    mul_nonneg (sq_nonneg _) (majorantNormalizer_nonnegative hLevel hW)
  calc
    ((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
          majorantNormalizer wModulus level *
        |conditionedOneFormSelbergFactor level wModulus subset pattern index| ≤
      (((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
          majorantNormalizer wModulus level) *
        ∑ avoided ∈ (selectedPatternPrimeSupport pattern index).powerset,
          oneFormSelbergFactor level
            (patternAvoidanceModulus wModulus pattern index avoided) :=
      mul_le_mul_of_nonneg_left hTriangle hScale
    _ = ∑ avoided ∈ (selectedPatternPrimeSupport pattern index).powerset,
        ((wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
          (majorantNormalizer wModulus level *
            oneFormSelbergFactor level
              (patternAvoidanceModulus wModulus pattern index avoided)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro avoided hAvoided
      ring
    _ ≤ ∑ avoided ∈ (selectedPatternPrimeSupport pattern index).powerset,
        (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
          patternOneFormLocalEnvelope wModulus pattern index avoided := by
      apply Finset.sum_le_sum
      intro avoided hAvoided
      exact normalizedPatternOneForm_le_localEnvelope
        hLevel hSubsetRange hSubsetCoprime hW hConstant hEnvelope
          pattern index avoided
    _ = (constant + (wModulus : ℝ) / Nat.totient wModulus) ^ 2 *
        conditionedOneFormEnvelope wModulus pattern index := by
      unfold conditionedOneFormEnvelope
      rw [Finset.mul_sum]

end Submission.SieveConditionedFactorBound
