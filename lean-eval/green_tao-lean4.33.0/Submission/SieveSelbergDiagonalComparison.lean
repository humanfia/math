import Submission.SieveSelbergSmoothTail

open scoped BigOperators Topology

namespace Submission.SieveSelbergDiagonalComparison

open Filter Finset
open Submission.SieveExpansion
open Submission.SieveIndependentMain
open Submission.SieveSelbergDiagonal
open Submission.SieveSelbergEulerAsymptotic
open Submission.SieveSelbergEulerModel
open Submission.SieveSelbergNormalization
open Submission.SieveSelbergSmoothMass
open Submission.SieveSelbergSmoothTail
open Submission.SieveSelbergTransformEnvelope
open Submission.SieveSelbergTransformErrorMass

noncomputable def idealCoprimeTransform
    (wModulus divisor : ℕ) : ℝ :=
  ((wModulus * divisor : ℕ) : ℝ) /
    Nat.totient (wModulus * divisor)

noncomputable def partialSmoothMainTransform
    (level wModulus divisor : ℕ) : ℝ :=
  ((wModulus : ℝ) / Nat.totient wModulus) *
    factoredReciprocalPartialSum (level / divisor) divisor.primeFactors

noncomputable def varyingTransformIdealErrorMass
    (level wModulus : ℕ) : ℝ :=
  ∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
    (divisor : ℝ)⁻¹ *
      |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
          (level / divisor) (wModulus * divisor) -
        idealCoprimeTransform wModulus divisor|

lemma idealCoprimeTransform_eq_factoredMass
    {wModulus divisor : ℕ} (hW : 0 < wModulus)
    (hDivisor : divisor ∈
      wCoprimeSquarefreeDivisorSupport divisor wModulus) :
    idealCoprimeTransform wModulus divisor =
      ((wModulus : ℝ) / Nat.totient wModulus) *
        factoredReciprocalMass divisor.primeFactors := by
  have hData := mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor
  exact (fixedModulus_mul_factoredReciprocalMass hW
    (mem_divisorSupport.mp hData.1).1 hData.2.2).symm

lemma idealCoprimeTransform_eq_factoredMass_of_mem
    {level wModulus divisor : ℕ} (hW : 0 < wModulus)
    (hDivisor : divisor ∈
      wCoprimeSquarefreeDivisorSupport level wModulus) :
    idealCoprimeTransform wModulus divisor =
      ((wModulus : ℝ) / Nat.totient wModulus) *
        factoredReciprocalMass divisor.primeFactors := by
  have hData := mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor
  exact (fixedModulus_mul_factoredReciprocalMass hW
    (mem_divisorSupport.mp hData.1).1 hData.2.2).symm

lemma abs_partialSmoothMainTransform_sub_ideal
    {level wModulus divisor : ℕ} (hW : 0 < wModulus)
    (hDivisor : divisor ∈
      wCoprimeSquarefreeDivisorSupport level wModulus) :
    |partialSmoothMainTransform level wModulus divisor -
        idealCoprimeTransform wModulus divisor| =
      ((wModulus : ℝ) / Nat.totient wModulus) *
        (factoredReciprocalMass divisor.primeFactors -
          factoredReciprocalPartialSum (level / divisor)
            divisor.primeFactors) := by
  rw [idealCoprimeTransform_eq_factoredMass_of_mem hW hDivisor]
  unfold partialSmoothMainTransform
  have hCoefficient :
      0 ≤ (wModulus : ℝ) / Nat.totient wModulus := by positivity
  have hTail :
      0 ≤ factoredReciprocalMass divisor.primeFactors -
        factoredReciprocalPartialSum (level / divisor)
          divisor.primeFactors :=
    sub_nonneg.mpr (factoredReciprocalPartialSum_le_mass
      (level / divisor) divisor.primeFactors)
  rw [← mul_sub, abs_mul, abs_of_nonneg hCoefficient,
    abs_of_nonpos (sub_nonpos.mpr
      (factoredReciprocalPartialSum_le_mass
        (level / divisor) divisor.primeFactors))]
  ring

lemma varyingTransformIdealErrorMass_nonnegative
    (level wModulus : ℕ) :
    0 ≤ varyingTransformIdealErrorMass level wModulus := by
  unfold varyingTransformIdealErrorMass
  positivity

theorem varyingTransformIdealErrorMass_le
    {wModulus : ℕ} (hW : 0 < wModulus) (level : ℕ) :
    varyingTransformIdealErrorMass level wModulus ≤
      varyingTransformErrorMass level wModulus +
        ((wModulus : ℝ) / Nat.totient wModulus) *
          smoothReciprocalTailMass level wModulus := by
  unfold varyingTransformIdealErrorMass varyingTransformErrorMass
  unfold smoothReciprocalTailMass
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro divisor hDivisor
  have hTriangle :
      |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) (wModulus * divisor) -
          idealCoprimeTransform wModulus divisor| ≤
        |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) (wModulus * divisor) -
          partialSmoothMainTransform level wModulus divisor| +
        |partialSmoothMainTransform level wModulus divisor -
          idealCoprimeTransform wModulus divisor| := by
    calc
      _ = |(coprimeMoebiusLogTransform ((level : ℝ) / divisor)
              (level / divisor) (wModulus * divisor) -
            partialSmoothMainTransform level wModulus divisor) +
          (partialSmoothMainTransform level wModulus divisor -
            idealCoprimeTransform wModulus divisor)| := by
        congr 1
        ring
      _ ≤ _ := abs_add_le _ _
  rw [abs_partialSmoothMainTransform_sub_ideal hW hDivisor] at hTriangle
  calc
    _ ≤ (divisor : ℝ)⁻¹ *
        (|coprimeMoebiusLogTransform ((level : ℝ) / divisor)
              (level / divisor) (wModulus * divisor) -
            ((wModulus : ℝ) / Nat.totient wModulus) *
              factoredReciprocalPartialSum (level / divisor)
                divisor.primeFactors| +
          ((wModulus : ℝ) / Nat.totient wModulus) *
            (factoredReciprocalMass divisor.primeFactors -
              factoredReciprocalPartialSum (level / divisor)
                divisor.primeFactors)) :=
      mul_le_mul_of_nonneg_left (by
        simpa only [partialSmoothMainTransform] using hTriangle)
        (inv_nonneg.mpr (Nat.cast_nonneg divisor))
    _ = _ := by ring

theorem tendsto_varyingTransformIdealErrorMass_div_log
    (wModulus : ℕ) [NeZero wModulus] :
    Tendsto
      (fun level : ℕ =>
        varyingTransformIdealErrorMass level wModulus / Real.log level)
      atTop (𝓝 0) := by
  have hW : 0 < wModulus := NeZero.pos wModulus
  have hUpper :
      Tendsto
        (fun level : ℕ =>
          (varyingTransformErrorMass level wModulus +
              ((wModulus : ℝ) / Nat.totient wModulus) *
                smoothReciprocalTailMass level wModulus) /
            Real.log level)
        atTop (𝓝 0) := by
    have hTransform := tendsto_varyingTransformErrorMass_div_log wModulus
    have hTail := (tendsto_smoothReciprocalTailMass_div_log hW).const_mul
      ((wModulus : ℝ) / Nat.totient wModulus)
    have hCombined :
        Tendsto
          (fun level : ℕ =>
            varyingTransformErrorMass level wModulus / Real.log level +
              ((wModulus : ℝ) / Nat.totient wModulus) *
                (smoothReciprocalTailMass level wModulus / Real.log level))
          atTop (𝓝 0) := by
      simpa using hTransform.add hTail
    apply hCombined.congr'
    exact Eventually.of_forall fun level => by
      ring
  apply squeeze_zero'
  · filter_upwards
      [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop 0)] with level hLog
    exact div_nonneg
      (varyingTransformIdealErrorMass_nonnegative level wModulus) hLog.le
  · filter_upwards
      [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop 0)] with level hLog
    exact div_le_div_of_nonneg_right
      (varyingTransformIdealErrorMass_le hW level) hLog.le
  · exact hUpper

lemma factoredReciprocalMass_nonnegative
    (factors : Finset ℕ) :
    0 ≤ factoredReciprocalMass factors := by
  exact (factoredReciprocalPartialSum_nonnegative 0 factors).trans
    (factoredReciprocalPartialSum_le_mass 0 factors)

theorem abs_varyingTransform_le_factoredMass
    {level wModulus divisor : ℕ} {constant : ℝ}
    (hW : 0 < wModulus) (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (hDivisor : divisor ∈
      wCoprimeSquarefreeDivisorSupport level wModulus) :
    |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
        (level / divisor) (wModulus * divisor)| ≤
      (constant + (wModulus : ℝ) / Nat.totient wModulus) *
        factoredReciprocalMass divisor.primeFactors := by
  let partialMass :=
    factoredReciprocalPartialSum (level / divisor) divisor.primeFactors
  let fullMass := factoredReciprocalMass divisor.primeFactors
  let coefficient := (wModulus : ℝ) / Nat.totient wModulus
  have hCoefficient : 0 ≤ coefficient := by
    unfold coefficient
    positivity
  have hPartial : 0 ≤ partialMass := by
    exact factoredReciprocalPartialSum_nonnegative _ _
  have hPartialFull : partialMass ≤ fullMass := by
    exact factoredReciprocalPartialSum_le_mass _ _
  have hError := varyingTransformError_le_smoothEnvelope hDivisor
  have hErrorBound :
      |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) (wModulus * divisor) -
          coefficient * partialMass| ≤ constant * partialMass := by
    refine hError.trans ?_
    calc
      (∑ factor ∈ (Icc 1 (level / divisor)).filter
            (fun factor => factor ∈ Nat.factoredNumbers divisor.primeFactors),
          (factor : ℝ)⁻¹ *
            fixedModulusTransformErrorEnvelope wModulus
              (level / (divisor * factor))) ≤
          ∑ factor ∈ (Icc 1 (level / divisor)).filter
            (fun factor => factor ∈ Nat.factoredNumbers divisor.primeFactors),
              (factor : ℝ)⁻¹ * constant := by
        apply Finset.sum_le_sum
        intro factor hFactor
        exact mul_le_mul_of_nonneg_left (hEnvelope _)
          (inv_nonneg.mpr (Nat.cast_nonneg factor))
      _ = constant * partialMass := by
        unfold partialMass factoredReciprocalPartialSum
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro factor hFactor
        ring
  calc
    |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
        (level / divisor) (wModulus * divisor)| =
        |(coprimeMoebiusLogTransform ((level : ℝ) / divisor)
              (level / divisor) (wModulus * divisor) -
            coefficient * partialMass) +
          coefficient * partialMass| := by
      congr 1
      ring
    _ ≤ |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) (wModulus * divisor) -
          coefficient * partialMass| +
        |coefficient * partialMass| := abs_add_le _ _
    _ ≤ constant * partialMass + coefficient * partialMass := by
      rw [abs_mul, abs_of_nonneg hCoefficient, abs_of_nonneg hPartial]
      exact add_le_add hErrorBound le_rfl
    _ = (constant + coefficient) * partialMass := by ring
    _ ≤ (constant + coefficient) * fullMass :=
      mul_le_mul_of_nonneg_left hPartialFull
        (add_nonneg hConstant hCoefficient)
    _ = _ := by rfl

lemma abs_idealCoprimeTransform_eq_factoredMass
    {level wModulus divisor : ℕ} (hW : 0 < wModulus)
    (hDivisor : divisor ∈
      wCoprimeSquarefreeDivisorSupport level wModulus) :
    |idealCoprimeTransform wModulus divisor| =
      ((wModulus : ℝ) / Nat.totient wModulus) *
        factoredReciprocalMass divisor.primeFactors := by
  rw [idealCoprimeTransform_eq_factoredMass_of_mem hW hDivisor,
    abs_mul, abs_of_nonneg (by positivity :
      0 ≤ (wModulus : ℝ) / Nat.totient wModulus),
    abs_of_nonneg (factoredReciprocalMass_nonnegative divisor.primeFactors)]

lemma totientWeight_mul_factoredReciprocalMass
    {divisor : ℕ} (hDivisor : 0 < divisor) :
    ((Nat.totient divisor : ℝ) / (divisor : ℝ) ^ 2) *
        factoredReciprocalMass divisor.primeFactors =
      (divisor : ℝ)⁻¹ := by
  rw [factoredReciprocalMass_primeFactors hDivisor]
  have hDivisorReal : (divisor : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hDivisor.ne'
  have hTotientReal : (Nat.totient divisor : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt (Nat.totient_pos.mpr hDivisor))
  field_simp

lemma abs_weighted_transform_sq_sub_ideal_sq_le
    {level wModulus divisor : ℕ} {constant : ℝ}
    (hW : 0 < wModulus) (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (hDivisor : divisor ∈
      wCoprimeSquarefreeDivisorSupport level wModulus) :
    |((Nat.totient divisor : ℝ) / (divisor : ℝ) ^ 2) *
          coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) (wModulus * divisor) ^ 2 -
        ((Nat.totient divisor : ℝ) / (divisor : ℝ) ^ 2) *
          idealCoprimeTransform wModulus divisor ^ 2| ≤
      (constant +
          2 * ((wModulus : ℝ) / Nat.totient wModulus)) *
        (divisor : ℝ)⁻¹ *
          |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
              (level / divisor) (wModulus * divisor) -
            idealCoprimeTransform wModulus divisor| := by
  let transform :=
    coprimeMoebiusLogTransform ((level : ℝ) / divisor)
      (level / divisor) (wModulus * divisor)
  let ideal := idealCoprimeTransform wModulus divisor
  let mass := factoredReciprocalMass divisor.primeFactors
  let coefficient := (wModulus : ℝ) / Nat.totient wModulus
  let weight := (Nat.totient divisor : ℝ) / (divisor : ℝ) ^ 2
  have hData := mem_wCoprimeSquarefreeDivisorSupport.mp hDivisor
  have hDivisorPositive := (mem_divisorSupport.mp hData.1).1
  have hCoefficient : 0 ≤ coefficient := by
    unfold coefficient
    positivity
  have hWeight : 0 ≤ weight := by
    unfold weight
    positivity
  have hMass : 0 ≤ mass := factoredReciprocalMass_nonnegative _
  have hTransformBound : |transform| ≤ (constant + coefficient) * mass := by
    exact abs_varyingTransform_le_factoredMass hW hConstant hEnvelope hDivisor
  have hIdealAbs : |ideal| = coefficient * mass := by
    exact abs_idealCoprimeTransform_eq_factoredMass hW hDivisor
  have hSumBound :
      |transform + ideal| ≤ (constant + 2 * coefficient) * mass := by
    calc
      |transform + ideal| ≤ |transform| + |ideal| := abs_add_le _ _
      _ ≤ (constant + coefficient) * mass + coefficient * mass := by
        rw [hIdealAbs]
        exact add_le_add hTransformBound le_rfl
      _ = (constant + 2 * coefficient) * mass := by ring
  have hWeightMass : weight * mass = (divisor : ℝ)⁻¹ := by
    exact totientWeight_mul_factoredReciprocalMass hDivisorPositive
  change |weight * transform ^ 2 - weight * ideal ^ 2| ≤
    (constant + 2 * coefficient) * (divisor : ℝ)⁻¹ *
      |transform - ideal|
  calc
    |weight * transform ^ 2 - weight * ideal ^ 2| =
        weight * |transform - ideal| * |transform + ideal| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hWeight]
      have hSquares : transform ^ 2 - ideal ^ 2 =
          (transform - ideal) * (transform + ideal) := by ring
      rw [hSquares, abs_mul]
      ring
    _ ≤ weight * |transform - ideal| *
        ((constant + 2 * coefficient) * mass) :=
      mul_le_mul_of_nonneg_left hSumBound
        (mul_nonneg hWeight (abs_nonneg _))
    _ = (constant + 2 * coefficient) * (divisor : ℝ)⁻¹ *
        |transform - ideal| := by
      rw [← hWeightMass]
      ring

theorem abs_oneFormSelbergFactor_sub_eulerModel_le
    {wModulus : ℕ} (hW : 0 < wModulus) {constant : ℝ}
    (hConstant : 0 ≤ constant)
    (hEnvelope : ∀ bound : ℕ,
      fixedModulusTransformErrorEnvelope wModulus bound ≤ constant)
    (level : ℕ) :
    |oneFormSelbergFactor level wModulus -
        oneFormSelbergEulerModel level wModulus| ≤
      (constant +
          2 * ((wModulus : ℝ) / Nat.totient wModulus)) *
        varyingTransformIdealErrorMass level wModulus := by
  rw [oneFormSelbergFactor_eq_coprimeTransformDiagonal,
    ← sum_ideal_diagonal_terms_eq_eulerModel hW,
    ← Finset.sum_sub_distrib]
  calc
    |∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
        (((Nat.totient divisor : ℝ) / (divisor : ℝ) ^ 2) *
            coprimeMoebiusLogTransform ((level : ℝ) / divisor)
              (level / divisor) (wModulus * divisor) ^ 2 -
          ((Nat.totient divisor : ℝ) / (divisor : ℝ) ^ 2) *
            idealCoprimeTransform wModulus divisor ^ 2)| ≤
        ∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
          |((Nat.totient divisor : ℝ) / (divisor : ℝ) ^ 2) *
              coprimeMoebiusLogTransform ((level : ℝ) / divisor)
                (level / divisor) (wModulus * divisor) ^ 2 -
            ((Nat.totient divisor : ℝ) / (divisor : ℝ) ^ 2) *
              idealCoprimeTransform wModulus divisor ^ 2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ divisor ∈ wCoprimeSquarefreeDivisorSupport level wModulus,
        (constant +
            2 * ((wModulus : ℝ) / Nat.totient wModulus)) *
          (divisor : ℝ)⁻¹ *
            |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
                (level / divisor) (wModulus * divisor) -
              idealCoprimeTransform wModulus divisor| := by
      apply Finset.sum_le_sum
      intro divisor hDivisor
      exact abs_weighted_transform_sq_sub_ideal_sq_le
        hW hConstant hEnvelope hDivisor
    _ = (constant +
          2 * ((wModulus : ℝ) / Nat.totient wModulus)) *
        varyingTransformIdealErrorMass level wModulus := by
      unfold varyingTransformIdealErrorMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro divisor hDivisor
      ring

theorem tendsto_abs_oneFormSelbergFactor_sub_eulerModel_div_log
    (wModulus : ℕ) [NeZero wModulus] :
    Tendsto
      (fun level : ℕ =>
        |oneFormSelbergFactor level wModulus -
            oneFormSelbergEulerModel level wModulus| /
          Real.log level)
      atTop (𝓝 0) := by
  have hW : 0 < wModulus := NeZero.pos wModulus
  obtain ⟨constant, hConstant, hEnvelope⟩ :=
    exists_fixedModulusTransformErrorEnvelope_bound wModulus
  let multiplier :=
    constant + 2 * ((wModulus : ℝ) / Nat.totient wModulus)
  have hMultiplier : 0 ≤ multiplier := by
    unfold multiplier
    positivity
  have hUpper :
      Tendsto
        (fun level : ℕ =>
          multiplier *
            (varyingTransformIdealErrorMass level wModulus /
              Real.log level))
        atTop (𝓝 0) := by
    simpa using
      (tendsto_varyingTransformIdealErrorMass_div_log wModulus).const_mul
        multiplier
  apply squeeze_zero'
  · filter_upwards
      [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop 0)] with level hLog
    exact div_nonneg (abs_nonneg _) hLog.le
  · filter_upwards
      [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_gt_atTop 0)] with level hLog
    calc
      |oneFormSelbergFactor level wModulus -
            oneFormSelbergEulerModel level wModulus| /
          Real.log level ≤
        (multiplier * varyingTransformIdealErrorMass level wModulus) /
          Real.log level :=
        div_le_div_of_nonneg_right
          (abs_oneFormSelbergFactor_sub_eulerModel_le
            hW hConstant hEnvelope level) hLog.le
      _ = multiplier *
          (varyingTransformIdealErrorMass level wModulus /
            Real.log level) := by ring
  · exact hUpper

theorem tendsto_oneFormSelbergFactor_sub_eulerModel_div_log
    (wModulus : ℕ) [NeZero wModulus] :
    Tendsto
      (fun level : ℕ =>
        (oneFormSelbergFactor level wModulus -
            oneFormSelbergEulerModel level wModulus) /
          Real.log level)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply
    (tendsto_abs_oneFormSelbergFactor_sub_eulerModel_div_log wModulus).congr'
  filter_upwards
    [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 0)] with level hLog
  change 0 < Real.log (level : ℝ) at hLog
  change
    |oneFormSelbergFactor level wModulus -
          oneFormSelbergEulerModel level wModulus| /
        Real.log level =
      |(oneFormSelbergFactor level wModulus -
          oneFormSelbergEulerModel level wModulus) /
        Real.log level|
  rw [abs_div, abs_of_pos hLog]

theorem tendsto_majorantNormalizer_mul_oneFormSelbergFactor
    {wModulus : ℕ} (hW : 0 < wModulus) :
    Tendsto
      (fun level : ℕ =>
        majorantNormalizer wModulus level *
          oneFormSelbergFactor level wModulus)
      atTop (𝓝 1) := by
  letI : NeZero wModulus := ⟨hW.ne'⟩
  have hDifference :
      Tendsto
        (fun level : ℕ =>
          ((Nat.totient wModulus : ℝ) / wModulus) *
            ((oneFormSelbergFactor level wModulus -
                oneFormSelbergEulerModel level wModulus) /
              Real.log level))
        atTop (𝓝 0) := by
    simpa using
      (tendsto_oneFormSelbergFactor_sub_eulerModel_div_log
        wModulus).const_mul
          ((Nat.totient wModulus : ℝ) / wModulus)
  have hScaledDifference :
      Tendsto
        (fun level : ℕ =>
          majorantNormalizer wModulus level *
            (oneFormSelbergFactor level wModulus -
              oneFormSelbergEulerModel level wModulus))
        atTop (𝓝 0) := by
    apply hDifference.congr'
    exact Eventually.of_forall fun level => by
      change ((Nat.totient wModulus : ℝ) / wModulus) *
          ((oneFormSelbergFactor level wModulus -
              oneFormSelbergEulerModel level wModulus) / Real.log level) =
        majorantNormalizer wModulus level *
          (oneFormSelbergFactor level wModulus -
            oneFormSelbergEulerModel level wModulus)
      unfold majorantNormalizer
      ring
  have hCombined :
      Tendsto
        (fun level : ℕ =>
          majorantNormalizer wModulus level *
              (oneFormSelbergFactor level wModulus -
                oneFormSelbergEulerModel level wModulus) +
            majorantNormalizer wModulus level *
              oneFormSelbergEulerModel level wModulus)
        atTop (𝓝 1) := by
    simpa using hScaledDifference.add
      (tendsto_majorantNormalizer_mul_oneFormSelbergEulerModel hW)
  apply hCombined.congr'
  exact Eventually.of_forall fun level => by
    change majorantNormalizer wModulus level *
          (oneFormSelbergFactor level wModulus -
            oneFormSelbergEulerModel level wModulus) +
        majorantNormalizer wModulus level *
          oneFormSelbergEulerModel level wModulus =
      majorantNormalizer wModulus level *
        oneFormSelbergFactor level wModulus
    ring

end Submission.SieveSelbergDiagonalComparison
