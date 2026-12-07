import Submission.SieveShiftedCoprimeCorrelationMoment
import Submission.SieveShiftedCorrelationZero

open scoped BigOperators Topology

namespace Submission.SieveShiftedCoprimeCorrelationZero

open Filter Finset
open Submission.RelativeSzemeredi
open Submission.SieveAllocationPrimewiseBound
open Submission.SieveMajorant
open Submission.SievePrimorialTransformEnvelope
open Submission.SieveShiftedCoprimeCenteredAggregate
open Submission.SieveShiftedCoprimeCenteredEnvelope
open Submission.SieveShiftedCoprimeCenteredProduct
open Submission.SieveShiftedCoprimeCenteredZero
open Submission.SieveShiftedCoprimeCorrelationLocal
open Submission.SieveShiftedCoprimeCorrelationMoment
open Submission.SieveShiftedCorrelationScaling
open Submission.SieveShiftedCorrelationZero
open Submission.SieveShiftedEulerMomentExpansion
open Submission.SieveShiftedEulerPairProduct
open Submission.SieveShiftedEulerPoweredSmallness
open Submission.SieveShiftedEulerZeroDecay
open Submission.SieveSignedPrimeOuter

theorem tendsto_normalizedCoprimeShiftedCollisionWitness_zero_sq_div_ambient
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    (cutoff : ℕ) {terms : ℕ} (hTerms : 2 ≤ terms)
    (hTermsBudget : terms ≤
      (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount) :
    Tendsto (fun ambient : ℕ =>
      normalizedCoprimeShiftedCollisionWitness cutoff
          (sieveLevel
            (sieveExponent length hLength density hDensity hDensityUpper) ambient)
          terms (0 : ZMod ambient) ^ 2 /
        ambient) atTop (𝓝 0) := by
  let exponent := sieveExponent length hLength density hDensity hDensityUpper
  let level := fun ambient : ℕ => sieveLevel exponent ambient
  let power := shiftedOrderedDistinctPairCount terms
  let kernel := normalizedAllocationFixedKernel (primorial cutoff)
    (primorialTransformEnvelopeConstant cutoff)
  have hSmall :=
    sieveExponent_mul_shiftedPairEulerPoweredZeroSecondMomentExponent_lt_one
      length hLength density hDensity hDensityUpper hTerms hTermsBudget
  have hUnfiltered := tendsto_shiftedPairEuler_zeroMoment_div_ambient
    terms (power * 2)
      (sieveExponent_pos length hLength density hDensity hDensityUpper) hSmall
  have hFiltered : Tendsto (fun ambient : ℕ =>
      shiftedPairNaturalEulerProduct terms
          (coprimeAssignmentPrimeRange cutoff (level ambient) terms) 0 ^
          (power * 2) / ambient) atTop (𝓝 0) := by
    apply squeeze_zero'
    · exact Eventually.of_forall fun ambient => div_nonneg
        (pow_nonneg (shiftedPairNaturalEulerProduct_nonnegative terms _ 0) _)
        (Nat.cast_nonneg ambient)
    · exact Eventually.of_forall fun ambient =>
        div_le_div_of_nonneg_right
          (pow_le_pow_left₀
            (shiftedPairNaturalEulerProduct_nonnegative terms _ 0)
            (shiftedPairNaturalEulerProduct_mono_support terms 0 <| by
              intro prime hPrime
              exact (mem_coprimeAssignmentPrimeRange.mp hPrime).1)
            (power * 2))
          (Nat.cast_nonneg ambient)
    · exact hUnfiltered
  have hUpperTendsto : Tendsto (fun ambient : ℕ =>
      (4 * kernel ^ terms) ^ 2 *
        (shiftedPairNaturalEulerProduct terms
            (coprimeAssignmentPrimeRange cutoff (level ambient) terms) 0 ^
            (power * 2) / ambient)) atTop (𝓝 0) := by
    simpa using hFiltered.const_mul ((4 * kernel ^ terms) ^ 2)
  refine squeeze_zero' ?_ ?_ hUpperTendsto
  · filter_upwards [eventually_ge_atTop 1] with ambient hAmbient
    exact div_nonneg
      (sq_nonneg (normalizedCoprimeShiftedCollisionWitness
        cutoff (level ambient) terms (0 : ZMod ambient))) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with ambient hAmbient
    let natural := shiftedPairNaturalEulerProduct terms
      (coprimeAssignmentPrimeRange cutoff (level ambient) terms) 0
    have hKernel : 0 ≤ kernel ^ terms := pow_nonneg
      (normalizedAllocationFixedKernel_nonnegative
        (primorial cutoff) (primorialTransformEnvelopeConstant cutoff)) terms
    have hNatural : 0 ≤ natural :=
      shiftedPairNaturalEulerProduct_nonnegative terms _ 0
    have hWitness : normalizedCoprimeShiftedCollisionWitness
        cutoff (level ambient) terms (0 : ZMod ambient) ≤
      4 * kernel ^ terms * natural ^ power := by
      calc
        normalizedCoprimeShiftedCollisionWitness
            cutoff (level ambient) terms (0 : ZMod ambient) =
          4 * kernel ^ terms * (natural ^ power - 1) := by
            unfold normalizedCoprimeShiftedCollisionWitness
              coprimeShiftedPairCenteredPoweredEnvelope
            simp only [neg_zero, ZMod.val_zero]
            dsimp only [kernel, natural, power]
            ring
        _ ≤ 4 * kernel ^ terms * natural ^ power := by
          exact mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num))
            (mul_nonneg (by norm_num) hKernel)
    have hSquare := pow_le_pow_left₀
      (normalizedCoprimeShiftedCollisionWitness_nonnegative
        cutoff (level ambient) terms (0 : ZMod ambient)) hWitness 2
    calc
      normalizedCoprimeShiftedCollisionWitness
          cutoff (level ambient) terms (0 : ZMod ambient) ^ 2 /
          (ambient : ℝ) ≤
        ((4 * kernel ^ terms * natural ^ power) ^ 2) / ambient :=
        div_le_div_of_nonneg_right hSquare (by positivity)
      _ = (4 * kernel ^ terms) ^ 2 *
          (natural ^ (power * 2) / ambient) := by
        rw [mul_pow, pow_mul]
        ring

theorem tendsto_normalizedCoprimeShiftedCollisionEnvelope_zero_sq_div_ambient
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    (cutoff : ℕ) :
    Tendsto (fun ambient : ℕ =>
      normalizedCoprimeShiftedCollisionEnvelope cutoff
          (sieveLevel
            (sieveExponent length hLength density hDensity hDensityUpper) ambient)
          (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
          (0 : ZMod ambient) ^ 2 / ambient) atTop (𝓝 0) := by
  let termBound :=
    (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
  let support := Icc 2 termBound
  let powered := fun (terms ambient : ℕ) =>
    normalizedCoprimeShiftedCollisionWitness cutoff
      (sieveLevel
        (sieveExponent length hLength density hDensity hDensityUpper) ambient)
      terms (0 : ZMod ambient)
  have hEach : ∀ terms ∈ support,
      Tendsto (fun ambient : ℕ => powered terms ambient ^ 2 / ambient)
        atTop (𝓝 0) := by
    intro terms hTerms
    have hBounds : 2 ≤ terms ∧ terms ≤ termBound := by
      simpa only [support, Finset.mem_Icc] using hTerms
    exact tendsto_normalizedCoprimeShiftedCollisionWitness_zero_sq_div_ambient
      length hLength density hDensity hDensityUpper cutoff hBounds.1
      (by simpa only [termBound] using hBounds.2)
  have hUpperTendsto : Tendsto (fun ambient : ℕ =>
      (support.card : ℝ) *
        ∑ terms ∈ support, powered terms ambient ^ 2 / ambient) atTop (𝓝 0) := by
    have hSum := tendsto_finsetSum support fun terms hTerms => hEach terms hTerms
    simpa using hSum.const_mul (support.card : ℝ)
  refine squeeze_zero' ?_ ?_ hUpperTendsto
  · filter_upwards [eventually_ge_atTop 1] with ambient hAmbient
    exact div_nonneg (sq_nonneg _) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with ambient hAmbient
    have hPower := pow_sum_le_card_mul_sum_pow
      (s := support) (f := fun terms => powered terms ambient)
      (fun terms hTerms =>
        normalizedCoprimeShiftedCollisionWitness_nonnegative cutoff _ terms _) 1
    change (∑ terms ∈ support, powered terms ambient) ^ 2 / (ambient : ℝ) ≤ _
    calc
      (∑ terms ∈ support, powered terms ambient) ^ 2 / (ambient : ℝ) ≤
        ((support.card : ℝ) *
          ∑ terms ∈ support, powered terms ambient ^ 2) / ambient :=
        div_le_div_of_nonneg_right (by simpa using hPower) (by positivity)
      _ = (support.card : ℝ) *
          ∑ terms ∈ support, powered terms ambient ^ 2 / ambient := by
        rw [← Finset.sum_div]
        ring

theorem tendsto_shiftedCoprimeCorrelationWitness_zero_sq_div_ambient
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    (cutoff : ℕ) :
    Tendsto (fun ambient : ℕ =>
      shiftedCoprimeCorrelationWitness cutoff
          (sieveLevel
            (sieveExponent length hLength density hDensity hDensityUpper) ambient)
          (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
          (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
          (0 : ZMod ambient) ^ 2 / ambient) atTop (𝓝 0) := by
  have hOld := tendsto_shiftedCorrelationWitness_zero_sq_div_ambient
    length hLength density hDensity hDensityUpper
  have hAggregate :=
    tendsto_normalizedCoprimeShiftedCollisionEnvelope_zero_sq_div_ambient
      length hLength density hDensity hDensityUpper cutoff
  have hUpperTendsto : Tendsto (fun ambient : ℕ =>
      2 * (shiftedCorrelationWitness
            (sieveLevel
              (sieveExponent length hLength density hDensity hDensityUpper) ambient)
            (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
            (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
            (0 : ZMod ambient) ^ 2 / ambient +
          normalizedCoprimeShiftedCollisionEnvelope cutoff
            (sieveLevel
              (sieveExponent length hLength density hDensity hDensityUpper) ambient)
            (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
            (0 : ZMod ambient) ^ 2 / ambient)) atTop (𝓝 0) := by
    simpa using (hOld.add hAggregate).const_mul 2
  refine squeeze_zero' ?_ ?_ hUpperTendsto
  · filter_upwards [eventually_ge_atTop 1] with ambient hAmbient
    exact div_nonneg (sq_nonneg _) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with ambient hAmbient
    let level := sieveLevel
      (sieveExponent length hLength density hDensity hDensityUpper) ambient
    let termBound :=
      (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
    let momentBound :=
      (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
    have hBase := shiftedCoprimeCorrelationBaseWitness_le
      level termBound momentBound (0 : ZMod ambient)
    have hBaseNonnegative := shiftedCoprimeCorrelationBaseWitness_nonnegative
      level termBound momentBound (0 : ZMod ambient)
    have hPower := add_pow_le hBaseNonnegative
      (normalizedCoprimeShiftedCollisionEnvelope_nonnegative
        cutoff level termBound (0 : ZMod ambient)) 2
    change (shiftedCoprimeCorrelationBaseWitness level termBound momentBound
        (0 : ZMod ambient) +
      normalizedCoprimeShiftedCollisionEnvelope cutoff level termBound
        (0 : ZMod ambient)) ^ 2 / (ambient : ℝ) ≤ _
    calc
      _ ≤ (2 * (shiftedCoprimeCorrelationBaseWitness level termBound momentBound
            (0 : ZMod ambient) ^ 2 +
          normalizedCoprimeShiftedCollisionEnvelope cutoff level termBound
            (0 : ZMod ambient) ^ 2)) / ambient :=
        div_le_div_of_nonneg_right (by simpa using hPower) (by positivity)
      _ ≤ (2 * (shiftedCorrelationWitness level termBound momentBound
            (0 : ZMod ambient) ^ 2 +
          normalizedCoprimeShiftedCollisionEnvelope cutoff level termBound
            (0 : ZMod ambient) ^ 2)) / ambient := by
        have hBaseSq := pow_le_pow_left₀ hBaseNonnegative hBase 2
        have hSum : shiftedCoprimeCorrelationBaseWitness level termBound momentBound
              (0 : ZMod ambient) ^ 2 +
            normalizedCoprimeShiftedCollisionEnvelope cutoff level termBound
              (0 : ZMod ambient) ^ 2 ≤
          shiftedCorrelationWitness level termBound momentBound
              (0 : ZMod ambient) ^ 2 +
            normalizedCoprimeShiftedCollisionEnvelope cutoff level termBound
              (0 : ZMod ambient) ^ 2 := by
          linarith
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hSum (by norm_num))
          (by positivity)
      _ = 2 * (shiftedCorrelationWitness level termBound momentBound
            (0 : ZMod ambient) ^ 2 / ambient +
          normalizedCoprimeShiftedCollisionEnvelope cutoff level termBound
            (0 : ZMod ambient) ^ 2 / ambient) := by ring

theorem eventually_shiftedCoprimeCorrelationWitness_zero_le_sqrt
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    (cutoff : ℕ) :
    ∀ᶠ ambient : ℕ in atTop,
      shiftedCoprimeCorrelationWitness cutoff
          (sieveLevel
            (sieveExponent length hLength density hDensity hDensityUpper) ambient)
          (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
          (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
          (0 : ZMod ambient) ≤ Real.sqrt ambient := by
  have hZero := tendsto_shiftedCoprimeCorrelationWitness_zero_sq_div_ambient
    length hLength density hDensity hDensityUpper cutoff
  have hSmall := (tendsto_order.1 hZero).2 1 zero_lt_one
  filter_upwards [eventually_ge_atTop 1, hSmall] with ambient hAmbient hSmall
  have hSquare : shiftedCoprimeCorrelationWitness cutoff
        (sieveLevel
          (sieveExponent length hLength density hDensity hDensityUpper) ambient)
        (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
        (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
        (0 : ZMod ambient) ^ 2 ≤ (ambient : ℝ) := by
    rw [div_lt_one (by positivity)] at hSmall
    exact hSmall.le
  rw [Real.le_sqrt
    (shiftedCoprimeCorrelationWitness_nonnegative _ _ _ _ (0 : ZMod ambient))
    (by positivity)]
  exact hSquare

end Submission.SieveShiftedCoprimeCorrelationZero
