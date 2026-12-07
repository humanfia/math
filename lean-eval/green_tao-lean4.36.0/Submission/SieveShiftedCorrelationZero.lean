import Submission.SieveShiftedCorrelationScaling

open scoped BigOperators Topology

namespace Submission.SieveShiftedCorrelationZero

open Filter Finset
open Submission.RelativeSzemeredi
open Submission.SieveMajorant
open Submission.SieveShiftedCorrelationEnvelope
open Submission.SieveShiftedCorrelationScaling
open Submission.SieveShiftedEulerEvenMoment
open Submission.SieveShiftedEulerPairProduct
open Submission.SieveShiftedEulerPoweredSmallness
open Submission.SieveShiftedEulerZeroDecay
open Submission.SieveSignedPrimeOuter

lemma sieveExponent_mul_shiftedPairEulerPoweredZeroSecondMomentExponent_lt_one
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {terms : ℕ} (hTerms : 2 ≤ terms)
    (hTermsBudget : terms ≤
      (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount) :
    sieveExponent length hLength density hDensity hDensityUpper *
        (shiftedPairEulerZeroMomentExponent terms
          (shiftedOrderedDistinctPairCount terms * 2) : ℕ) < 1 := by
  let budget := relativeBudget length hLength density hDensity hDensityUpper
  have hTermsComplexity : terms <
      sieveComplexity length hLength density hDensity hDensityUpper := by
    change terms ≤ budget.correlationTermCount at hTermsBudget
    change terms < 1 + (budget.variableCount + budget.formCount +
      budget.coefficientBound + budget.correlationTermCount +
      budget.momentOrder + budget.momentValueBound)
    omega
  have hTwoComplexity : 2 <
      sieveComplexity length hLength density hDensity hDensityUpper := by
    have hCorrelation : 2 ≤ budget.correlationTermCount := by
      change terms ≤ budget.correlationTermCount at hTermsBudget
      omega
    change 2 < 1 + (budget.variableCount + budget.formCount +
      budget.coefficientBound + budget.correlationTermCount +
      budget.momentOrder + budget.momentValueBound)
    omega
  exact
    sieveExponent_mul_shiftedPairEulerPoweredZeroMomentExponent_lt_one_of_lt_complexity
      length hLength density hDensity hDensityUpper hTermsComplexity hTwoComplexity

theorem tendsto_shiftedPairPoweredEuler_zero_sq_div_ambient_sieveExponent
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {terms : ℕ} (hTerms : 2 ≤ terms)
    (hTermsBudget : terms ≤
      (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount) :
    Tendsto (fun ambient : ℕ =>
      shiftedPairPoweredEulerEnvelope
          (sieveLevel
            (sieveExponent length hLength density hDensity hDensityUpper) ambient)
          terms (0 : ZMod ambient) ^ 2 /
        ambient) atTop (𝓝 0) := by
  have hSmall :=
    sieveExponent_mul_shiftedPairEulerPoweredZeroSecondMomentExponent_lt_one
      length hLength density hDensity hDensityUpper hTerms hTermsBudget
  simpa only [shiftedPairPoweredEulerEnvelope, pow_mul] using
    (tendsto_shiftedPairEvenEuler_zeroMoment_div_ambient terms
      (shiftedOrderedDistinctPairCount terms * 2)
      (sieveExponent_pos length hLength density hDensity hDensityUpper) hSmall)

theorem tendsto_shiftedCorrelationEuler_zero_sq_div_ambient
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    Tendsto (fun ambient : ℕ =>
      shiftedCorrelationEulerEnvelope
          (sieveLevel
            (sieveExponent length hLength density hDensity hDensityUpper) ambient)
          (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
          (0 : ZMod ambient) ^ 2 /
        ambient) atTop (𝓝 0) := by
  let termBound :=
    (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
  let support := Icc 2 termBound
  let powered := fun (terms ambient : ℕ) =>
    shiftedPairPoweredEulerEnvelope
      (sieveLevel
        (sieveExponent length hLength density hDensity hDensityUpper) ambient)
      terms (0 : ZMod ambient)
  have hEach : ∀ terms ∈ support,
      Tendsto (fun ambient : ℕ => powered terms ambient ^ 2 / ambient)
        atTop (𝓝 0) := by
    intro terms hTerms
    have hBounds : 2 ≤ terms ∧ terms ≤ termBound := by
      simpa only [support, Finset.mem_Icc] using hTerms
    exact tendsto_shiftedPairPoweredEuler_zero_sq_div_ambient_sieveExponent
      length hLength density hDensity hDensityUpper hBounds.1
      (by simpa only [termBound] using hBounds.2)
  have hUpperTendsto : Tendsto (fun ambient : ℕ =>
      (support.card : ℝ) *
        ∑ terms ∈ support, powered terms ambient ^ 2 / ambient) atTop (𝓝 0) := by
    have hSum := tendsto_finsetSum support fun terms hTerms => hEach terms hTerms
    simpa using hSum.const_mul (support.card : ℝ)
  refine squeeze_zero' ?_ ?_ hUpperTendsto
  · filter_upwards [eventually_ge_atTop 1] with ambient hAmbient
    exact div_nonneg
      (sq_nonneg (shiftedCorrelationEulerEnvelope
        (sieveLevel
          (sieveExponent length hLength density hDensity hDensityUpper) ambient)
        termBound (0 : ZMod ambient))) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with ambient hAmbient
    have hPower := pow_sum_le_card_mul_sum_pow
      (s := support) (f := fun terms => powered terms ambient)
      (fun terms hTerms =>
        shiftedPairPoweredEulerEnvelope_nonnegative _ terms (0 : ZMod ambient)) 1
    have hRaw : shiftedCorrelationEulerEnvelope
        (sieveLevel
          (sieveExponent length hLength density hDensity hDensityUpper) ambient)
        termBound (0 : ZMod ambient) = ∑ terms ∈ support, powered terms ambient := by
      rfl
    rw [hRaw]
    calc
      (∑ terms ∈ support, powered terms ambient) ^ 2 / (ambient : ℝ) ≤
        ((support.card : ℝ) *
          ∑ terms ∈ support, powered terms ambient ^ 2) / ambient :=
            div_le_div_of_nonneg_right (by simpa using hPower) (by positivity)
      _ = (support.card : ℝ) *
          ∑ terms ∈ support, powered terms ambient ^ 2 / ambient := by
            rw [← Finset.sum_div]
            ring

theorem tendsto_shiftedCorrelationWitness_zero_sq_div_ambient
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    Tendsto (fun ambient : ℕ =>
      shiftedCorrelationWitness
          (sieveLevel
            (sieveExponent length hLength density hDensity hDensityUpper) ambient)
          (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
          (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
          (0 : ZMod ambient) ^ 2 /
        ambient) atTop (𝓝 0) := by
  let termBound :=
    (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
  let momentBound :=
    (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
  let scale := shiftedCorrelationEulerScale termBound momentBound
  let raw := fun ambient : ℕ =>
    shiftedCorrelationEulerEnvelope
      (sieveLevel
        (sieveExponent length hLength density hDensity hDensityUpper) ambient)
      termBound (0 : ZMod ambient)
  have hRaw : Tendsto (fun ambient : ℕ => raw ambient ^ 2 / ambient)
      atTop (𝓝 0) := by
    exact tendsto_shiftedCorrelationEuler_zero_sq_div_ambient
      length hLength density hDensity hDensityUpper
  have hAmbientCast : Tendsto (fun ambient : ℕ => (ambient : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hConstant : Tendsto (fun ambient : ℕ => (8 : ℝ) / ambient)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hAmbientCast
  have hUpperTendsto : Tendsto (fun ambient : ℕ =>
      (8 : ℝ) / ambient + 2 * scale ^ 2 * (raw ambient ^ 2 / ambient))
      atTop (𝓝 0) := by
    simpa using hConstant.add (hRaw.const_mul (2 * scale ^ 2))
  apply squeeze_zero'
  · filter_upwards [eventually_ge_atTop 1] with ambient hAmbient
    exact div_nonneg
      (sq_nonneg (shiftedCorrelationWitness
        (sieveLevel
          (sieveExponent length hLength density hDensity hDensityUpper) ambient)
        termBound momentBound (0 : ZMod ambient))) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with ambient hAmbient
    have hScaleNonnegative : 0 ≤ scale := by
      exact (shiftedCorrelationEulerScale_pos termBound momentBound).le
    have hRawNonnegative : 0 ≤ raw ambient :=
      shiftedCorrelationEulerEnvelope_nonnegative _ termBound (0 : ZMod ambient)
    have hPower := add_pow_le (show (0 : ℝ) ≤ 2 by norm_num)
      (mul_nonneg hScaleNonnegative hRawNonnegative) 2
    change (2 + scale * raw ambient) ^ 2 / (ambient : ℝ) ≤ _
    calc
      (2 + scale * raw ambient) ^ 2 / (ambient : ℝ) ≤
          (2 * (2 ^ 2 + (scale * raw ambient) ^ 2)) / ambient :=
        div_le_div_of_nonneg_right (by simpa using hPower) (by positivity)
      _ = (8 : ℝ) / ambient +
          2 * scale ^ 2 * (raw ambient ^ 2 / ambient) := by ring
  · exact hUpperTendsto

theorem eventually_shiftedCorrelationWitness_zero_le_sqrt
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1) :
    ∀ᶠ ambient : ℕ in atTop,
      shiftedCorrelationWitness
          (sieveLevel
            (sieveExponent length hLength density hDensity hDensityUpper) ambient)
          (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
          (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
          (0 : ZMod ambient) ≤ Real.sqrt ambient := by
  have hZero := tendsto_shiftedCorrelationWitness_zero_sq_div_ambient
    length hLength density hDensity hDensityUpper
  have hSmall : ∀ᶠ ambient : ℕ in atTop,
      shiftedCorrelationWitness
          (sieveLevel
            (sieveExponent length hLength density hDensity hDensityUpper) ambient)
          (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
          (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
          (0 : ZMod ambient) ^ 2 /
        ambient < 1 :=
    (tendsto_order.1 hZero).2 1 zero_lt_one
  filter_upwards [eventually_ge_atTop 1, hSmall] with ambient hAmbient hSmall
  have hSquare : shiftedCorrelationWitness
        (sieveLevel
          (sieveExponent length hLength density hDensity hDensityUpper) ambient)
        (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
        (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
        (0 : ZMod ambient) ^ 2 ≤ (ambient : ℝ) := by
    rw [div_lt_one (by positivity)] at hSmall
    exact hSmall.le
  rw [Real.le_sqrt
    (shiftedCorrelationWitness_nonnegative _ _ _ (0 : ZMod ambient)) (by positivity)]
  exact hSquare

end Submission.SieveShiftedCorrelationZero
