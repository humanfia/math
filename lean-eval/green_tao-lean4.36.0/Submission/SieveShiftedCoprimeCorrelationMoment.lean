import Submission.SieveShiftedCoprimeCorrelationLocal
import Submission.SieveShiftedCorrelationScaling

open scoped BigOperators Topology

namespace Submission.SieveShiftedCoprimeCorrelationMoment

open Filter Finset
open Submission.FiniteAverage
open Submission.RelativeSzemeredi
open Submission.SieveMajorant
open Submission.SieveShiftedCoprimeCenteredAggregate
open Submission.SieveShiftedCoprimeCorrelationLocal
open Submission.SieveShiftedCorrelationEnvelope
open Submission.SieveShiftedCorrelationScaling

lemma weighted_add_pow_le
    {first second : ℝ} (hFirst : 0 ≤ first) (hSecond : 0 ≤ second)
    {moment : ℕ} (hMoment : 1 ≤ moment) :
    (first + second) ^ moment ≤
      ((moment : ℝ) / (moment + 1)) *
          (first / ((moment : ℝ) / (moment + 1))) ^ moment +
        (1 / (moment + 1 : ℝ)) *
          (second / (1 / (moment + 1 : ℝ))) ^ moment := by
  let firstWeight : ℝ := (moment : ℝ) / (moment + 1)
  let secondWeight : ℝ := 1 / (moment + 1 : ℝ)
  let weight : Fin 2 → ℝ := fun index =>
    if index = 0 then firstWeight else secondWeight
  let value : Fin 2 → ℝ := fun index =>
    if index = 0 then first / firstWeight else second / secondWeight
  have hMomentReal : (0 : ℝ) < moment := by
    exact_mod_cast (by omega : 0 < moment)
  have hDenominator : (0 : ℝ) < moment + 1 := by positivity
  have hFirstWeight : 0 < firstWeight := div_pos hMomentReal hDenominator
  have hSecondWeight : 0 < secondWeight := div_pos zero_lt_one hDenominator
  have hWeightNonnegative :
      ∀ index ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ weight index := by
    intro index hIndex
    fin_cases index <;> simp [weight, hFirstWeight.le, hSecondWeight.le]
  have hWeightSum : ∑ index : Fin 2, weight index = 1 := by
    rw [Fin.sum_univ_two]
    simp [weight, firstWeight, secondWeight]
    field_simp
  have hValueNonnegative :
      ∀ index ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ value index := by
    intro index hIndex
    fin_cases index
    · simp [value, div_nonneg hFirst hFirstWeight.le]
    · simp [value, div_nonneg hSecond hSecondWeight.le]
  have hConvex := Real.pow_arith_mean_le_arith_mean_pow
    (Finset.univ : Finset (Fin 2)) weight value hWeightNonnegative
      hWeightSum hValueNonnegative moment
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hConvex
  norm_num [weight, value] at hConvex
  have hWeightedSum :
      firstWeight * (first / firstWeight) +
          secondWeight * (second / secondWeight) = first + second := by
    field_simp [hFirstWeight.ne', hSecondWeight.ne']
  rw [hWeightedSum] at hConvex
  simpa only [firstWeight, secondWeight, one_div, div_inv_eq_mul] using hConvex

lemma first_weighted_pow_le_three_mul
    {first : ℝ} (hFirst : 0 ≤ first)
    {moment : ℕ} (hMoment : 1 ≤ moment) :
    ((moment : ℝ) / (moment + 1)) *
        (first / ((moment : ℝ) / (moment + 1))) ^ moment ≤
      3 * first ^ moment := by
  by_cases hFirstZero : first = 0
  · subst first
    simp [zero_pow (Nat.ne_of_gt (by omega : 0 < moment))]
  have hMomentReal : (0 : ℝ) < moment := by
    exact_mod_cast (by omega : 0 < moment)
  have hRatioOne : 1 ≤ (1 + (moment : ℝ)⁻¹) :=
    le_add_of_nonneg_right (inv_nonneg.mpr hMomentReal.le)
  have hCoefficient : (1 + (moment : ℝ)⁻¹) ^ (moment - 1) < 3 := by
    calc
      (1 + (moment : ℝ)⁻¹) ^ (moment - 1) ≤
          (1 + (moment : ℝ)⁻¹) ^ moment :=
        pow_le_pow_right₀ hRatioOne (by omega)
      _ ≤ Real.exp 1 := Real.one_add_inv_pow_le_exp
      _ < 3 := Real.exp_one_lt_three
  have hIdentity :
      ((moment : ℝ) / (moment + 1)) *
          (first / ((moment : ℝ) / (moment + 1))) ^ moment =
        (1 + (moment : ℝ)⁻¹) ^ (moment - 1) * first ^ moment := by
    let firstWeight : ℝ := (moment : ℝ) / (moment + 1)
    have hFirstWeight : 0 < firstWeight :=
      div_pos hMomentReal (by positivity)
    have hPow : firstWeight⁻¹ ^ moment =
        firstWeight⁻¹ ^ (moment - 1) * firstWeight⁻¹ := by
      rw [← pow_succ, Nat.sub_add_cancel hMoment]
    have hInv : firstWeight⁻¹ = 1 + (moment : ℝ)⁻¹ := by
      dsimp only [firstWeight]
      field_simp [hMomentReal.ne']
    change firstWeight * (first / firstWeight) ^ moment = _
    rw [div_eq_mul_inv, mul_pow, hPow, hInv]
    dsimp only [firstWeight]
    field_simp [hFirstWeight.ne']
  rw [hIdentity]
  exact mul_le_mul_of_nonneg_right hCoefficient.le (pow_nonneg hFirst moment)

lemma second_weighted_pow_eq
    {second : ℝ} {moment : ℕ} (hMoment : 1 ≤ moment) :
    (1 / (moment + 1 : ℝ)) *
        (second / (1 / (moment + 1 : ℝ))) ^ moment =
      (moment + 1 : ℝ) ^ (moment - 1) * second ^ moment := by
  let secondWeight : ℝ := 1 / (moment + 1 : ℝ)
  have hSecondWeight : 0 < secondWeight := by positivity
  have hPow : secondWeight⁻¹ ^ moment =
      secondWeight⁻¹ ^ (moment - 1) * secondWeight⁻¹ := by
    rw [← pow_succ, Nat.sub_add_cancel hMoment]
  have hInv : secondWeight⁻¹ = (moment + 1 : ℝ) := by
    dsimp only [secondWeight]
    field_simp
  change secondWeight * (second / secondWeight) ^ moment = _
  rw [div_eq_mul_inv, mul_pow, hPow, hInv]
  dsimp only [secondWeight]
  field_simp [hSecondWeight.ne']

noncomputable def shiftedCoprimeCorrelationBaseWitness
    (level termBound momentBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) : ℝ :=
  2 + shiftedCoprimeCorrelationGenericWitness
    level termBound momentBound difference

lemma shiftedCoprimeCorrelationBaseWitness_nonnegative
    (level termBound momentBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) :
    0 ≤ shiftedCoprimeCorrelationBaseWitness
      level termBound momentBound difference := by
  unfold shiftedCoprimeCorrelationBaseWitness
  exact add_nonneg (by norm_num)
    (shiftedCoprimeCorrelationGenericWitness_nonnegative
      level termBound momentBound difference)

lemma shiftedCoprimeCorrelationBaseWitness_le
    (level termBound momentBound : ℕ) {ambient : ℕ}
    (difference : ZMod ambient) :
    shiftedCoprimeCorrelationBaseWitness level termBound momentBound difference ≤
      shiftedCorrelationWitness level termBound momentBound difference := by
  unfold shiftedCoprimeCorrelationBaseWitness
    shiftedCoprimeCorrelationGenericWitness shiftedCorrelationWitness
  have hRaw := shiftedCorrelationEulerEnvelope_nonnegative
    level termBound difference
  have hScale := (shiftedCorrelationEulerScale_pos termBound momentBound).le
  gcongr
  nlinarith

theorem zmodAverage_shiftedCoprimeCorrelationBaseWitness_pow_le
    {ambient level termBound momentBound moment : ℕ} (hAmbient : 0 < ambient)
    (hMomentPositive : 1 ≤ moment) (hMomentBound : moment ≤ momentBound)
    (hRawMoment : zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedCorrelationEulerEnvelope level termBound difference ^ moment) ≤
      shiftedCorrelationEulerMomentBound termBound moment) :
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedCoprimeCorrelationBaseWitness
          level termBound momentBound difference ^ moment) ≤
      (2 : ℝ) ^ (2 * moment) := by
  have hPointwise : ∀ difference : ZMod ambient,
      shiftedCoprimeCorrelationBaseWitness
          level termBound momentBound difference ^ moment ≤
        shiftedCorrelationWitness
          level termBound momentBound difference ^ moment := by
    intro difference
    exact pow_le_pow_left₀
      (shiftedCoprimeCorrelationBaseWitness_nonnegative
        level termBound momentBound difference)
      (shiftedCoprimeCorrelationBaseWitness_le
        level termBound momentBound difference) moment
  exact (zmodAverage_mono hAmbient hPointwise).trans
    (zmodAverage_shiftedCorrelationWitness_pow_le hAmbient
      hMomentPositive hMomentBound hRawMoment)

theorem zmodAverage_shiftedCoprimeCorrelationWitness_pow_le_weighted
    {ambient cutoff level termBound momentBound moment : ℕ}
    (hAmbient : 0 < ambient) (hMoment : 1 ≤ moment) :
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedCoprimeCorrelationWitness
          cutoff level termBound momentBound difference ^ moment) ≤
      3 * zmodAverage hAmbient (fun difference : ZMod ambient =>
          shiftedCoprimeCorrelationBaseWitness
            level termBound momentBound difference ^ moment) +
        (moment + 1 : ℝ) ^ (moment - 1) *
          zmodAverage hAmbient (fun difference : ZMod ambient =>
            normalizedCoprimeShiftedCollisionEnvelope
              cutoff level termBound difference ^ moment) := by
  have hPointwise : ∀ difference : ZMod ambient,
      shiftedCoprimeCorrelationWitness
          cutoff level termBound momentBound difference ^ moment ≤
        3 * shiftedCoprimeCorrelationBaseWitness
            level termBound momentBound difference ^ moment +
          (moment + 1 : ℝ) ^ (moment - 1) *
            normalizedCoprimeShiftedCollisionEnvelope
              cutoff level termBound difference ^ moment := by
    intro difference
    let first := shiftedCoprimeCorrelationBaseWitness
      level termBound momentBound difference
    let second := normalizedCoprimeShiftedCollisionEnvelope
      cutoff level termBound difference
    have hWeighted := weighted_add_pow_le
      (shiftedCoprimeCorrelationBaseWitness_nonnegative
        level termBound momentBound difference)
      (normalizedCoprimeShiftedCollisionEnvelope_nonnegative
        cutoff level termBound difference) hMoment
    have hFirst := first_weighted_pow_le_three_mul
      (shiftedCoprimeCorrelationBaseWitness_nonnegative
        level termBound momentBound difference) hMoment
    have hSecond := second_weighted_pow_eq (second := second) hMoment
    change (first + second) ^ moment ≤ _
    exact hWeighted.trans <| by rw [hSecond]; linarith
  calc
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedCoprimeCorrelationWitness
          cutoff level termBound momentBound difference ^ moment) ≤
      zmodAverage hAmbient (fun difference : ZMod ambient =>
        3 * shiftedCoprimeCorrelationBaseWitness
            level termBound momentBound difference ^ moment +
          (moment + 1 : ℝ) ^ (moment - 1) *
            normalizedCoprimeShiftedCollisionEnvelope
              cutoff level termBound difference ^ moment) :=
      zmodAverage_mono hAmbient hPointwise
    _ = _ := by
      rw [zmodAverage_add, zmodAverage_smul, zmodAverage_smul]

theorem eventually_eventually_zmodAverage_shiftedCoprimeCorrelationWitness_pow_le_budget
    (length : ℕ) (hLength : 2 ≤ length)
    (density : ℝ) (hDensity : 0 < density) (hDensityUpper : density ≤ 1)
    {moment : ℕ} (hMomentPositive : 1 ≤ moment)
    (hMomentBudget : moment ≤
      (relativeBudget length hLength density hDensity hDensityUpper).momentOrder) :
    ∀ᶠ cutoff : ℕ in atTop, ∀ᶠ ambient : ℕ in atTop,
      ∀ hAmbient : 0 < ambient,
        zmodAverage hAmbient (fun difference : ZMod ambient =>
          shiftedCoprimeCorrelationWitness cutoff
              (sieveLevel
                (sieveExponent length hLength density hDensity hDensityUpper) ambient)
              (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
              (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
              difference ^ moment) ≤
          (relativeBudget length hLength density hDensity hDensityUpper).momentValueBound := by
  let termBound :=
    (relativeBudget length hLength density hDensity hDensityUpper).correlationTermCount
  let momentBound :=
    (relativeBudget length hLength density hDensity hDensityUpper).momentOrder
  let coefficient := (moment + 1 : ℝ) ^ (moment - 1)
  let baseBound := (2 : ℝ) ^ (2 * moment)
  let aggregateTolerance := baseBound / coefficient
  have hCoefficientPositive : 0 < coefficient := by
    dsimp only [coefficient]
    positivity
  have hAggregateTolerancePositive : 0 < aggregateTolerance := by
    exact div_pos (by positivity) hCoefficientPositive
  have hAggregate :=
    eventually_eventually_zmodAverage_normalizedCoprimeShiftedCollisionEnvelope_pow_lt
      length hLength density hDensity hDensityUpper hMomentPositive hMomentBudget
      hAggregateTolerancePositive
  have hRaw := eventually_zmodAverage_shiftedCorrelationEulerEnvelope_pow_le
    length hLength density hDensity hDensityUpper hMomentPositive hMomentBudget
  filter_upwards [hAggregate] with cutoff hAggregate
  filter_upwards [hAggregate, hRaw] with ambient hAggregate hRaw
  intro hAmbient
  let level := sieveLevel
    (sieveExponent length hLength density hDensity hDensityUpper) ambient
  have hBase := zmodAverage_shiftedCoprimeCorrelationBaseWitness_pow_le
    (level := level) (termBound := termBound) (momentBound := momentBound)
    hAmbient hMomentPositive (by simpa only [momentBound] using hMomentBudget)
      (hRaw hAmbient)
  have hWeighted := zmodAverage_shiftedCoprimeCorrelationWitness_pow_le_weighted
    (cutoff := cutoff) (level := level) (termBound := termBound)
    (momentBound := momentBound) hAmbient hMomentPositive
  have hCombined : zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedCoprimeCorrelationWitness
          cutoff level termBound momentBound difference ^ moment) ≤
      4 * baseBound := by
    calc
      zmodAverage hAmbient (fun difference : ZMod ambient =>
          shiftedCoprimeCorrelationWitness
            cutoff level termBound momentBound difference ^ moment) ≤
        3 * zmodAverage hAmbient (fun difference : ZMod ambient =>
            shiftedCoprimeCorrelationBaseWitness
              level termBound momentBound difference ^ moment) +
          coefficient * zmodAverage hAmbient (fun difference : ZMod ambient =>
            normalizedCoprimeShiftedCollisionEnvelope
              cutoff level termBound difference ^ moment) := by
        simpa only [coefficient] using hWeighted
      _ ≤ 3 * baseBound + coefficient * aggregateTolerance := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (by simpa only [baseBound] using hBase) (by norm_num))
          (mul_le_mul_of_nonneg_left
            (by simpa only [termBound, level] using (hAggregate hAmbient).le)
            hCoefficientPositive.le)
      _ = 4 * baseBound := by
        dsimp only [aggregateTolerance]
        field_simp [hCoefficientPositive.ne']
        ring
  have hExponent : 2 * moment + 2 ≤ momentBound * length + 2 := by
    have hMomentBudget' : moment ≤ momentBound := by
      simpa only [momentBound] using hMomentBudget
    have hMul := Nat.mul_le_mul hMomentBudget' hLength
    omega
  have hPower : (2 : ℕ) ^ (2 * moment + 2) ≤
      2 ^ (momentBound * length + 2) :=
    Nat.pow_le_pow_right (by omega) hExponent
  calc
    zmodAverage hAmbient (fun difference : ZMod ambient =>
        shiftedCoprimeCorrelationWitness
          cutoff level termBound momentBound difference ^ moment) ≤
      4 * baseBound := hCombined
    _ = (2 : ℝ) ^ (2 * moment + 2) := by
      dsimp only [baseBound]
      rw [pow_add]
      norm_num
      ring
    _ ≤ (relativeBudget length hLength density hDensity hDensityUpper).momentValueBound := by
      rw [show (relativeBudget length hLength density hDensity hDensityUpper).momentValueBound =
        2 ^ (momentBound * length + 2) by rfl]
      exact_mod_cast hPower

end Submission.SieveShiftedCoprimeCorrelationMoment
