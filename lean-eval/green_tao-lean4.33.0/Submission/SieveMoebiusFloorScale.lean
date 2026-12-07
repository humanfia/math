import Submission.SieveMoebiusScaleError

open scoped BigOperators Topology

namespace Submission.SieveMoebiusFloorScale

open Filter Finset Metric
open Submission.SieveMoebiusScaleError
open Submission.SieveMoebiusSecondNewman
open Submission.SieveSelbergNormalization

lemma real_div_lt_nat_div_add_one
    {level divisor : ℕ} (hDivisor : 0 < divisor) :
    (level : ℝ) / divisor < (level / divisor : ℕ) + 1 := by
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hDivisor)]
  exact_mod_cast
    (Nat.div_lt_iff_lt_mul hDivisor).mp (Nat.lt_succ_self (level / divisor))

lemma abs_log_real_div_floor_ratio_le
    {level divisor : ℕ} (hDivisor : 0 < divisor)
    (hFloor : 0 < level / divisor) :
    |Real.log (((level : ℝ) / divisor) / (level / divisor : ℕ))| ≤
      ((level / divisor : ℕ) : ℝ)⁻¹ := by
  have hFloorReal : 0 < ((level / divisor : ℕ) : ℝ) :=
    Nat.cast_pos.mpr hFloor
  have hFloorLe :
      ((level / divisor : ℕ) : ℝ) ≤ (level : ℝ) / divisor :=
    Nat.cast_div_le
  have hRatioOne :
      1 ≤ ((level : ℝ) / divisor) / (level / divisor : ℕ) := by
    exact (le_div_iff₀ hFloorReal).mpr (by simpa using hFloorLe)
  rw [abs_of_nonneg (Real.log_nonneg hRatioOne)]
  refine (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hRatioOne)).trans ?_
  have hUpper :=
    (real_div_lt_nat_div_add_one (level := level) hDivisor).le
  calc
    (level : ℝ) / divisor / (level / divisor : ℕ) - 1 ≤
        (((level / divisor : ℕ) : ℝ) + 1) /
            (level / divisor : ℕ) - 1 :=
      sub_le_sub_right
        (div_le_div_of_nonneg_right hUpper (le_of_lt hFloorReal)) 1
    _ = ((level / divisor : ℕ) : ℝ)⁻¹ := by
      field_simp
      ring

lemma tendsto_one_add_log_div_atTop :
    Tendsto (fun x : ℝ => (1 + Real.log x) / x) atTop (𝓝 0) := by
  simpa only [one_mul, add_zero, pow_zero, pow_one, add_div, zero_add] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero).add
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)

lemma tendsto_floor_harmonic_envelope
    {divisor : ℕ} (hDivisor : 0 < divisor) :
    Tendsto
      (fun level : ℕ =>
        ((level / divisor : ℕ) : ℝ)⁻¹ *
          (1 + Real.log (level / divisor : ℕ)))
      atTop (𝓝 0) := by
  have hFloorAtTop :
      Tendsto (fun level : ℕ => ((level / divisor : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Nat.tendsto_div_const_atTop hDivisor.ne')
  simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
    tendsto_one_add_log_div_atTop.comp hFloorAtTop

theorem tendsto_coprimeMoebiusLogTransform_floor_scale_sub
    {divisor modulus : ℕ} (hDivisor : 0 < divisor) :
    Tendsto
      (fun level : ℕ =>
        coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) modulus -
          coprimeMoebiusLogTransform (level / divisor : ℕ)
            (level / divisor) modulus)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero'
  · exact Eventually.of_forall fun _ => abs_nonneg _
  · filter_upwards
      [(Nat.tendsto_div_const_atTop hDivisor.ne').eventually
        (eventually_ge_atTop 1)] with level hFloor
    have hDivisorLe : divisor ≤ level := by
      simpa using (Nat.le_div_iff_mul_le hDivisor).mp hFloor
    have hLevel : 0 < level := hDivisor.trans_le hDivisorLe
    calc
      |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) modulus -
          coprimeMoebiusLogTransform (level / divisor : ℕ)
            (level / divisor) modulus| ≤
        |Real.log
            (((level : ℝ) / divisor) / (level / divisor : ℕ))| *
          (1 + Real.log (level / divisor : ℕ)) :=
        abs_coprimeMoebiusLogTransform_sub_scale_le
          (div_ne_zero (Nat.cast_ne_zero.mpr hLevel.ne')
            (Nat.cast_ne_zero.mpr hDivisor.ne'))
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hFloor)) _ _
      _ ≤ ((level / divisor : ℕ) : ℝ)⁻¹ *
          (1 + Real.log (level / divisor : ℕ)) := by
        exact mul_le_mul_of_nonneg_right
          (abs_log_real_div_floor_ratio_le hDivisor hFloor)
          (add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hFloor)))
  · exact tendsto_floor_harmonic_envelope hDivisor

theorem tendsto_coprimeMoebiusLogTransform_floor_scale
    (divisor modulus : ℕ) (hDivisor : 0 < divisor) [NeZero modulus] :
    Tendsto
      (fun level : ℕ =>
        coprimeMoebiusLogTransform ((level : ℝ) / divisor)
          (level / divisor) modulus)
      atTop (𝓝 ((modulus : ℝ) / Nat.totient modulus)) := by
  have hScaleError :=
    tendsto_coprimeMoebiusLogTransform_floor_scale_sub
      (modulus := modulus) hDivisor
  have hNaturalScale :=
    (tendsto_coprimeMoebiusLogTransform modulus).comp
      (Nat.tendsto_div_const_atTop hDivisor.ne')
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
    hScaleError.add hNaturalScale

theorem eventually_uniform_boundedCofactor_floor_scale
    {wModulus cutoff : ℕ} (hW : 0 < wModulus)
    {error : ℝ} (hError : 0 < error) :
    ∀ᶠ level : ℕ in atTop, ∀ divisor ∈ Icc 1 cutoff,
      |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
            (level / divisor) (wModulus * divisor) -
          (wModulus * divisor : ℝ) /
            Nat.totient (wModulus * divisor)| < error := by
  rw [Finset.eventually_all]
  intro divisor hDivisor
  have hDivisorPos := (mem_Icc.mp hDivisor).1
  letI : NeZero (wModulus * divisor) :=
    ⟨Nat.mul_ne_zero hW.ne' (Nat.ne_of_gt hDivisorPos)⟩
  have hLimit := tendsto_coprimeMoebiusLogTransform_floor_scale
    divisor (wModulus * divisor) hDivisorPos
  simpa [Real.dist_eq] using
    (Metric.tendsto_nhds.mp hLimit error hError)

theorem exists_uniform_boundedCofactor_floor_scale_threshold
    {wModulus cutoff : ℕ} (hW : 0 < wModulus)
    {error : ℝ} (hError : 0 < error) :
    ∃ threshold : ℕ, ∀ level : ℕ, threshold ≤ level →
      ∀ divisor ∈ Icc 1 cutoff,
        |coprimeMoebiusLogTransform ((level : ℝ) / divisor)
              (level / divisor) (wModulus * divisor) -
            (wModulus * divisor : ℝ) /
              Nat.totient (wModulus * divisor)| < error := by
  exact eventually_atTop.mp
    (eventually_uniform_boundedCofactor_floor_scale hW hError)

end Submission.SieveMoebiusFloorScale
