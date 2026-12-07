import Submission.SieveSelbergTransformEnvelope

open scoped BigOperators Topology

namespace Submission.SieveSelbergLogConvolution

open Filter Finset Metric
open Submission.SieveSelbergEulerAsymptotic

noncomputable def reciprocalHarmonicConvolution
    (error : ℕ → ℝ) (level : ℕ) : ℝ :=
  ∑ divisor ∈ Icc 1 level,
    (divisor : ℝ)⁻¹ * error (level / divisor)

lemma reciprocalHarmonicConvolution_nonnegative
    {error : ℕ → ℝ} (hError : ∀ bound, 0 ≤ error bound)
    (level : ℕ) :
    0 ≤ reciprocalHarmonicConvolution error level := by
  unfold reciprocalHarmonicConvolution
  apply Finset.sum_nonneg
  intro divisor hDivisor
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg divisor))
    (hError _)

lemma short_quotient_reciprocal_sum_le
    {level cutoff : ℕ} (hLevel : 0 < level) (hCutoff : 0 < cutoff) :
    (∑ divisor ∈ (Icc 1 level).filter
        (fun divisor => ¬cutoff ≤ level / divisor),
      (divisor : ℝ)⁻¹) ≤ cutoff := by
  let shortSupport := (Icc 1 level).filter
    (fun divisor => ¬cutoff ≤ level / divisor)
  have hCard : shortSupport.card ≤ level := by
    calc
      shortSupport.card ≤ (Icc 1 level).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = level := by rw [Nat.card_Icc]; omega
  calc
    (∑ divisor ∈ (Icc 1 level).filter
        (fun divisor => ¬cutoff ≤ level / divisor),
      (divisor : ℝ)⁻¹) =
        ∑ divisor ∈ shortSupport, (divisor : ℝ)⁻¹ := rfl
    _ ≤ ∑ _divisor ∈ shortSupport,
        (cutoff : ℝ) / level := by
      apply Finset.sum_le_sum
      intro divisor hDivisor
      have hData := Finset.mem_filter.mp hDivisor
      have hDivisorPositive := (Finset.mem_Icc.mp hData.1).1
      have hShort : level / divisor < cutoff := Nat.lt_of_not_ge hData.2
      rw [← one_div, div_le_div_iff₀
        (Nat.cast_pos.mpr hDivisorPositive) (Nat.cast_pos.mpr hLevel)]
      norm_num
      exact_mod_cast
        ((Nat.div_lt_iff_lt_mul hDivisorPositive).mp hShort).le
    _ = (shortSupport.card : ℝ) * ((cutoff : ℝ) / level) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (level : ℝ) * ((cutoff : ℝ) / level) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
    _ = cutoff := by
      field_simp

lemma reciprocalHarmonicConvolution_le
    {error : ℕ → ℝ} {constant epsilon : ℝ} {cutoff level : ℕ}
    (hConstant : 0 ≤ constant)
    (hErrorBound : ∀ bound, error bound ≤ constant)
    (hEpsilon : 0 ≤ epsilon)
    (hSmall : ∀ bound, cutoff ≤ bound → error bound ≤ epsilon)
    (hCutoff : 0 < cutoff) (hLevel : 0 < level) :
    reciprocalHarmonicConvolution error level ≤
      epsilon * (harmonic level : ℝ) + constant * cutoff := by
  let support := Icc 1 level
  let isLong : ℕ → Prop := fun divisor => cutoff ≤ level / divisor
  have hSplit :
      reciprocalHarmonicConvolution error level =
        (∑ divisor ∈ support.filter isLong,
          (divisor : ℝ)⁻¹ * error (level / divisor)) +
        ∑ divisor ∈ support.filter (fun divisor => ¬isLong divisor),
          (divisor : ℝ)⁻¹ * error (level / divisor) := by
    unfold reciprocalHarmonicConvolution support
    exact (Finset.sum_filter_add_sum_filter_not (Icc 1 level) isLong
      (fun divisor => (divisor : ℝ)⁻¹ * error (level / divisor))).symm
  rw [hSplit]
  apply add_le_add
  · calc
      (∑ divisor ∈ support.filter isLong,
          (divisor : ℝ)⁻¹ * error (level / divisor)) ≤
        ∑ divisor ∈ support.filter isLong,
          (divisor : ℝ)⁻¹ * epsilon := by
        apply Finset.sum_le_sum
        intro divisor hDivisor
        exact mul_le_mul_of_nonneg_left
          (hSmall _ (Finset.mem_filter.mp hDivisor).2)
          (inv_nonneg.mpr (Nat.cast_nonneg divisor))
      _ ≤ ∑ divisor ∈ support,
          (divisor : ℝ)⁻¹ * epsilon := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro divisor hDivisor hNot
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg divisor)) hEpsilon
      _ = (∑ divisor ∈ support, (divisor : ℝ)⁻¹) * epsilon := by
        rw [Finset.sum_mul]
      _ = (harmonic level : ℝ) * epsilon := by
        congr 1
        have hHarmonic := harmonic_eq_sum_Icc (n := level)
        have hCast := congrArg (algebraMap ℚ ℝ) hHarmonic
        simpa [support] using hCast.symm
      _ = epsilon * (harmonic level : ℝ) := by ring
  · calc
      (∑ divisor ∈ support.filter (fun divisor => ¬isLong divisor),
          (divisor : ℝ)⁻¹ * error (level / divisor)) ≤
        ∑ divisor ∈ support.filter (fun divisor => ¬isLong divisor),
          (divisor : ℝ)⁻¹ * constant := by
        apply Finset.sum_le_sum
        intro divisor hDivisor
        exact mul_le_mul_of_nonneg_left (hErrorBound _)
          (inv_nonneg.mpr (Nat.cast_nonneg divisor))
      _ = constant *
          (∑ divisor ∈ support.filter (fun divisor => ¬isLong divisor),
            (divisor : ℝ)⁻¹) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro divisor hDivisor
        ring
      _ ≤ constant * cutoff := by
        exact mul_le_mul_of_nonneg_left
          (short_quotient_reciprocal_sum_le hLevel hCutoff) hConstant

theorem tendsto_reciprocalHarmonicConvolution_div_log
    {error : ℕ → ℝ}
    (hErrorNonnegative : ∀ bound, 0 ≤ error bound)
    (hError : Tendsto error atTop (𝓝 0)) :
    Tendsto
      (fun level : ℕ =>
        reciprocalHarmonicConvolution error level / Real.log level)
      atTop (𝓝 0) := by
  have hBounded := Metric.isBounded_range_of_tendsto error hError
  obtain ⟨radius, hRadius⟩ := hBounded.subset_closedBall 0
  let constant := max radius 0
  have hConstant : 0 ≤ constant := le_max_right _ _
  have hErrorBound : ∀ bound, error bound ≤ constant := by
    intro bound
    have hMember := hRadius (Set.mem_range_self bound)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hMember
    exact (le_abs_self _).trans (hMember.trans (le_max_left _ _))
  have hLogAtTop :
      Tendsto (fun level : ℕ => Real.log (level : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hHarmonic :
      Tendsto
        (fun level : ℕ => (harmonic level : ℝ) / Real.log level)
        atTop (𝓝 1) := by
    simpa using tendsto_harmonic_natDiv_div_log (divisor := 1) Nat.zero_lt_one
  rw [tendsto_order]
  constructor
  · intro lower hLower
    filter_upwards [hLogAtTop.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 0] with level hLog hLevel
    exact hLower.trans_le (div_nonneg
      (reciprocalHarmonicConvolution_nonnegative hErrorNonnegative level)
      hLog.le)
  · intro upper hUpper
    let epsilon := upper / 4
    have hEpsilon : 0 < epsilon := div_pos hUpper (by norm_num)
    have hEventuallySmall :
        ∀ᶠ bound : ℕ in atTop, error bound ≤ epsilon := by
      have hMetric := Metric.tendsto_nhds.mp hError epsilon hEpsilon
      filter_upwards [hMetric] with bound hBound
      rw [Real.dist_eq, sub_zero] at hBound
      exact (le_abs_self _).trans hBound.le
    obtain ⟨threshold, hThreshold⟩ := eventually_atTop.mp hEventuallySmall
    let cutoff := threshold + 1
    have hCutoff : 0 < cutoff := Nat.zero_lt_succ threshold
    have hSmall : ∀ bound, cutoff ≤ bound → error bound ≤ epsilon := by
      intro bound hBound
      exact hThreshold bound ((Nat.le_succ threshold).trans hBound)
    have hHarmonicTwo :
        ∀ᶠ level : ℕ in atTop,
          (harmonic level : ℝ) / Real.log level < 2 :=
      (tendsto_order.mp hHarmonic).2 2 one_lt_two
    have hTail :
        Tendsto
          (fun level : ℕ =>
            (constant * cutoff) / Real.log level)
          atTop (𝓝 0) :=
      hLogAtTop.const_div_atTop (constant * cutoff)
    have hTailSmall :
        ∀ᶠ level : ℕ in atTop,
          (constant * cutoff) / Real.log level < upper / 2 :=
      (tendsto_order.mp hTail).2 (upper / 2) (half_pos hUpper)
    filter_upwards [hLogAtTop.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 0, hHarmonicTwo, hTailSmall] with
        level hLog hLevel hHarmonicBound hTailBound
    have hConvolution := reciprocalHarmonicConvolution_le
      hConstant hErrorBound hEpsilon.le hSmall
      hCutoff hLevel
    calc
      reciprocalHarmonicConvolution error level / Real.log level ≤
          (epsilon * (harmonic level : ℝ) + constant * cutoff) /
            Real.log level :=
        div_le_div_of_nonneg_right hConvolution hLog.le
      _ = epsilon * ((harmonic level : ℝ) / Real.log level) +
          (constant * cutoff) / Real.log level := by ring
      _ < epsilon * 2 + upper / 2 :=
        add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left hHarmonicBound.le hEpsilon.le)
          hTailBound
      _ = upper := by
        dsimp [epsilon]
        ring

end Submission.SieveSelbergLogConvolution
