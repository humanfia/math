import Submission.SieveMoebiusNewmanGeneral

namespace Submission.SieveMoebiusSecondNewman

open Complex Filter MeasureTheory Metric Set
open scoped Topology
open Submission.SieveMoebiusLogarithmic
open Submission.SieveMoebiusNewmanGeneral
open Submission.SieveMoebiusPrimitiveLaplace
open Submission.SieveMoebiusPrimitives
open Submission.SieveMoebiusProfileContinuation
open Submission.SieveMoebiusSecondProfile
open Submission.SieveSelbergNormalization
open Submission.SieveMoebiusTauberianLimit
open Submission.SieveMoebiusTimeProfile

noncomputable def primitiveBoundaryValue (modulus : ℕ) : ℂ :=
  (modulus : ℂ) / Nat.totient modulus

noncomputable def primitiveUniformBound
    (modulus : ℕ) [NeZero modulus] : ℝ :=
  Classical.choose (exists_uniform_bound_newmanPrimitive modulus)

lemma primitiveUniformBound_pos
    (modulus : ℕ) [NeZero modulus] :
    0 < primitiveUniformBound modulus :=
  (Classical.choose_spec (exists_uniform_bound_newmanPrimitive modulus)).1

lemma norm_newmanPrimitive_le_uniformBound
    (modulus : ℕ) [NeZero modulus] {time : ℝ} (hTime : 0 ≤ time) :
    ‖newmanPrimitive (coprimeMoebiusTimeProfile modulus) time‖ ≤
      primitiveUniformBound modulus :=
  (Classical.choose_spec (exists_uniform_bound_newmanPrimitive modulus)).2 time hTime

noncomputable def secondNewmanScale
    (modulus : ℕ) [NeZero modulus] : ℝ :=
  primitiveUniformBound modulus + ‖primitiveBoundaryValue modulus‖ + 1

lemma secondNewmanScale_pos
    (modulus : ℕ) [NeZero modulus] :
    0 < secondNewmanScale modulus := by
  unfold secondNewmanScale
  linarith [primitiveUniformBound_pos modulus,
    norm_nonneg (primitiveBoundaryValue modulus)]

noncomputable def centeredPrimitiveProfile
    (modulus : ℕ) [NeZero modulus] (time : ℝ) : ℂ :=
  (newmanPrimitive (coprimeMoebiusTimeProfile modulus) time -
      primitiveBoundaryValue modulus * exp (-time)) /
    secondNewmanScale modulus

noncomputable def centeredPrimitiveContinuation
    (modulus : ℕ) [NeZero modulus] (z : ℂ) : ℂ :=
  (primitiveLaplaceContinuation modulus z -
      primitiveBoundaryValue modulus / (1 + z)) /
    secondNewmanScale modulus

theorem continuous_centeredPrimitiveProfile
    (modulus : ℕ) [NeZero modulus] :
    Continuous (centeredPrimitiveProfile modulus) := by
  unfold centeredPrimitiveProfile
  apply Continuous.div_const
  apply Continuous.sub
  · exact continuous_newmanPrimitive_coprimeMoebiusTimeProfile modulus
  · apply Continuous.mul continuous_const
    fun_prop

theorem norm_centeredPrimitiveProfile_le_one
    (modulus : ℕ) [NeZero modulus] {time : ℝ} (hTime : 0 ≤ time) :
    ‖centeredPrimitiveProfile modulus time‖ ≤ 1 := by
  rw [centeredPrimitiveProfile, norm_div, norm_real, Real.norm_eq_abs,
    abs_of_pos (secondNewmanScale_pos modulus)]
  apply (div_le_one (secondNewmanScale_pos modulus)).2
  calc
    ‖newmanPrimitive (coprimeMoebiusTimeProfile modulus) time -
        primitiveBoundaryValue modulus * exp (-time)‖ ≤
      ‖newmanPrimitive (coprimeMoebiusTimeProfile modulus) time‖ +
        ‖primitiveBoundaryValue modulus * exp (-time)‖ := norm_sub_le _ _
    _ ≤ primitiveUniformBound modulus + ‖primitiveBoundaryValue modulus‖ := by
      gcongr
      · exact norm_newmanPrimitive_le_uniformBound modulus hTime
      · rw [norm_mul, norm_exp]
        simp only [neg_re, ofReal_re]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hTime))
    _ ≤ secondNewmanScale modulus := by
      unfold secondNewmanScale
      linarith

theorem integrableOn_centeredPrimitiveProfile_Ioc
    (modulus : ℕ) [NeZero modulus] (time : ℝ) :
    IntegrableOn (centeredPrimitiveProfile modulus) (Ioc (0 : ℝ) time) := by
  have hInterval := (continuous_centeredPrimitiveProfile modulus).intervalIntegrable
    (μ := volume) (0 : ℝ) time
  rw [intervalIntegrable_iff] at hInterval
  exact hInterval.mono_set Ioc_subset_uIoc


set_option maxHeartbeats 2000000 in
theorem differentiableOn_centeredPrimitiveContinuation
    (modulus : ℕ) [NeZero modulus] :
    DifferentiableOn ℂ (centeredPrimitiveContinuation modulus)
      (timeProfileLaplaceDomain modulus) := by
  intro z hz
  have hzNegOne : z ≠ -1 := by
    intro hzEq
    subst z
    exact hz.2 (by simp)
  have hDenominator : 1 + z ≠ 0 := by
    intro hZero
    apply hzNegOne
    linear_combination hZero
  unfold centeredPrimitiveContinuation
  apply DifferentiableWithinAt.div_const
  apply DifferentiableWithinAt.sub
  · exact differentiableOn_primitiveLaplaceContinuation modulus z hz
  · apply DifferentiableWithinAt.div
    · exact differentiableWithinAt_const (c := primitiveBoundaryValue modulus)
    · exact (differentiableWithinAt_const (c := (1 : ℂ))).add
        differentiableWithinAt_id
    · exact hDenominator

@[simp] theorem centeredPrimitiveContinuation_zero
    (modulus : ℕ) [NeZero modulus] :
    centeredPrimitiveContinuation modulus 0 = 0 := by
  simp [centeredPrimitiveContinuation, primitiveBoundaryValue,
    primitiveLaplaceContinuation_zero]

private theorem integral_elementaryProfile
    (modulus : ℕ) {z : ℂ} (hz : 0 < z.re) :
    (∫ time in Ioi (0 : ℝ),
        primitiveBoundaryValue modulus * exp (-time) * exp (-z * time)) =
      primitiveBoundaryValue modulus / (1 + z) := by
  have hCoefficient : (-(1 + z)).re < 0 := by
    simp only [neg_re, add_re, one_re]
    linarith
  have hIntegrand : (fun time : ℝ =>
      primitiveBoundaryValue modulus * exp (-time) * exp (-z * time)) =
      fun time : ℝ =>
        primitiveBoundaryValue modulus * exp (-(1 + z) * time) := by
    funext time
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  rw [hIntegrand, integral_const_mul,
    integral_exp_mul_complex_Ioi hCoefficient]
  simp only [ofReal_zero, mul_zero, exp_zero]
  have hDenominator : 1 + z ≠ 0 := by
    intro hZero
    have hzEq : z = -1 := by linear_combination hZero
    subst z
    norm_num at hz
  field_simp


theorem centeredPrimitiveContinuation_eq_integral
    (modulus : ℕ) [NeZero modulus] {z : ℂ} (hz : 0 < z.re) :
    centeredPrimitiveContinuation modulus z =
      ∫ time in Ioi (0 : ℝ),
        centeredPrimitiveProfile modulus time * exp (-z * time) := by
  have hScale : (secondNewmanScale modulus : ℂ) ≠ 0 := by
    exact ofReal_ne_zero.mpr (secondNewmanScale_pos modulus).ne'
  have hPrimitiveIntegrable : IntegrableOn (fun time : ℝ =>
      newmanPrimitive (coprimeMoebiusTimeProfile modulus) time * exp (-z * time))
      (Ioi (0 : ℝ)) :=
    integrableOn_newmanPrimitive_mul_exp_Ioi modulus hz
  have hCoefficient : (-(1 + z)).re < 0 := by
    simp only [neg_re, add_re, one_re]
    linarith
  have hElementaryIntegrable : IntegrableOn (fun time : ℝ =>
      primitiveBoundaryValue modulus * exp (-time) * exp (-z * time))
      (Ioi (0 : ℝ)) := by
    have hBase := (integrableOn_exp_mul_complex_Ioi hCoefficient 0).const_mul
      (primitiveBoundaryValue modulus)
    apply hBase.congr
    filter_upwards with time
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  rw [centeredPrimitiveContinuation]
  calc
    (primitiveLaplaceContinuation modulus z -
          primitiveBoundaryValue modulus / (1 + z)) /
        secondNewmanScale modulus =
      ((∫ time in Ioi (0 : ℝ),
          newmanPrimitive (coprimeMoebiusTimeProfile modulus) time * exp (-z * time)) -
        ∫ time in Ioi (0 : ℝ),
          primitiveBoundaryValue modulus * exp (-time) * exp (-z * time)) /
        secondNewmanScale modulus := by
      rw [primitiveLaplaceContinuation_eq_integral modulus hz,
        integral_elementaryProfile modulus hz]
    _ = ∫ time in Ioi (0 : ℝ),
        centeredPrimitiveProfile modulus time * exp (-z * time) := by
      rw [← integral_sub hPrimitiveIntegrable hElementaryIntegrable, ← integral_div]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro time hTime
      change (newmanPrimitive (coprimeMoebiusTimeProfile modulus) time *
          exp (-z * time) -
        primitiveBoundaryValue modulus * exp (-time) * exp (-z * time)) /
          secondNewmanScale modulus =
        ((newmanPrimitive (coprimeMoebiusTimeProfile modulus) time -
          primitiveBoundaryValue modulus * exp (-time)) /
            secondNewmanScale modulus) * exp (-z * time)
      field_simp


theorem tendsto_centeredPrimitiveProfile_zero
    (modulus : ℕ) [NeZero modulus] :
    Tendsto (newmanPrimitive (centeredPrimitiveProfile modulus)) atTop (𝓝 0) := by
  apply tendsto_newmanPrimitive_zero_of_bounded
    (continuous_centeredPrimitiveProfile modulus).aestronglyMeasurable
    (fun time hTime => norm_centeredPrimitiveProfile_le_one modulus hTime)
    (integrableOn_centeredPrimitiveProfile_Ioc modulus)
    (isOpen_timeProfileLaplaceDomain modulus)
    (closedRightHalfPlane_subset_timeProfileLaplaceDomain modulus)
    (differentiableOn_centeredPrimitiveContinuation modulus)
    (centeredPrimitiveContinuation_zero modulus)
  exact fun z hz => centeredPrimitiveContinuation_eq_integral modulus hz

private theorem integral_elementaryProfile_Ioc
    (modulus : ℕ) {time : ℝ} (hTime : 0 ≤ time) :
    (∫ u in Ioc (0 : ℝ) time,
        primitiveBoundaryValue modulus * exp (-u)) =
      primitiveBoundaryValue modulus * (1 - exp (-time)) := by
  rw [← intervalIntegral.integral_of_le hTime,
    intervalIntegral.integral_const_mul]
  congr 1
  have hIntegral := integral_exp_mul_complex
    (a := (0 : ℝ)) (b := time) (c := (-1 : ℂ)) (by norm_num)
  convert hIntegral using 1
  all_goals simp
  ring

private theorem newmanPrimitive_centeredProfile_eq
    (modulus : ℕ) [NeZero modulus] {time : ℝ} (hTime : 0 ≤ time) :
    newmanPrimitive (centeredPrimitiveProfile modulus) time =
      (newmanSecondPrimitive (coprimeMoebiusTimeProfile modulus) time -
        primitiveBoundaryValue modulus * (1 - exp (-time))) /
          secondNewmanScale modulus := by
  have hPrimitiveInterval :=
    (continuous_newmanPrimitive_coprimeMoebiusTimeProfile modulus).intervalIntegrable
      (μ := volume) (0 : ℝ) time
  rw [intervalIntegrable_iff] at hPrimitiveInterval
  have hPrimitiveIntegrable : IntegrableOn
      (newmanPrimitive (coprimeMoebiusTimeProfile modulus)) (Ioc (0 : ℝ) time) :=
    hPrimitiveInterval.mono_set Ioc_subset_uIoc
  have hElementaryIntegrable : IntegrableOn (fun u : ℝ =>
      primitiveBoundaryValue modulus * exp (-u)) (Ioc (0 : ℝ) time) := by
    have hInterval : IntervalIntegrable (fun u : ℝ =>
        primitiveBoundaryValue modulus * exp (-u)) volume 0 time :=
      (by fun_prop : Continuous (fun u : ℝ =>
        primitiveBoundaryValue modulus * exp (-u))).intervalIntegrable 0 time
    rw [intervalIntegrable_iff] at hInterval
    exact hInterval.mono_set Ioc_subset_uIoc
  rw [newmanPrimitive]
  change (∫ u in Ioc (0 : ℝ) time,
      (newmanPrimitive (coprimeMoebiusTimeProfile modulus) u -
        primitiveBoundaryValue modulus * exp (-u)) /
          secondNewmanScale modulus) = _
  rw [integral_div, integral_sub hPrimitiveIntegrable hElementaryIntegrable,
    ← newmanSecondPrimitive_eq_integral_primitive modulus time,
    integral_elementaryProfile_Ioc modulus hTime]


private theorem newmanSecondPrimitive_eq_centered
    (modulus : ℕ) [NeZero modulus] {time : ℝ} (hTime : 0 ≤ time) :
    newmanSecondPrimitive (coprimeMoebiusTimeProfile modulus) time =
      (secondNewmanScale modulus : ℂ) *
          newmanPrimitive (centeredPrimitiveProfile modulus) time +
        primitiveBoundaryValue modulus * (1 - exp (-time)) := by
  rw [newmanPrimitive_centeredProfile_eq modulus hTime]
  field_simp [ofReal_ne_zero.mpr (secondNewmanScale_pos modulus).ne']
  ring

theorem tendsto_newmanSecondPrimitive
    (modulus : ℕ) [NeZero modulus] :
    Tendsto (newmanSecondPrimitive (coprimeMoebiusTimeProfile modulus))
      atTop (𝓝 (primitiveBoundaryValue modulus)) := by
  have hCentered := tendsto_centeredPrimitiveProfile_zero modulus
  have hExp : Tendsto (fun time : ℝ => exp (-(time : ℂ))) atTop (𝓝 0) := by
    rw [Complex.tendsto_exp_nhds_zero_iff]
    simpa using (tendsto_neg_atTop_atBot :
      Tendsto (fun time : ℝ => -time) atTop atBot)
  have hElementary : Tendsto (fun time : ℝ =>
      primitiveBoundaryValue modulus * (1 - exp (-(time : ℂ))))
      atTop (𝓝 (primitiveBoundaryValue modulus)) := by
    convert (tendsto_const_nhds.sub hExp).const_mul
      (primitiveBoundaryValue modulus) using 1
    all_goals simp
  have hCombined : Tendsto (fun time : ℝ =>
      (secondNewmanScale modulus : ℂ) *
          newmanPrimitive (centeredPrimitiveProfile modulus) time +
        primitiveBoundaryValue modulus * (1 - exp (-(time : ℂ))))
      atTop (𝓝 (primitiveBoundaryValue modulus)) := by
    simpa using
      (hCentered.const_mul (secondNewmanScale modulus : ℂ)).add hElementary
  apply hCombined.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with time hTime
  exact (newmanSecondPrimitive_eq_centered modulus hTime).symm


theorem tendsto_coprimeMoebiusLogarithmicSum
    (modulus : ℕ) [NeZero modulus] :
    Tendsto (fun bound : ℕ =>
      coprimeMoebiusLogarithmicSum (bound : ℝ) bound modulus)
      atTop (𝓝 (primitiveBoundaryValue modulus)) := by
  have hLog : Tendsto (fun bound : ℕ => Real.log (bound : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hFirst :=
    (tendsto_newmanPrimitive_coprimeMoebiusTimeProfile_zero modulus).comp hLog
  have hSecond := (tendsto_newmanSecondPrimitive modulus).comp hLog
  have hSum : Tendsto (fun bound : ℕ =>
      newmanPrimitive (coprimeMoebiusTimeProfile modulus) (Real.log bound) +
        newmanSecondPrimitive (coprimeMoebiusTimeProfile modulus) (Real.log bound))
      atTop (𝓝 (primitiveBoundaryValue modulus)) := by
    simpa using hFirst.add hSecond
  apply hSum.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with bound hBound
  exact (coprimeMoebiusLogarithmicSum_eq_primitives modulus bound hBound).symm


theorem tendsto_coprimeMoebiusLogTransform
    (modulus : ℕ) [NeZero modulus] :
    Tendsto (fun bound : ℕ =>
      coprimeMoebiusLogTransform (bound : ℝ) bound modulus)
      atTop (𝓝 ((modulus : ℝ) / Nat.totient modulus)) := by
  have hComplex := tendsto_coprimeMoebiusLogarithmicSum modulus
  have hReal := (Complex.continuous_re.tendsto
    (primitiveBoundaryValue modulus)).comp hComplex
  change Tendsto (fun bound : ℕ =>
    (coprimeMoebiusLogarithmicSum (bound : ℝ) bound modulus).re)
      atTop (𝓝 (primitiveBoundaryValue modulus).re) at hReal
  simpa [coprimeMoebiusLogarithmicSum_eq_realTransform,
    primitiveBoundaryValue] using hReal

end Submission.SieveMoebiusSecondNewman
