import Submission.SieveMoebiusProfileContinuation
import Mathlib.NumberTheory.AbelSummation

namespace Submission.SieveMoebiusPrimitives

open Complex Finset MeasureTheory Set
open Submission.SieveMoebiusLSeries
open Submission.SieveMoebiusLogarithmic
open Submission.SieveMoebiusMellin
open Submission.SieveMoebiusProfile
open Submission.SieveMoebiusTimeProfile

theorem measurable_coprimeMoebiusTimeProfile (modulus : ℕ) :
    Measurable (coprimeMoebiusTimeProfile modulus) := by
  unfold coprimeMoebiusTimeProfile coprimeMoebiusProfile
  apply Measurable.ite
  · exact measurableSet_le measurable_const Real.measurable_exp
  · exact ((measurable_of_countable (coprimeMoebiusSummatory modulus)).comp
        (Nat.measurable_floor.comp Real.measurable_exp)).div
      (Complex.measurable_ofReal.comp Real.measurable_exp)
  · exact measurable_const

theorem integrableOn_coprimeMoebiusTimeProfile_Ioc
    (modulus : ℕ) (a b : ℝ) :
    IntegrableOn (coprimeMoebiusTimeProfile modulus) (Ioc a b) := by
  apply Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
  · exact (measurable_coprimeMoebiusTimeProfile modulus).aestronglyMeasurable
  · filter_upwards with u
    exact norm_coprimeMoebiusTimeProfile_le_one modulus u

noncomputable def logarithmicAbelWeight (scale t : ℝ) : ℝ :=
  Real.log (scale / t) / t

lemma hasDerivAt_logarithmicAbelWeight
    {scale t : ℝ} (hscale : 0 < scale) (ht : 0 < t) :
    HasDerivAt (logarithmicAbelWeight scale)
      (-(1 + Real.log (scale / t)) / t ^ 2) t := by
  have htZero : t ≠ 0 := ht.ne'
  have hscaleZero : scale ≠ 0 := hscale.ne'
  have hArgZero : scale / t ≠ 0 := div_ne_zero hscaleZero htZero
  have hArg : HasDerivAt (fun x : ℝ => scale / x) (-scale / t ^ 2) t := by
    simpa using (hasDerivAt_const (x := t) (c := scale)).fun_div
      (hasDerivAt_id' t) htZero
  have hLogRaw := (Real.hasDerivAt_log hArgZero).comp t hArg
  have hLog : HasDerivAt (fun x : ℝ => Real.log (scale / x)) (-1 / t) t := by
    apply (show HasDerivAt (fun x : ℝ => Real.log (scale / x))
        ((scale / t)⁻¹ * (-scale / t ^ 2)) t by
      simpa [Function.comp_def] using hLogRaw).congr_deriv
    field_simp [hscaleZero, htZero]
  have hWeight := hLog.fun_div (hasDerivAt_id' t) htZero
  apply (show HasDerivAt (logarithmicAbelWeight scale)
      ((-1 / t * t - Real.log (scale / t)) / t ^ 2) t by
    convert! hWeight using 1
    all_goals simp).congr_deriv
  field_simp [htZero]
  ring

noncomputable def complexLogarithmicAbelWeight (scale t : ℝ) : ℂ :=
  logarithmicAbelWeight scale t

lemma hasDerivAt_complexLogarithmicAbelWeight
    {scale t : ℝ} (hscale : 0 < scale) (ht : 0 < t) :
    HasDerivAt (complexLogarithmicAbelWeight scale)
      (-(1 + Real.log (scale / t)) / t ^ 2 : ℝ) t := by
  exact (hasDerivAt_logarithmicAbelWeight hscale ht).ofReal_comp

lemma coprimeMoebiusCoefficient_zero (modulus : ℕ) :
    coprimeMoebiusCoefficient modulus 0 = 0 := by
  simp [coprimeMoebiusCoefficient_eq_ite]

theorem coprimeMoebiusLogarithmicSum_eq_abelIntegral
    (modulus bound : ℕ) (hbound : 1 ≤ bound) :
    coprimeMoebiusLogarithmicSum (bound : ℝ) bound modulus =
      ∫ t in Ioc (1 : ℝ) bound,
        (((1 + Real.log ((bound : ℝ) / t)) / t ^ 2 : ℝ) : ℂ) *
          coprimeMoebiusSummatory modulus ⌊t⌋₊ := by
  have hboundReal : 0 < (bound : ℝ) := by positivity
  have hDiff : ∀ t ∈ Icc (1 : ℝ) bound,
      DifferentiableAt ℝ (complexLogarithmicAbelWeight (bound : ℝ)) t := by
    intro t ht
    exact (hasDerivAt_complexLogarithmicAbelWeight hboundReal
      (lt_of_lt_of_le zero_lt_one ht.1)).differentiableAt
  have hInt : IntegrableOn (deriv (complexLogarithmicAbelWeight (bound : ℝ)))
      (Icc (1 : ℝ) bound) := by
    have hDeriv : ∀ t ∈ Icc (1 : ℝ) bound,
        deriv (complexLogarithmicAbelWeight (bound : ℝ)) t =
          (((-(1 + Real.log ((bound : ℝ) / t)) / t ^ 2 : ℝ) : ℂ)) := by
      intro t ht
      exact (hasDerivAt_complexLogarithmicAbelWeight hboundReal
        (lt_of_lt_of_le zero_lt_one ht.1)).deriv
    have hContinuous : ContinuousOn (fun t : ℝ =>
        (((-(1 + Real.log ((bound : ℝ) / t)) / t ^ 2 : ℝ) : ℂ)))
        (Icc (1 : ℝ) bound) := by
      apply Complex.continuous_ofReal.comp_continuousOn
      intro t ht
      have htZero : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1).ne'
      have htPow : t ^ 2 ≠ 0 := pow_ne_zero 2 htZero
      have hArg : ContinuousWithinAt (fun x : ℝ => (bound : ℝ) / x)
          (Icc (1 : ℝ) bound) t :=
        continuousWithinAt_const.div continuousWithinAt_id htZero
      have hArgZero : (bound : ℝ) / t ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr
          (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hbound))) htZero
      have hLog : ContinuousWithinAt
          (fun x : ℝ => Real.log ((bound : ℝ) / x))
          (Icc (1 : ℝ) bound) t := by
        simpa [Function.comp_def] using
          (Real.continuousAt_log hArgZero).comp_continuousWithinAt hArg
      exact (continuousWithinAt_const.add hLog).neg.div
        (continuousWithinAt_id.pow 2) htPow
    exact hContinuous.integrableOn_Icc.congr_fun_ae
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => (hDeriv t ht).symm)
  have hAbel := sum_mul_eq_sub_integral_mul₀'
    (coprimeMoebiusCoefficient modulus)
    (coprimeMoebiusCoefficient_zero modulus) bound hDiff hInt
  rw [show complexLogarithmicAbelWeight (bound : ℝ) bound = 0 by
    simp [complexLogarithmicAbelWeight, logarithmicAbelWeight,
      (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hbound))]] at hAbel
  rw [zero_mul, zero_sub] at hAbel
  rw [coprimeMoebiusLogarithmicSum]
  calc
    (∑ value ∈ Icc 1 bound,
        (coprimeMoebiusCoefficient modulus value / (value : ℂ)) *
          (Real.log ((bound : ℝ) / value) : ℂ)) =
        ∑ value ∈ Icc 0 bound,
          complexLogarithmicAbelWeight (bound : ℝ) value *
            coprimeMoebiusCoefficient modulus value := by
      rw [Icc_eq_cons_Ioc (Nat.zero_le bound), sum_cons,
        coprimeMoebiusCoefficient_zero, mul_zero, zero_add,
        show Finset.Ioc 0 bound = Finset.Icc 1 bound by
          ext value; simp; omega]
      apply sum_congr rfl
      intro value hValue
      simp [complexLogarithmicAbelWeight, logarithmicAbelWeight]
      ring
    _ = -∫ t in Ioc (1 : ℝ) bound,
        deriv (complexLogarithmicAbelWeight (bound : ℝ)) t *
          ∑ k ∈ Icc 0 ⌊t⌋₊, coprimeMoebiusCoefficient modulus k := hAbel
    _ = _ := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      change -(deriv (complexLogarithmicAbelWeight (bound : ℝ)) t *
        ∑ k ∈ Icc 0 ⌊t⌋₊, coprimeMoebiusCoefficient modulus k) = _
      rw [(hasDerivAt_complexLogarithmicAbelWeight hboundReal
        (zero_lt_one.trans ht.1)).deriv]
      have hSum : (∑ k ∈ Icc 0 ⌊t⌋₊,
          coprimeMoebiusCoefficient modulus k) =
          coprimeMoebiusSummatory modulus ⌊t⌋₊ := by
        rw [coprimeMoebiusSummatory_eq, Icc_eq_cons_Ioc (Nat.zero_le ⌊t⌋₊),
          sum_cons, coprimeMoebiusCoefficient_zero, zero_add,
          show Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ by
            ext value; simp; omega]
      rw [hSum]
      simp only
      push_cast
      ring

lemma exp_jacobian_mul_logarithmicKernel
    (modulus bound : ℕ) (hbound : 1 ≤ bound) (u : ℝ) (hu : 0 ≤ u) :
    |Real.exp u| •
        (((((1 + Real.log ((bound : ℝ) / Real.exp u)) /
            (Real.exp u) ^ 2 : ℝ) : ℂ) *
          coprimeMoebiusSummatory modulus ⌊Real.exp u⌋₊)) =
      coprimeMoebiusTimeProfile modulus u *
        ((1 + Real.log bound - u : ℝ) : ℂ) := by
  have hExpPositive : 0 < Real.exp u := Real.exp_pos u
  have hOneExp : 1 ≤ Real.exp u := Real.one_le_exp hu
  rw [abs_of_pos hExpPositive, Complex.real_smul,
    coprimeMoebiusTimeProfile,
    coprimeMoebiusProfile_of_one_le modulus hOneExp]
  rw [Real.log_div (Nat.cast_ne_zero.mpr
    (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hbound))) hExpPositive.ne',
    Real.log_exp]
  push_cast
  field_simp [hExpPositive.ne']
  ring

theorem abelIntegral_eq_timeKernel
    (modulus bound : ℕ) (hbound : 1 ≤ bound) :
    (∫ t in Ioc (1 : ℝ) bound,
        (((1 + Real.log ((bound : ℝ) / t)) / t ^ 2 : ℝ) : ℂ) *
          coprimeMoebiusSummatory modulus ⌊t⌋₊) =
      ∫ u in Ioc (0 : ℝ) (Real.log bound),
        coprimeMoebiusTimeProfile modulus u *
          ((1 + Real.log bound - u : ℝ) : ℂ) := by
  let integrand := fun t : ℝ =>
    (((1 + Real.log ((bound : ℝ) / t)) / t ^ 2 : ℝ) : ℂ) *
      coprimeMoebiusSummatory modulus ⌊t⌋₊
  have hboundReal : 0 < (bound : ℝ) := by positivity
  calc
    (∫ t in Ioc (1 : ℝ) bound, integrand t) =
        ∫ t in Real.exp '' Ioc (0 : ℝ) (Real.log bound), integrand t := by
      rw [Real.image_exp_Ioc, Real.exp_zero, Real.exp_log hboundReal]
    _ = ∫ u in Ioc (0 : ℝ) (Real.log bound),
        |Real.exp u| • integrand (Real.exp u) := by
      apply MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      · exact measurableSet_Ioc
      · intro u hu
        exact (Real.hasDerivAt_exp u).hasDerivWithinAt
      · exact Real.exp_injective.injOn
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      exact exp_jacobian_mul_logarithmicKernel modulus bound hbound u hu.1.le

noncomputable def newmanPrimitive (profile : ℝ → ℂ) (time : ℝ) : ℂ :=
  ∫ u in Ioc (0 : ℝ) time, profile u

noncomputable def newmanSecondPrimitive (profile : ℝ → ℂ) (time : ℝ) : ℂ :=
  ∫ u in Ioc (0 : ℝ) time, profile u * ((time - u : ℝ) : ℂ)

lemma integrableOn_newmanSecondPrimitiveKernel
    {profile : ℝ → ℂ} {time : ℝ}
    (hprofile : IntegrableOn profile (Ioc (0 : ℝ) time)) :
    IntegrableOn (fun u => profile u * ((time - u : ℝ) : ℂ))
      (Ioc (0 : ℝ) time) := by
  apply hprofile.mul_bdd (c := time)
  · exact (Complex.measurable_ofReal.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2)]
    linarith [hu.1]

lemma integral_combinedKernel_eq_primitives
    {profile : ℝ → ℂ} {time : ℝ}
    (hprofile : IntegrableOn profile (Ioc (0 : ℝ) time)) :
    (∫ u in Ioc (0 : ℝ) time,
        profile u * ((1 + time - u : ℝ) : ℂ)) =
      newmanPrimitive profile time + newmanSecondPrimitive profile time := by
  have hsecond := integrableOn_newmanSecondPrimitiveKernel hprofile
  rw [newmanPrimitive, newmanSecondPrimitive, ← integral_add hprofile hsecond]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  change profile u * ((1 + time - u : ℝ) : ℂ) =
    profile u + profile u * ((time - u : ℝ) : ℂ)
  push_cast
  ring

theorem coprimeMoebiusLogarithmicSum_eq_primitives
    (modulus bound : ℕ) (hbound : 1 ≤ bound) :
    coprimeMoebiusLogarithmicSum (bound : ℝ) bound modulus =
      newmanPrimitive (coprimeMoebiusTimeProfile modulus) (Real.log bound) +
        newmanSecondPrimitive (coprimeMoebiusTimeProfile modulus)
          (Real.log bound) := by
  rw [coprimeMoebiusLogarithmicSum_eq_abelIntegral modulus bound hbound,
    abelIntegral_eq_timeKernel modulus bound hbound]
  exact integral_combinedKernel_eq_primitives
    (integrableOn_coprimeMoebiusTimeProfile_Ioc modulus 0 (Real.log bound))

theorem newmanSecondPrimitive_eq_integral_primitive
    (modulus : ℕ) (time : ℝ) :
    newmanSecondPrimitive (coprimeMoebiusTimeProfile modulus) time =
      ∫ v in Ioc (0 : ℝ) time,
        newmanPrimitive (coprimeMoebiusTimeProfile modulus) v := by
  let profile := coprimeMoebiusTimeProfile modulus
  let interval := Ioc (0 : ℝ) time
  let triangle := fun v u : ℝ => if u ≤ v then profile u else 0
  have hTriangleMeasurable : Measurable (Function.uncurry triangle) := by
    apply Measurable.ite
    · exact measurableSet_le measurable_snd measurable_fst
    · exact (measurable_coprimeMoebiusTimeProfile modulus).comp measurable_snd
    · exact measurable_const
  have hTriangle : Integrable (Function.uncurry triangle)
      ((volume.restrict interval).prod (volume.restrict interval)) := by
    have hIntegrableOn : IntegrableOn (Function.uncurry triangle) univ
        ((volume.restrict interval).prod (volume.restrict interval)) := by
      apply Measure.integrableOn_of_bounded
        (IsFiniteMeasure.measure_univ_lt_top.ne)
        hTriangleMeasurable.aestronglyMeasurable (M := 1)
      filter_upwards with point
      change ‖if point.2 ≤ point.1 then profile point.2 else 0‖ ≤ 1
      split_ifs
      · exact norm_coprimeMoebiusTimeProfile_le_one modulus point.2
      · simp
    simpa [IntegrableOn] using hIntegrableOn
  have hSwap := integral_integral_swap hTriangle
  change (∫ v in interval, ∫ u in interval, triangle v u) =
    ∫ u in interval, ∫ v in interval, triangle v u at hSwap
  have hLeft : (∫ v in interval, ∫ u in interval, triangle v u) =
      ∫ v in interval, newmanPrimitive profile v := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    rw [newmanPrimitive]
    change (∫ u in interval, (Iic v).indicator profile u) = _
    rw [setIntegral_indicator measurableSet_Iic]
    rw [show interval ∩ Iic v = Ioc 0 v by
      ext u
      simp only [interval, mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      constructor
      · rintro ⟨⟨hu0, huTime⟩, huv⟩
        exact ⟨hu0, huv⟩
      · rintro ⟨hu0, huv⟩
        exact ⟨⟨hu0, huv.trans hv.2⟩, huv⟩]
  have hRight : (∫ u in interval, ∫ v in interval, triangle v u) =
      newmanSecondPrimitive profile time := by
    rw [newmanSecondPrimitive]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hInner : (∫ v in interval, triangle v u) =
        (time - u) • profile u := by
      change (∫ v in interval, (Ici u).indicator (fun _ => profile u) v) = _
      rw [setIntegral_indicator measurableSet_Ici]
      rw [show interval ∩ Ici u = Icc u time by
        ext v
        simp only [interval, mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        constructor
        · rintro ⟨⟨hv0, hvTime⟩, huv⟩
          exact ⟨huv, hvTime⟩
        · rintro ⟨huv, hvTime⟩
          exact ⟨⟨hu.1.trans_le huv, hvTime⟩, huv⟩]
      rw [setIntegral_const]
      simp [hu.2]
    change (∫ v in interval, triangle v u) =
      profile u * ((time - u : ℝ) : ℂ)
    rw [hInner, Complex.real_smul]
    ring
  exact hRight ▸ hLeft ▸ hSwap.symm

end Submission.SieveMoebiusPrimitives
