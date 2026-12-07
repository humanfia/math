import Mathlib

open Set MeasureTheory AddCircle
open scoped Real

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

/-- The nonzero Fourier modes of a periodic function have norm no larger than
those of its derivative when the period is `2*pi`. -/
lemma periodic_fourierCoeff_norm_le {f f' : ℝ → ℂ}
    (hd : ∀ x ∈ Icc 0 (2 * Real.pi), HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume 0 (2 * Real.pi))
    (hperiod : f (2 * Real.pi) = f 0) {n : ℤ} (hn : n ≠ 0) :
    ‖fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) f n‖ ≤
      ‖fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi) f' n‖ := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hcoeff := fourierCoeffOn_of_hasDerivAt hπ hn
    (by simpa only [uIcc_of_le hπ.le] using hd) hint
  have hidentity : fourierCoeffOn hπ f n = fourierCoeffOn hπ f' n / ((n : ℂ) * Complex.I) := by
    rw [hcoeff, hperiod, sub_self, mul_zero, zero_sub]
    push_cast
    field_simp
    ring
  have hnR : 1 ≤ |(n : ℝ)| := by
    have hh : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    exact_mod_cast hh
  rw [hidentity, norm_div, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one]
  exact div_le_self (norm_nonneg _) hnR

/-- Wirtinger's inequality with its sharp constant, for a mean-zero periodic
complex function. It is the planar isoperimetric estimate's Fourier input. -/
theorem wirtinger_interval {f f' : ℝ → ℂ}
    (hd : ∀ x ∈ Icc 0 (2 * Real.pi), HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume 0 (2 * Real.pi))
    (hf2 : MemLp f 2 (volume.restrict (Ioc 0 (2 * Real.pi))))
    (hf'2 : MemLp f' 2 (volume.restrict (Ioc 0 (2 * Real.pi))))
    (hperiod : f (2 * Real.pi) = f 0)
    (hmean : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 0) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f' x‖ ^ 2 := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hzero : fourierCoeffOn hπ f 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simpa using hmean
  have hsum := hasSum_sq_fourierCoeffOn hπ hf2
  have hsum' := hasSum_sq_fourierCoeffOn hπ hf'2
  have hle : ∀ n : ℤ, ‖fourierCoeffOn hπ f n‖ ^ 2 ≤ ‖fourierCoeffOn hπ f' n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · simp [hn, hzero]
    · exact pow_le_pow_left₀ (norm_nonneg _) (periodic_fourierCoeff_norm_le hd hint hperiod hn) 2
  have ht := hsum.summable.tsum_le_tsum hle hsum'.summable
  rw [hsum.tsum_eq, hsum'.tsum_eq] at ht
  simp only [sub_zero, smul_eq_mul] at ht
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr hπ)).mp ht

lemma memLp_two_Ioc_of_continuousOn {a b : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) : MemLp f 2 (volume.restrict (Ioc a b)) := by
  apply (memLp_two_iff_integrable_sq_norm
    ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
  exact ((hf.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

/-- Smooth curves can use the sharp periodic inequality without supplying
separate square-integrability hypotheses. -/
theorem wirtinger_interval_of_continuousOn {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 (2 * Real.pi)))
    (hf' : ContinuousOn f' (Icc 0 (2 * Real.pi)))
    (hd : ∀ x ∈ Icc 0 (2 * Real.pi), HasDerivAt f (f' x) x)
    (hperiod : f (2 * Real.pi) = f 0)
    (hmean : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 0) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f' x‖ ^ 2 := by
  exact wirtinger_interval hd (hf'.intervalIntegrable_of_Icc (by positivity))
    (memLp_two_Ioc_of_continuousOn hf) (memLp_two_Ioc_of_continuousOn hf') hperiod hmean

/-- Signed area from a parametrized planar boundary, identified with `ℂ`. -/
noncomputable def signedBoundaryArea (f f' : ℝ → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi),
    (star (f x) * f' x).im

lemma abs_cross_le_energy (z w : ℂ) :
    |(star z * w).im| ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  have h := (Complex.abs_im_le_norm (star z * w)).trans_eq
    (by simp only [norm_mul, norm_star] : ‖star z * w‖ = ‖z‖ * ‖w‖)
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

set_option maxHeartbeats 20000000 in
/-- The sharp energy bound for the area enclosed by a mean-zero closed curve. -/
theorem signedBoundaryArea_le_energy {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 (2 * Real.pi)))
    (hf' : ContinuousOn f' (Icc 0 (2 * Real.pi)))
    (hd : ∀ x ∈ Icc 0 (2 * Real.pi), HasDerivAt f (f' x) x)
    (hperiod : f (2 * Real.pi) = f 0)
    (hmean : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 0) :
    |signedBoundaryArea f f'| ≤
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f' x‖ ^ 2 := by
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hw := wirtinger_interval_of_continuousOn hf hf' hd hperiod hmean
  have hi : IntervalIntegrable (fun x => |(star (f x) * f' x).im|) volume 0 (2 * Real.pi) :=
    (Complex.continuous_im.comp_continuousOn (hf.star.mul hf')).abs.intervalIntegrable_of_Icc hπ
  have he : IntervalIntegrable (fun x => (‖f x‖ ^ 2 + ‖f' x‖ ^ 2) / 2) volume 0 (2 * Real.pi) :=
    (((hf.norm.pow 2).add (hf'.norm.pow 2)).div_const 2).intervalIntegrable_of_Icc hπ
  have hm := intervalIntegral.integral_mono_on hπ hi he (fun x _ => abs_cross_le_energy (f x) (f' x))
  erw [intervalIntegral.integral_div, intervalIntegral.integral_add
    ((hf.norm.pow 2).intervalIntegrable_of_Icc hπ)
    ((hf'.norm.pow 2).intervalIntegrable_of_Icc hπ)] at hm
  simp only [Pi.pow_apply] at hm
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (μ := volume) (f := fun x => (star (f x) * f' x).im) hπ
  unfold signedBoundaryArea
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

lemma signedBoundaryArea_eq_im_integral {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 (2 * Real.pi)))
    (hf' : ContinuousOn f' (Icc 0 (2 * Real.pi))) :
    signedBoundaryArea f f' =
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..(2 * Real.pi), star (f x) * f' x).im := by
  unfold signedBoundaryArea
  congr 1
  exact Complex.imCLM.intervalIntegral_comp_comm
    ((hf.star.mul hf').intervalIntegrable_of_Icc (by positivity))

set_option maxHeartbeats 20000000 in
lemma signedBoundaryArea_sub_const {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 (2 * Real.pi)))
    (hf' : ContinuousOn f' (Icc 0 (2 * Real.pi)))
    (hzero : ∫ x in (0 : ℝ)..(2 * Real.pi), f' x = 0) (c : ℂ) :
    signedBoundaryArea (fun x => f x - c) f' = signedBoundaryArea f f' := by
  erw [signedBoundaryArea_eq_im_integral (hf.sub continuousOn_const) hf',
    signedBoundaryArea_eq_im_integral hf hf']
  simp_rw [Pi.sub_apply, star_sub, sub_mul]
  erw [intervalIntegral.integral_sub
    ((hf.star.mul hf').intervalIntegrable_of_Icc (by positivity))
    ((continuousOn_const.mul hf').intervalIntegrable_of_Icc (by positivity)),
    intervalIntegral.integral_const_mul, hzero]
  simp

/-- The energy estimate is translation invariant, so no centering assumption
is needed for a closed curve. -/
theorem signedBoundaryArea_le_energy_of_periodic {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 (2 * Real.pi)))
    (hf' : ContinuousOn f' (Icc 0 (2 * Real.pi)))
    (hd : ∀ x ∈ Icc 0 (2 * Real.pi), HasDerivAt f (f' x) x)
    (hperiod : f (2 * Real.pi) = f 0) :
    |signedBoundaryArea f f'| ≤
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f' x‖ ^ 2 := by
  let c : ℂ := (2 * Real.pi)⁻¹ • ∫ x in (0 : ℝ)..(2 * Real.pi), f x
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hmean : ∫ x in (0 : ℝ)..(2 * Real.pi), (f x - c) = 0 := by
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hπ.le)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero]
    dsimp [c]
    have hπC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    push_cast
    field_simp
    ring
  have hdint : ∫ x in (0 : ℝ)..(2 * Real.pi), f' x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le hπ.le] using hd)
      (hf'.intervalIntegrable_of_Icc hπ.le), hperiod, sub_self]
  have h := signedBoundaryArea_le_energy (hf.sub continuousOn_const) hf'
    (fun x hx => (hd x hx).sub_const c) (by simp [hperiod]) hmean
  erw [signedBoundaryArea_sub_const hf hf' hdint c] at h
  exact h

/-- For constant-speed parametrizations, the energy estimate is precisely
`4*pi*area <= length^2`. -/
theorem signedBoundaryArea_isoperimetric_of_constant_speed {f f' : ℝ → ℂ} {s : ℝ}
    (hf : ContinuousOn f (Icc 0 (2 * Real.pi)))
    (hf' : ContinuousOn f' (Icc 0 (2 * Real.pi)))
    (hd : ∀ x ∈ Icc 0 (2 * Real.pi), HasDerivAt f (f' x) x)
    (hperiod : f (2 * Real.pi) = f 0)
    (hspeed : ∀ x ∈ Icc 0 (2 * Real.pi), ‖f' x‖ = s) :
    4 * Real.pi * |signedBoundaryArea f f'| ≤
      (∫ x in (0 : ℝ)..(2 * Real.pi), ‖f' x‖) ^ 2 := by
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have he : (∫ x in (0 : ℝ)..(2 * Real.pi), ‖f' x‖ ^ 2) = (2 * Real.pi) * s ^ 2 := by
    calc
      _ = ∫ x in (0 : ℝ)..(2 * Real.pi), s ^ 2 :=
        intervalIntegral.integral_congr (fun x hx => by rw [hspeed x (by simpa [uIcc_of_le hπ] using hx)])
      _ = _ := by simp
  have hl : (∫ x in (0 : ℝ)..(2 * Real.pi), ‖f' x‖) = (2 * Real.pi) * s := by
    calc
      _ = ∫ x in (0 : ℝ)..(2 * Real.pi), s :=
        intervalIntegral.integral_congr (fun x hx => hspeed x (by simpa [uIcc_of_le hπ] using hx))
      _ = _ := by simp
  have h := signedBoundaryArea_le_energy_of_periodic hf hf' hd hperiod
  rw [he] at h
  rw [hl]
  have hp := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
  nlinarith


end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
