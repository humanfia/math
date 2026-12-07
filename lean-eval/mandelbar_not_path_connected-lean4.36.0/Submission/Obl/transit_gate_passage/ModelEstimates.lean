import Submission.Port.RealIrreducible
import Submission.Obl.transit_gate_passage.ModelCoordinate

/-! Quantitative estimates in a thin tube around the real passage axis. -/

open Complex Metric

namespace Submission.Obl.transit_gate_passage

/-- A denominator close to a positive real scale is bounded away from zero. -/
theorem norm_denominator_lower {D : ℂ} {S : ℝ} (hS : 0 < S)
    (hD : ‖D - (S : ℂ)‖ ≤ S / 4) : 3 * S / 4 ≤ ‖D‖ := by
  have he := norm_sub_le D (D - (S : ℂ))
  have hn : ‖(S : ℂ)‖ ≤ ‖D‖ + ‖D - (S : ℂ)‖ := by
    simpa only [sub_sub_cancel] using he
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS] at hn
  linarith

/-- Scale-normalized control of the rational derivative of the model coordinate. -/
theorem norm_scaled_ratio_sub_one_le {N D : ℂ} {S : ℝ} (hS : 0 < S)
    (hN : ‖N - 1‖ ≤ 1 / 8) (hD : ‖D - (S : ℂ)‖ ≤ S / 4) :
    ‖(S : ℂ) * N / D - 1‖ ≤ 1 / 2 := by
  have hl := norm_denominator_lower hS hD
  have hDp : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) hl
  have hDn : D ≠ 0 := norm_pos_iff.mp hDp
  have hid : (S : ℂ) * N / D - 1 = ((S : ℂ) * (N - 1) - (D - (S : ℂ))) / D := by
    field_simp
    ring
  rw [hid, norm_div, div_le_iff₀ hDp]
  have hn := norm_sub_le ((S : ℂ) * (N - 1)) (D - (S : ℂ))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS] at hn
  have hm := mul_le_mul_of_nonneg_left hN hS.le
  linarith

/-- A quadratic with imaginary roots is close to the positive real spatial scale. -/
theorem norm_model_denominator_sub {h : ℝ} {v : ℂ} :
    ‖v ^ 2 + (h : ℂ) ^ 2 - ((v.re ^ 2 + h ^ 2 : ℝ) : ℂ)‖ ≤
      v.im ^ 2 + 2 * |v.re| * |v.im| := by
  have hid : v ^ 2 + (h : ℂ) ^ 2 - ((v.re ^ 2 + h ^ 2 : ℝ) : ℂ) =
      -((v.im ^ 2 : ℝ) : ℂ) + ((2 * v.re * v.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
  rw [hid]
  apply (norm_add_le _ _).trans_eq
  simp

/-- Small vertical width gives uniform control of the normalized derivative. -/
theorem norm_scaled_model_deriv_sub_one_le {A h : ℝ} {v : ℂ} (hh : 0 < h)
    (hleft : (h : ℂ) + Complex.I * v ∈ Complex.slitPlane)
    (hright : (h : ℂ) - Complex.I * v ∈ Complex.slitPlane)
    (hnum : 2 * |A| * ‖v‖ ≤ 1 / 8)
    (hden : v.im ^ 2 + 2 * |v.re| * |v.im| ≤ (v.re ^ 2 + h ^ 2) / 4) :
    ‖((v.re ^ 2 + h ^ 2 : ℝ) : ℂ) * deriv (modelCoordinate A h) v - 1‖ ≤ 1 / 2 := by
  rw [(hasDerivAt_modelCoordinate A hh.ne' hleft hright).deriv, ← mul_div_assoc]
  apply norm_scaled_ratio_sub_one_le (by positivity)
  · simpa [norm_mul] using hnum
  · exact norm_model_denominator_sub.trans hden

/-- A small relative perturbation of the quadratic model moves positively in the real direction. -/
theorem norm_model_step_sub_scale {P v : ℂ} {h : ℝ} (hh : 0 < h)
    (hP : ‖P - 1‖ ≤ 1 / 16)
    (hden : ‖v ^ 2 + (h : ℂ) ^ 2 - ((v.re ^ 2 + h ^ 2 : ℝ) : ℂ)‖ ≤
      (v.re ^ 2 + h ^ 2) / 4) :
    ‖(v ^ 2 + (h : ℂ) ^ 2) * P - ((v.re ^ 2 + h ^ 2 : ℝ) : ℂ)‖ ≤
      (v.re ^ 2 + h ^ 2) / 2 := by
  let S := v.re ^ 2 + h ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hn : ‖v ^ 2 + (h : ℂ) ^ 2‖ ≤ 5 * S / 4 := by
    have ht := norm_sub_le (v ^ 2 + (h : ℂ) ^ 2 - (S : ℂ)) (-(S : ℂ))
    have he : ‖v ^ 2 + (h : ℂ) ^ 2‖ ≤
        ‖v ^ 2 + (h : ℂ) ^ 2 - (S : ℂ)‖ + S := by
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS] using ht
    linarith
  have hid : (v ^ 2 + (h : ℂ) ^ 2) * P - (S : ℂ) =
      (v ^ 2 + (h : ℂ) ^ 2) * (P - 1) + (v ^ 2 + (h : ℂ) ^ 2 - (S : ℂ)) := by ring
  rw [hid]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  have hm := mul_le_mul hn hP (norm_nonneg (P - 1)) (by positivity : 0 ≤ 5 * S / 4)
  change _ ≤ S / 2
  linarith

/-- The scale estimate simultaneously controls speed and step size. -/
theorem model_step_bounds {d : ℂ} {S : ℝ} (hS : 0 ≤ S)
    (hd : ‖d - (S : ℂ)‖ ≤ S / 2) :
    S / 2 ≤ d.re ∧ d.re ≤ 3 * S / 2 ∧ ‖d‖ ≤ 3 * S / 2 := by
  have hre := (Complex.abs_re_le_norm (d - (S : ℂ))).trans hd
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  have he := norm_sub_le (d - (S : ℂ)) (-(S : ℂ))
  have hn : ‖d‖ ≤ ‖d - (S : ℂ)‖ + S := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS] using he
  obtain ⟨hl, hu⟩ := abs_le.mp hre
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The logarithm cut is far from a thin tube about the real axis, including its crossing. -/
theorem slitPlane_of_near_model_left {v y : ℂ} {h d : ℝ} (hh : 0 < h)
    (hthin : |v.im| + d ≤ (|v.re| + h) / 4)
    (hy : ‖y - ((h : ℂ) + Complex.I * v)‖ ≤ d) : y ∈ Complex.slitPlane := by
  have hyre := (Complex.abs_re_le_norm (y - ((h : ℂ) + Complex.I * v))).trans hy
  have hyim := (Complex.abs_im_le_norm (y - ((h : ℂ) + Complex.I * v))).trans hy
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, zero_add] at hyre hyim
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hx : |v.re| ≤ h
  · left
    have hr := (abs_le.mp hyre).1
    have hv := le_abs_self v.im
    linarith
  · right
    intro hz
    rw [hz, zero_sub, abs_neg] at hyim
    have hv := abs_nonneg v.im
    linarith

/-- The analogous estimate for the other rotated logarithm. -/
theorem slitPlane_of_near_model_right {v y : ℂ} {h d : ℝ} (hh : 0 < h)
    (hthin : |v.im| + d ≤ (|v.re| + h) / 4)
    (hy : ‖y - ((h : ℂ) - Complex.I * v)‖ ≤ d) : y ∈ Complex.slitPlane := by
  apply slitPlane_of_near_model_left (v := -v) hh
  · simpa using hthin
  · simpa [sub_eq_add_neg] using hy

/-- An almost real-linear derivative controls the vertical position by coordinate height. -/
theorem vertical_control_of_scaled_deriv {χ : ℂ → ℂ} {v : ℂ} {S : ℝ}
    (hS : 0 < S) (hreal : (χ (v.re : ℂ)).im = 0)
    (hderiv : ∀ p ∈ segment ℝ (v.re : ℂ) v,
      DifferentiableAt ℂ χ p ∧ ‖(S : ℂ) * deriv χ p - 1‖ ≤ 1 / 2) :
    |v.im| ≤ 2 * S * |(χ v).im| ∧
      |(χ v).re - (χ (v.re : ℂ)).re| ≤ |v.im| / (2 * S) := by
  let f : ℂ → ℂ := fun p => (S : ℂ) * χ p - p
  have hd (p : ℂ) (hp : p ∈ segment ℝ (v.re : ℂ) v) :
      HasDerivAt f ((S : ℂ) * deriv χ p - 1) p :=
    ((hderiv p hp).1.hasDerivAt.const_mul (S : ℂ)).sub (hasDerivAt_id p)
  have hb := (convex_segment (v.re : ℂ) v).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℂ) (fun p hp => (hd p hp).differentiableAt)
    (fun p hp => by rw [(hd p hp).deriv]; exact (hderiv p hp).2)
    (left_mem_segment ℝ (v.re : ℂ) v) (right_mem_segment ℝ (v.re : ℂ) v)
  have hv : ‖v - (v.re : ℂ)‖ = |v.im| := by
    have he : v - (v.re : ℂ) = (v.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [he, norm_mul]
    simp
  rw [hv] at hb
  have hi := (Complex.abs_im_le_norm (f v - f (v.re : ℂ))).trans hb
  have hr := (Complex.abs_re_le_norm (f v - f (v.re : ℂ))).trans hb
  simp only [f, Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, hreal,
    mul_zero] at hi hr
  constructor
  · have ha := abs_add_le (v.im - S * (χ v).im) (S * (χ v).im)
    have hi' : |v.im - S * (χ v).im| ≤ 1 / 2 * |v.im| := by
      simpa only [abs_sub_comm] using hi
    have hh : |v.im| ≤ |v.im - S * (χ v).im| + S * |(χ v).im| := by
      simpa [abs_mul, abs_of_pos hS] using ha
    linarith
  · have he : S * (χ v).re - v.re - (S * (χ (v.re : ℂ)).re - v.re) =
        S * ((χ v).re - (χ (v.re : ℂ)).re) := by ring
    rw [he, abs_mul, abs_of_pos hS] at hr
    apply (le_div_iff₀ (by positivity : 0 < 2 * S)).mpr
    nlinarith

/-- A uniform smallness condition on the tube width gives the quadratic denominator bound. -/
theorem thin_tube_denominator_bound {v : ℂ} {h L : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hsize : L * (|v.re| + h) ≤ 1 / 16)
    (hthin : |v.im| ≤ L * (v.re ^ 2 + h ^ 2)) :
    v.im ^ 2 + 2 * |v.re| * |v.im| ≤ (v.re ^ 2 + h ^ 2) / 4 := by
  let S := v.re ^ 2 + h ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hx : L * |v.re| ≤ 1 / 16 := by nlinarith
  have hs : L ^ 2 * S ≤ 1 / 256 := by
    have hsq := mul_self_le_mul_self (mul_nonneg hL (by positivity : 0 ≤ |v.re| + h)) hsize
    have hxx : |v.re| ^ 2 = v.re ^ 2 := sq_abs _
    dsimp [S]
    nlinarith [mul_nonneg (sq_nonneg L) (mul_nonneg (abs_nonneg v.re) hh)]
  have hy2 : v.im ^ 2 ≤ (L * S) ^ 2 := by
    have hsq := mul_self_le_mul_self (abs_nonneg v.im) hthin
    nlinarith [sq_abs v.im]
  have hys : v.im ^ 2 ≤ S / 256 := by
    have hm := mul_le_mul_of_nonneg_right hs hS
    nlinarith
  have hxy : 2 * |v.re| * |v.im| ≤ S / 8 := by
    have h₁ := mul_le_mul_of_nonneg_left hthin (by positivity : 0 ≤ 2 * |v.re|)
    have h₂ := mul_le_mul_of_nonneg_right hx hS
    nlinarith
  change _ ≤ S / 4
  linarith

/-- Points on a vertical segment have the same real part and no greater imaginary part. -/
theorem vertical_segment_bounds {v p : ℂ} (hp : p ∈ segment ℝ (v.re : ℂ) v) :
    p.re = v.re ∧ |p.im| ≤ |v.im| := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  constructor
  · linear_combination hab * v.re
  · rw [abs_mul, abs_of_nonneg hb]
    nlinarith [abs_nonneg v.im]

/-- Vertical control for the model follows from explicit smallness conditions alone. -/
theorem model_vertical_control {A h L : ℝ} {v : ℂ} (hh : 0 < h) (hL : 0 ≤ L)
    (hsize : L * (|v.re| + h) ≤ 1 / 16)
    (hthin : |v.im| ≤ L * (v.re ^ 2 + h ^ 2))
    (hnum : 2 * |A| * (|v.re| + L * (v.re ^ 2 + h ^ 2)) ≤ 1 / 8) :
    |v.im| ≤ 2 * (v.re ^ 2 + h ^ 2) * |(modelCoordinate A h v).im| ∧
      |(modelCoordinate A h v).re - (modelCoordinate A h (v.re : ℂ)).re| ≤ L / 2 := by
  let S := v.re ^ 2 + h ^ 2
  have hS : 0 < S := by dsimp [S]; positivity
  have hwidth : L * S ≤ (|v.re| + h) / 16 := by
    have hm := mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ |v.re| + h)
    have hxx := sq_abs v.re
    have hcross := mul_nonneg hL (mul_nonneg (abs_nonneg v.re) hh.le)
    dsimp [S]
    nlinarith
  have hd : ∀ p ∈ segment ℝ (v.re : ℂ) v,
      DifferentiableAt ℂ (modelCoordinate A h) p ∧
        ‖(S : ℂ) * deriv (modelCoordinate A h) p - 1‖ ≤ 1 / 2 := by
    intro p hp
    obtain ⟨hpre, hpim⟩ := vertical_segment_bounds hp
    have hpthin : |p.im| ≤ L * (p.re ^ 2 + h ^ 2) := by
      rw [hpre]
      exact hpim.trans hthin
    have hsmall : |p.im| + 0 ≤ (|p.re| + h) / 4 := by
      rw [hpre]
      have hb : |p.im| ≤ L * S := hpim.trans hthin
      linarith [abs_nonneg v.re]
    have hl : (h : ℂ) + Complex.I * p ∈ Complex.slitPlane :=
      slitPlane_of_near_model_left hh hsmall (by simp)
    have hr : (h : ℂ) - Complex.I * p ∈ Complex.slitPlane :=
      slitPlane_of_near_model_right hh hsmall (by simp)
    refine ⟨(hasDerivAt_modelCoordinate A hh.ne' hl hr).differentiableAt, ?_⟩
    have hnp : ‖p‖ ≤ |v.re| + L * S := by
      have hb := Complex.norm_le_abs_re_add_abs_im p
      rw [hpre] at hb
      linarith [hpim.trans hthin]
    have hnum' : 2 * |A| * ‖p‖ ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_left hnp (by positivity)).trans hnum
    have hden := thin_tube_denominator_bound hh.le hL (by simpa [hpre] using hsize) hpthin
    simpa only [hpre] using norm_scaled_model_deriv_sub_one_le hh hl hr hnum' hden
  obtain ⟨hvert, hreal⟩ := vertical_control_of_scaled_deriv hS (modelCoordinate_real A hh v.re) hd
  refine ⟨hvert, hreal.trans ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 2 * S)).mpr
  nlinarith [hthin]

/-- The real axis is traversed in its natural order in a small normalized disc. -/
theorem model_realaxis_strictMonoOn {A h r : ℝ} (hh : 0 < h)
    (_hr : 0 ≤ r) (hAr : 2 * |A| * r ≤ 1 / 2) :
    StrictMonoOn (fun x : ℝ => (modelCoordinate A h (x : ℂ)).re) (Set.Icc (-r) r) := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => (modelCoordinate A h (x : ℂ)).re)
      ((1 + 2 * A * x) / (x ^ 2 + h ^ 2)) x := by
    have hl : (h : ℂ) + Complex.I * (x : ℂ) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      simpa using hh
    have hr' : (h : ℂ) - Complex.I * (x : ℂ) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      simpa using hh
    convert (hasDerivAt_modelCoordinate A hh.ne' hl hr').real_of_complex using 1
    norm_cast
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
  intro x hx
  rw [(hd x).deriv]
  have hxmem : x ∈ Set.Icc (-r) r := interior_subset hx
  have hxr : |x| ≤ r := abs_le.mpr hxmem
  have hb : |2 * A * x| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left hxr (by positivity)).trans hAr
  exact div_pos (by linarith [(abs_le.mp hb).1]) (by positivity)

end Submission.Obl.transit_gate_passage
