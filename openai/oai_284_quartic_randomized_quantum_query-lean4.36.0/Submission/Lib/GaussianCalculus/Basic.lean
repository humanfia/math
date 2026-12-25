/-
Gaussian calculus and covariance estimates.
Adapted from: here:o011 (original proofs written by session x0040).
-/
import Mathlib

namespace Submission.Lib.GaussianCalculus

open MeasureTheory Set ProbabilityTheory
open scoped NNReal Topology

/-- The Gaussian CDF is the integral of the explicit real density. -/
theorem gaussian_cdf_eq_integral (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal m v) x = ∫ y in Iic x, gaussianPDFReal m v y := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral m hv,
    ENNReal.toReal_ofReal]
  exact integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _)

/-- Differentiating the Gaussian CDF uses only the fundamental theorem of calculus. -/
theorem hasDerivAt_gaussian_cdf (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => cdf (gaussianReal m v) y) (gaussianPDFReal m v x) x := by
  have hc : Continuous (gaussianPDFReal m v) := by
    unfold gaussianPDFReal
    fun_prop
  have heq : (fun y : ℝ => cdf (gaussianReal m v) y) =
      fun y => cdf (gaussianReal m v) 0 + ∫ z in (0 : ℝ)..y, gaussianPDFReal m v z := by
    funext y
    rw [gaussian_cdf_eq_integral m v hv y, gaussian_cdf_eq_integral m v hv 0,
      ← intervalIntegral.integral_Iic_sub_Iic
        (integrable_gaussianPDFReal m v).integrableOn
        (integrable_gaussianPDFReal m v).integrableOn]
    ring
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right
    ((integrable_gaussianPDFReal m v).intervalIntegrable)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add
      (cdf (gaussianReal m v) 0)

/-- Derivative of the centered standard Gaussian CDF appearing in the rounding law. -/
theorem hasDerivAt_centered_gaussian_cdf (x : ℝ) :
    HasDerivAt (fun y : ℝ => cdf (gaussianReal 0 1) y - 1 / 2)
      (gaussianPDFReal 0 1 x) x :=
  (hasDerivAt_gaussian_cdf 0 1 one_ne_zero x).sub_const _

/-- A nondegenerate Gaussian CDF has mean one half under its own law. -/
theorem integral_gaussian_cdf_eq_half (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    (∫ x, cdf (gaussianReal m v) x ∂gaussianReal m v) = 1 / 2 := by
  have hcont : Continuous (fun x : ℝ => cdf (gaussianReal m v) x) :=
    continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_gaussian_cdf m v hv x).continuousAt)
  have hb : ∀ x, |cdf (gaussianReal m v) x| ≤ 1 := by
    intro x
    rw [abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  have hint := (integrable_gaussianPDFReal m v).bdd_mul hcont.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb x))
  have hd : ∀ x : ℝ, HasDerivAt (fun y => (cdf (gaussianReal m v) y) ^ 2 / 2)
      (cdf (gaussianReal m v) x * gaussianPDFReal m v x) x := by
    intro x
    convert! ((hasDerivAt_gaussian_cdf m v hv x).pow 2).div_const (2 : ℝ) using 1 <;> ring
  have ht := ((tendsto_cdf_atTop (gaussianReal m v)).pow 2).div_const (2 : ℝ)
  have hbot := ((tendsto_cdf_atBot (gaussianReal m v)).pow 2).div_const (2 : ℝ)
  have h := integral_of_hasDerivAt_of_tendsto hd hint hbot ht
  rw [integral_gaussianReal_eq_integral_smul hv]
  simpa only [smul_eq_mul, mul_comm, zero_pow (by decide : (2 : ℕ) ≠ 0),
    one_pow, zero_div, sub_zero] using h

/-- The precise smooth rounding function has zero Gaussian mean. -/
theorem integral_centered_gaussian_cdf_eq_zero :
    (∫ x, (cdf (gaussianReal 0 1) x - 1 / 2) ∂gaussianReal 0 1) = 0 := by
  have h : Integrable (fun x : ℝ => cdf (gaussianReal 0 1) x) (gaussianReal 0 1) := by
    refine Integrable.of_bound
      ((monotone_cdf _).measurable.aestronglyMeasurable) 1 ?_
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  rw [integral_sub h (integrable_const _), integral_gaussian_cdf_eq_half 0 1 one_ne_zero]
  simp

/-- Derivative of the standard Gaussian density. -/
theorem hasDerivAt_standard_gaussian_pdf (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h : HasDerivAt (fun y : ℝ => y) 1 x := by
    first
    | exact hasDerivAt_id x
    | (have h1 : HasDerivAt (fun y : ℝ => ∫ z in (0 : ℝ)..y, (1 : ℝ)) 1 x :=
         intervalIntegral.integral_hasDerivAt_right
           (by first
               | exact intervalIntegral.intervalIntegrable_const
               | exact intervalIntegrable_const
               | exact continuous_const.intervalIntegrable)
           (continuous_const.stronglyMeasurable.stronglyMeasurableAtFilter continuous_const.continuousAt)
           continuous_const.continuousAt
       have hfun : (fun y : ℝ => ∫ z in (0 : ℝ)..y, (1 : ℝ)) = fun y : ℝ => y := by
         funext y
         first
         | simp [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
         | simp
       rw [← hfun]
       exact h1)
  have he : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2) / 2)) _ x :=
    (((h.pow 2).neg.div_const (2 : ℝ)).exp)
  convert he.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
  · funext y
    simp [gaussianPDFReal]
  · simp [gaussianPDFReal]
    ring

/-- A uniform derivative bound for the centered Gaussian CDF. -/
theorem standard_gaussian_pdf_le_one (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 := by
  have hroot : 1 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hexp : Real.exp (-x ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have hi : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hroot
  simpa only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one] using
    (mul_le_one₀ hi (Real.exp_nonneg _) hexp)

/-- A uniform bound for the derivative of the standard Gaussian density. -/
theorem abs_mul_standard_gaussian_pdf_le_one (x : ℝ) :
    |x * gaussianPDFReal 0 1 x| ≤ 1 := by
  have ha : |x| ≤ Real.exp (x ^ 2 / 2) := by
    have h := Real.add_one_le_exp (x ^ 2 / 2)
    have hs := sq_nonneg (|x| - 1)
    nlinarith [sq_abs x]
  have he : |x| * Real.exp (-x ^ 2 / 2) ≤ 1 := by
    calc
      _ ≤ Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right ha (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; convert Real.exp_zero using 2 <;> ring
  have hc : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    simpa [gaussianPDFReal] using standard_gaussian_pdf_le_one 0
  calc
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-x ^ 2 / 2)) := by
      rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      ring
    _ ≤ 1 := mul_le_one₀ hc (by positivity) he

/-- One-dimensional Gaussian integration by parts for a bounded function with
bounded measurable derivative. The hypotheses cover the CDF products used below. -/
theorem gaussian_integration_by_parts {f f' : ℝ → ℝ} (B B' : ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hfm : Measurable f')
    (hb : ∀ x, |f x| ≤ B) (hb' : ∀ x, |f' x| ≤ B') :
    (∫ x, x * f x ∂gaussianReal 0 1) = ∫ x, f' x ∂gaussianReal 0 1 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hp := integrable_gaussianPDFReal 0 1
  have hxp : Integrable (fun x : ℝ => x * gaussianPDFReal 0 1 x) := by
    have heq : (fun x : ℝ => x * gaussianPDFReal 0 1 x) =
        fun x => (Real.sqrt (2 * Real.pi))⁻¹ *
          (x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
      funext x
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      rw [show -x ^ 2 / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]
      ring
    rw [heq]
    exact (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have hpf := hp.mul_bdd hc.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb x))
  have hpf' := hp.mul_bdd hfm.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb' x))
  have hxpf := hxp.mul_bdd hc.aestronglyMeasurable
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb x))
  have hd : ∀ x, HasDerivAt (fun y => gaussianPDFReal 0 1 y * f y)
      (gaussianPDFReal 0 1 x * f' x - (x * gaussianPDFReal 0 1 x) * f x) x := by
    intro x
    convert! (hasDerivAt_standard_gaussian_pdf x).mul (hf x) using 1 <;> ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd (hpf'.sub hxpf) hpf
  rw [integral_sub hpf' hxpf] at hz
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  simp only [smul_eq_mul]
  have heq : (fun x => gaussianPDFReal 0 1 x * (x * f x)) =
      fun x => (x * gaussianPDFReal 0 1 x) * f x := by funext x; ring
  rw [heq]
  linarith

/-- Jensen's inequality gives a uniform positive lower bound for the product
of standard Gaussian densities. Only the marginal second moments are needed. -/
theorem integral_standard_gaussian_pdf_mul_lower_bound {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ)
    (hX : Measurable X) (hY : Measurable Y)
    (hX2 : Integrable (fun ω => X ω ^ 2) μ)
    (hY2 : Integrable (fun ω => Y ω ^ 2) μ)
    (hEX : (∫ ω, X ω ^ 2 ∂μ) = 1) (hEY : (∫ ω, Y ω ^ 2 ∂μ) = 1) :
    (1 / 32 : ℝ) ≤ ∫ ω, gaussianPDFReal 0 1 (X ω) * gaussianPDFReal 0 1 (Y ω) ∂μ := by
  let q : Ω → ℝ := fun ω => -(X ω ^ 2 + Y ω ^ 2) / 2
  have hq : Integrable q μ := (hX2.add hY2).neg.div_const 2
  have hqmean : (∫ ω, q ω ∂μ) = -1 := by
    simp only [q, integral_div, integral_neg, integral_add hX2 hY2, hEX, hEY]
    norm_num
  have hqm : Measurable q := ((hX.pow_const 2).add (hY.pow_const 2)).neg.div_const 2
  have hqe : Integrable (fun ω => Real.exp (q ω)) μ := by
    apply Integrable.of_bound (Real.measurable_exp.comp hqm).aestronglyMeasurable 1
    filter_upwards [] with ω
    change ‖Real.exp (q ω)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    dsimp [q]
    nlinarith [sq_nonneg (X ω), sq_nonneg (Y ω)]
  have hj := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all μ (fun _ => mem_univ _)) hq hqe
  rw [hqmean] at hj
  have heq : (∫ ω, gaussianPDFReal 0 1 (X ω) * gaussianPDFReal 0 1 (Y ω) ∂μ) =
      (2 * Real.pi)⁻¹ * ∫ ω, Real.exp (q ω) ∂μ := by
    have hs : (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 = (2 * Real.pi)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    calc
      _ = ∫ ω, (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 * Real.exp (q ω) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, q]
        rw [show -(X ω ^ 2 + Y ω ^ 2) / 2 = -X ω ^ 2 / 2 + -Y ω ^ 2 / 2 by ring,
          Real.exp_add]
        ring
      _ = _ := by rw [integral_const_mul, hs]
  rw [heq]
  have hc : (1 / 8 : ℝ) ≤ (2 * Real.pi)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le
      (by positivity : 0 < 2 * Real.pi) (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 8)
  have he : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    have h := one_div_lt_one_div_of_lt (Real.exp_pos 1) Real.exp_one_lt_three
    simpa only [one_div, Real.exp_neg] using h.le
  calc
    (1 / 32 : ℝ) ≤ (1 / 8 : ℝ) * (1 / 3) := by norm_num
    _ ≤ (2 * Real.pi)⁻¹ * Real.exp (-1) :=
      mul_le_mul hc he (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hj (by positivity)

end Submission.Lib.GaussianCalculus
