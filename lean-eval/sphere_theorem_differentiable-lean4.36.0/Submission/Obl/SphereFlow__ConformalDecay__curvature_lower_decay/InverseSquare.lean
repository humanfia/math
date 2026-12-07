import Mathlib

/-!
# The critical inverse-square integral on a surface

A positive function with a uniform Lipschitz constant cannot approach zero
while its inverse square has bounded integral in dimension two.
-/

open Set Filter Topology MeasureTheory Metric

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The inverse square of distance is not locally integrable in dimension two. -/
theorem not_integrableOn_norm_inv_sq (hdim : Module.finrank ℝ E = 2)
    {r : ℝ} (hr : 0 < r) :
    ¬ IntegrableOn (fun x : E => (‖x‖⁻¹) ^ 2) (ball 0 r) μ := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  intro hi
  have h1 := (integrableOn_fun_norm_addHaar μ (f := fun y : ℝ => (y⁻¹) ^ 2)).mp hi
  have h2 : IntegrableOn (fun y : ℝ => y ^ (-1 : ℝ)) (Ioo 0 r) := by
    refine h1.congr_fun ?_ measurableSet_Ioo
    intro y hy
    simp only [hdim, Nat.reduceSub, pow_one, smul_eq_mul, Real.rpow_neg_one]
    field_simp
  have h3 := (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mp h2
  norm_num at h3

/-- Regularized inverse-square kernels have arbitrarily large integrals as the
regularizing constant approaches zero. -/
theorem exists_large_inverse_square_integral (hdim : Module.finrank ℝ E = 2)
    {r L : ℝ} (hr : 0 < r) (hL : 0 < L) (V : ℝ) :
    ∃ a : ℝ, 0 < a ∧ V < ∫ x in ball (0 : E) r, ((a + L * ‖x‖)⁻¹) ^ 2 ∂μ := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  by_contra! hn
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ha : ∀ n, 0 < a n := by intro n; dsimp [a]; positivity
  have ha0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F : ℕ → E → ℝ := fun n x => ((a n + L * ‖x‖)⁻¹) ^ 2
  let f : E → ℝ := fun x => ((L * ‖x‖)⁻¹) ^ 2
  have hFc : ∀ n, Continuous (F n) := by
    intro n
    exact ((continuous_const.add (continuous_const.mul continuous_norm)).inv₀
      (fun x => (add_pos_of_pos_of_nonneg (ha n) (mul_nonneg hL.le (norm_nonneg x))).ne')).pow 2
  have hFi : ∀ n, IntegrableOn (F n) (ball 0 r) μ := by
    intro n
    exact ((hFc n).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have hf : AEStronglyMeasurable f (μ.restrict (ball 0 r)) := by
    apply Measurable.aestronglyMeasurable
    dsimp [f]
    fun_prop
  have hlim : ∀ᵐ x ∂μ.restrict (ball 0 r),
      Tendsto (fun n => ENNReal.ofReal (F n x)) atTop (𝓝 (ENNReal.ofReal (f x))) := by
    filter_upwards [ae_restrict_of_ae (μ.ae_ne 0)] with x hx
    have hx0 : L * ‖x‖ ≠ 0 := mul_ne_zero hL.ne' (norm_ne_zero_iff.mpr hx)
    have ht := ((ha0.add_const (L * ‖x‖)).inv₀ (by simpa using hx0)).pow 2
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (by simpa [F, f] using ht)
  have hbound : ∀ n, ∫⁻ x in ball (0 : E) r, ENNReal.ofReal (F n x) ∂μ ≤ ENNReal.ofReal V := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hFi n) (ae_of_all _ fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hn (a n) (ha n))
  have hfinite : ∫⁻ x in ball (0 : E) r, ENNReal.ofReal (f x) ∂μ < ⊤ := by
    have hh : (∫⁻ x in ball (0 : E) r, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal V := calc
      _ = ∫⁻ x in ball (0 : E) r, liminf (fun n => ENNReal.ofReal (F n x)) atTop ∂μ :=
        lintegral_congr_ae (hlim.mono fun x hx => hx.liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ x in ball (0 : E) r, ENNReal.ofReal (F n x) ∂μ) atTop :=
        lintegral_liminf_le (fun n => (hFc n).measurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal V := liminf_le_of_frequently_le' (.of_forall hbound)
    exact hh.trans_lt ENNReal.ofReal_lt_top
  have hif : IntegrableOn f (ball 0 r) μ := by
    refine ⟨hf, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hnorm : ∀ x, ‖f x‖ = f x := fun x => Real.norm_of_nonneg (sq_nonneg _)
    simpa only [← ofReal_norm, hnorm] using hfinite
  have hinv : IntegrableOn (fun x : E => (‖x‖⁻¹) ^ 2) (ball 0 r) μ := by
    have heq : (fun x : E => (‖x‖⁻¹) ^ 2) = (fun x => L ^ 2 * f x) := by
      funext x
      dsimp [f]
      rw [mul_inv_rev, mul_pow]
      field_simp
    rw [heq]
    exact hif.const_mul (L ^ 2)
  exact not_integrableOn_norm_inv_sq hdim hr hinv

/-- Translation of the regularized critical kernel. -/
theorem integral_inverse_square_translate (c : E) (r a L : ℝ) :
    (∫ x in ball c r, ((a + L * ‖x - c‖)⁻¹) ^ 2 ∂μ) =
      ∫ x in ball (0 : E) r, ((a + L * ‖x‖)⁻¹) ^ 2 ∂μ := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have hh := integral_add_left_eq_self (μ := μ)
    ((ball c r).indicator (fun x => ((a + L * ‖x - c‖)⁻¹) ^ 2)) c
  refine hh.symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  simp only [Set.indicator, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]

/-- A uniform inverse-square integral and a linear upper growth bound give a
positive lower bound at the centre of a fixed ball. -/
theorem exists_positive_lower_of_inverse_square (hdim : Module.finrank ℝ E = 2)
    (c : E) {r L : ℝ} (hr : 0 < r) (hL : 0 < L) (V : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ h : E → ℝ,
      (∀ z ∈ ball c r, 0 < h z) →
      (∀ z ∈ ball c r, h z ≤ h c + L * ‖z - c‖) →
      IntegrableOn (fun z => (h z)⁻¹ ^ 2) (ball c r) μ →
      (∫ z in ball c r, (h z)⁻¹ ^ 2 ∂μ) ≤ V → a ≤ h c := by
  obtain ⟨a, ha, hlarge⟩ := exists_large_inverse_square_integral (μ := μ) hdim hr hL V
  refine ⟨a, ha, ?_⟩
  intro h hpos hgrowth hi hmass
  by_contra! hsmall
  have hdenom : ∀ z : E, 0 < a + L * ‖z - c‖ :=
    fun z => add_pos_of_pos_of_nonneg ha (mul_nonneg hL.le (norm_nonneg _))
  have hKc : Continuous (fun z : E => ((a + L * ‖z - c‖)⁻¹) ^ 2) := by
    exact ((continuous_const.add (continuous_const.mul
      (continuous_id.sub continuous_const).norm)).inv₀ (fun z => (hdenom z).ne')).pow 2
  have hKi : IntegrableOn (fun z : E => ((a + L * ‖z - c‖)⁻¹) ^ 2) (ball c r) μ :=
    (hKc.continuousOn.integrableOn_compact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall
  have hle : (∫ z in ball c r, ((a + L * ‖z - c‖)⁻¹) ^ 2 ∂μ) ≤ V := by
    refine (setIntegral_mono_on hKi hi measurableSet_ball ?_).trans hmass
    intro z hz
    have hlin : h z ≤ a + L * ‖z - c‖ := (hgrowth z hz).trans (by linarith)
    have hinv : (a + L * ‖z - c‖)⁻¹ ≤ (h z)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (hpos z hz) hlin
    exact pow_le_pow_left₀ (inv_nonneg.mpr (hdenom z).le) hinv 2
  rw [integral_inverse_square_translate] at hle
  exact (not_lt_of_ge hle) hlarge

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
