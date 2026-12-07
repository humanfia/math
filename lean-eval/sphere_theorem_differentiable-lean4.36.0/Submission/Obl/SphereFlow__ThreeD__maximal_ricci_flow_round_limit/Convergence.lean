import Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit.Normalization

/-!
# Endpoint convergence from integrable time derivatives

The estimates required to apply these lemmas remain separate hypotheses. The
results apply to pairings, coordinate tensors, or derivatives valued in a Banach
space once their time derivatives are integrable.
-/

open Set Filter MeasureTheory
open scoped Topology Interval

namespace Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit

section BanachValued

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- An integrable derivative gives a left limit at a finite endpoint, with an
explicit expression based at any interior time. No regularity at the endpoint
is required of the original function. -/
theorem tendsto_left_of_integrable_derivative
    {f f' : ℝ → F} {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hint : IntegrableOn f' (Ioo a b)) :
    Tendsto f (nhdsWithin b (Iio b)) (𝓝 (f c + ∫ t in c..b, f' t)) := by
  have hint' : IntervalIntegrable f' volume c b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hcb.le).2
      (hint.mono_set (by intro t ht; exact ⟨hac.trans ht.1, ht.2⟩))
  have hc : ContinuousOn (fun t => ∫ x in c..t, f' x) (Icc c b) := by
    simpa only [uIcc_of_le hcb.le] using
      intervalIntegral.continuousOn_primitive_interval' hint' left_mem_uIcc
  have hlim : Tendsto (fun t => f c + ∫ x in c..t, f' x)
      (nhdsWithin b (Iio b)) (𝓝 (f c + ∫ x in c..b, f' x)) := by
    apply tendsto_const_nhds.add
    rw [← nhdsWithin_Ico_eq_nhdsLT hcb]
    exact (hc b ⟨hcb.le, le_rfl⟩).mono Ico_subset_Icc_self
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsLT hcb] with t ht
  have hintt : IntervalIntegrable f' volume c t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).2
      (hint.mono_set (by intro x hx; exact ⟨hac.trans hx.1, hx.2.trans ht.2⟩))
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f) (f' := f') (a := c) (b := t) (fun x hx =>
      hderiv x (by
        rw [uIcc_of_le ht.1.le] at hx
        exact ⟨hac.trans_le hx.1, hx.2.trans_lt ht.2⟩)) hintt
  rw [heq]
  abel

/-- Existence form of the endpoint convergence criterion. -/
theorem exists_tendsto_left_of_integrable_derivative
    {f f' : ℝ → F} {a b : ℝ} (hab : a < b)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hint : IntegrableOn f' (Ioo a b)) :
    ∃ L : F, Tendsto f (nhdsWithin b (Iio b)) (𝓝 L) := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  exact ⟨_, tendsto_left_of_integrable_derivative hac hcb hderiv hint⟩

end BanachValued

/-- Integrability of the logarithmic derivative preserves strict positivity of
the endpoint limit. This is stronger than convergence of the function alone. -/
theorem exists_pos_tendsto_left_of_integrable_log_derivative
    {q q' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hpos : ∀ t ∈ Ioo a b, 0 < q t)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt q (q' t) t)
    (hint : IntegrableOn (fun t => q' t / q t) (Ioo a b)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto q (nhdsWithin b (Iio b)) (𝓝 L) := by
  have hlog : ∀ t ∈ Ioo a b,
      HasDerivAt (fun x => Real.log (q x)) (q' t / q t) t :=
    fun t ht => (hderiv t ht).log (ne_of_gt (hpos t ht))
  obtain ⟨L, hL⟩ := exists_tendsto_left_of_integrable_derivative hab hlog hint
  refine ⟨Real.exp L, Real.exp_pos L, ?_⟩
  have h := (Real.continuous_exp.tendsto L).comp hL
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  exact Real.exp_log (hpos t ht)

/-- Conditional convergence criterion in the variables of the Ricci-flow
pairing equation. The relative Einstein defect is exactly the logarithmic
derivative of the normalized pairing. -/
theorem exists_pos_normalized_pairing_limit
    {q r : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hpos : ∀ t ∈ Ioo 0 T, 0 < q t)
    (hevol : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (-2 * r t) (Ico 0 T) t)
    (hint : IntegrableOn (fun t => (T - t)⁻¹ - 2 * r t / q t) (Ioo 0 T)) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun t => (4 * (T - t))⁻¹ * q t) (nhdsWithin T (Iio T)) (𝓝 L) := by
  let h : ℝ → ℝ := fun t => (4 * (T - t))⁻¹ * q t
  let h' : ℝ → ℝ := fun t => (q t - 2 * (T - t) * r t) / (4 * (T - t) ^ 2)
  have hhpos : ∀ t ∈ Ioo 0 T, 0 < h t := by
    intro t ht
    exact mul_pos (inv_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr ht.2))) (hpos t ht)
  have hhevol : ∀ t ∈ Ioo 0 T, HasDerivAt h (h' t) t := by
    intro t ht
    exact (hasDerivWithinAt_normalized_pairing (hevol t ⟨ht.1.le, ht.2⟩)
      (ne_of_lt ht.2)).hasDerivAt (Ico_mem_nhds ht.1 ht.2)
  have hratio : ∀ t ∈ Ioo 0 T, h' t / h t = (T - t)⁻¹ - 2 * r t / q t := by
    intro t ht
    have hq : q t ≠ 0 := ne_of_gt (hpos t ht)
    have htt : T - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht.2)
    dsimp [h, h']
    field_simp
  apply exists_pos_tendsto_left_of_integrable_log_derivative hT hhpos hhevol
  exact hint.congr_fun (fun t ht => (hratio t ht).symm) measurableSet_Ioo

end Submission.Obl.SphereFlow__ThreeD__maximal_ricci_flow_round_limit
