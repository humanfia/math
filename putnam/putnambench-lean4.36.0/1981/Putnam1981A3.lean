import Mathlib

open Topology Filter Set Polynomial Function MeasureTheory
open scoped Interval

abbrev putnam_1981_a3_solution : Prop := False
-- False

private noncomputable def putnam_1981_a3_kernel (y x : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, Real.exp (y + u * (x - y))

private lemma putnam_1981_a3_kernel_eq_quotient {x y : ℝ} (hxy : x ≠ y) :
    putnam_1981_a3_kernel y x = (Real.exp x - Real.exp y) / (x - y) := by
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => Real.exp (y + u * (x - y)))
        ((x - y) * Real.exp (y + u * (x - y))) u := by
    intro u _hu
    have h1 : HasDerivAt (fun u : ℝ => y + u * (x - y)) (x - y) u := by
      convert (((hasDerivAt_id' u).mul_const (x - y)).const_add y) using 1
      ring
    convert h1.exp using 1
    ring
  have hcont : ContinuousOn (fun u : ℝ => Real.exp (y + u * (x - y)))
      (Set.Icc (0 : ℝ) 1) := by
    fun_prop
  have hint : IntervalIntegrable
      (fun u : ℝ => (x - y) * Real.exp (y + u * (x - y))) volume (0 : ℝ) 1 := by
    exact (by
      fun_prop :
        Continuous (fun u : ℝ => (x - y) * Real.exp (y + u * (x - y)))).intervalIntegrable
          0 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (a := (0 : ℝ)) (b := 1)
    (f := fun u : ℝ => Real.exp (y + u * (x - y)))
    (f' := fun u : ℝ => (x - y) * Real.exp (y + u * (x - y)))
    (by norm_num) hcont hderiv hint
  have hmul : (x - y) * putnam_1981_a3_kernel y x = Real.exp x - Real.exp y := by
    rw [putnam_1981_a3_kernel]
    rw [← intervalIntegral.integral_const_mul]
    rw [hFTC]
    ring_nf
  have hden : x - y ≠ 0 := sub_ne_zero.mpr hxy
  field_simp [hden] at hmul ⊢
  linarith

private lemma putnam_1981_a3_kernel_nonneg (y x : ℝ) :
    0 ≤ putnam_1981_a3_kernel y x := by
  unfold putnam_1981_a3_kernel
  exact intervalIntegral.integral_nonneg (by norm_num) (fun u _hu => (Real.exp_pos _).le)

private lemma putnam_1981_a3_kernel_continuous :
    Continuous (fun p : ℝ × ℝ => putnam_1981_a3_kernel p.1 p.2) := by
  have hF : Continuous
      (fun q : (ℝ × ℝ) × ℝ => Real.exp (q.1.1 + q.2 * (q.1.2 - q.1.1))) := by
    fun_prop
  simpa [putnam_1981_a3_kernel, Function.uncurry] using
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume)
      (f := fun p : ℝ × ℝ => fun u : ℝ => Real.exp (p.1 + u * (p.2 - p.1)))
      hF (0 : ℝ) 1)

private lemma putnam_1981_a3_inner_eq {t y : ℝ} (ht : 0 ≤ t) :
    (∫ x in Set.Ico (0 : ℝ) t, (Real.exp x - Real.exp y) / (x - y)) =
      ∫ x in (0 : ℝ)..t, putnam_1981_a3_kernel y x := by
  rw [intervalIntegral.integral_of_le ht]
  rw [setIntegral_congr_set (Ico_ae_eq_Ioc (a := (0 : ℝ)) (b := t))]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ y := by
    simp [ae_iff, measure_singleton]
  exact (ae_restrict_of_ae (s := Set.Ioc (0 : ℝ) t) hne).mono (fun x hx => by
    exact (putnam_1981_a3_kernel_eq_quotient (x := x) (y := y) hx).symm)

private lemma putnam_1981_a3_double_eq {t : ℝ} (ht : 0 ≤ t) :
    (∫ y in Set.Ico (0 : ℝ) t, ∫ x in Set.Ico (0 : ℝ) t,
        (Real.exp x - Real.exp y) / (x - y)) =
      ∫ y in (0 : ℝ)..t, ∫ x in (0 : ℝ)..t, putnam_1981_a3_kernel y x := by
  rw [intervalIntegral.integral_of_le ht]
  rw [setIntegral_congr_set (Ico_ae_eq_Ioc (a := (0 : ℝ)) (b := t))]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro y _hy
  exact putnam_1981_a3_inner_eq (y := y) ht

private lemma putnam_1981_a3_kernel_point_lower {t y x : ℝ}
    (hy : y ≤ t - 2) (hx₁ : t - 1 ≤ x) (hx₂ : x ≤ t) :
    Real.exp (t - 2) / (t - y) ≤ putnam_1981_a3_kernel y x := by
  have hxypos : 0 < x - y := by linarith
  have hdenle : x - y ≤ t - y := by linarith
  have hApos : 0 < Real.exp (t - 2) := Real.exp_pos _
  have hyexp : Real.exp y ≤ Real.exp (t - 2) := Real.exp_le_exp.2 hy
  have hxexp : Real.exp (t - 1) ≤ Real.exp x := Real.exp_le_exp.2 hx₁
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h ⊢
    exact h
  have hstep : 2 * Real.exp (t - 2) ≤ Real.exp (t - 1) := by
    calc
      2 * Real.exp (t - 2) ≤ Real.exp 1 * Real.exp (t - 2) := by
        exact mul_le_mul_of_nonneg_right he2 hApos.le
      _ = Real.exp (t - 1) := by
        rw [mul_comm, ← Real.exp_add]
        ring_nf
  have hnum : Real.exp (t - 2) ≤ Real.exp x - Real.exp y := by
    linarith
  have hnum_nonneg : 0 ≤ Real.exp x - Real.exp y := le_trans hApos.le hnum
  have hdiv : Real.exp (t - 2) / (t - y) ≤ (Real.exp x - Real.exp y) / (x - y) := by
    exact div_le_div₀ hnum_nonneg hnum hxypos hdenle
  have hxy : x ≠ y := sub_ne_zero.mp hxypos.ne'
  simpa [putnam_1981_a3_kernel_eq_quotient hxy] using hdiv

private lemma putnam_1981_a3_inner_lower {t y : ℝ} (ht : 1 ≤ t) (hy : y ≤ t - 2) :
    Real.exp (t - 2) / (t - y) ≤
      ∫ x in (0 : ℝ)..t, putnam_1981_a3_kernel y x := by
  let c : ℝ := Real.exp (t - 2) / (t - y)
  have hKx : Continuous (fun x : ℝ => putnam_1981_a3_kernel y x) := by
    have h := putnam_1981_a3_kernel_continuous.comp
      (continuous_const.prodMk continuous_id : Continuous (fun x : ℝ => (y, x)))
    exact h
  have hKint0t :
      IntervalIntegrable (fun x : ℝ => putnam_1981_a3_kernel y x) volume (0 : ℝ) t :=
    hKx.intervalIntegrable 0 t
  have hKintseg :
      IntervalIntegrable (fun x : ℝ => putnam_1981_a3_kernel y x) volume (t - 1) t :=
    hKx.intervalIntegrable (t - 1) t
  have hconstint : IntervalIntegrable (fun _ : ℝ => c) volume (t - 1) t :=
    _root_.intervalIntegrable_const
  have hconst_le_seg :
      (∫ x in (t - 1)..t, c) ≤ ∫ x in (t - 1)..t, putnam_1981_a3_kernel y x := by
    refine intervalIntegral.integral_mono_on (a := t - 1) (b := t) (μ := volume)
      (by linarith) hconstint hKintseg ?_
    intro x hx
    exact putnam_1981_a3_kernel_point_lower hy hx.1 hx.2
  have hconst_eval : (∫ x in (t - 1)..t, c) = c := by
    simp [intervalIntegral.integral_const]
  have hseg_le_full :
      (∫ x in (t - 1)..t, putnam_1981_a3_kernel y x) ≤
        ∫ x in (0 : ℝ)..t, putnam_1981_a3_kernel y x := by
    refine intervalIntegral.integral_mono_interval (μ := volume)
      (f := fun x : ℝ => putnam_1981_a3_kernel y x)
      (by linarith) (by linarith) le_rfl ?_ hKint0t
    exact ae_of_all _ (fun x => putnam_1981_a3_kernel_nonneg y x)
  calc
    c = ∫ x in (t - 1)..t, c := hconst_eval.symm
    _ ≤ ∫ x in (t - 1)..t, putnam_1981_a3_kernel y x := hconst_le_seg
    _ ≤ ∫ x in (0 : ℝ)..t, putnam_1981_a3_kernel y x := hseg_le_full

private lemma putnam_1981_a3_reciprocal_integral {t : ℝ} (ht : 2 < t) :
    (∫ y in (0 : ℝ)..(t - 2), (t - y)⁻¹) = Real.log t - Real.log 2 := by
  have hle : (0 : ℝ) ≤ t - 2 := by linarith
  have hcont : ContinuousOn (fun y : ℝ => - Real.log (t - y)) (Set.Icc (0 : ℝ) (t - 2)) := by
    refine ContinuousOn.neg ?_
    refine ContinuousOn.log ?_ ?_
    · fun_prop
    · intro y hy
      rcases hy with ⟨_hy0, hyt⟩
      have : 0 < t - y := by linarith
      exact this.ne'
  have hderiv : ∀ y ∈ Set.Ioo (0 : ℝ) (t - 2),
      HasDerivAt (fun y : ℝ => - Real.log (t - y)) ((t - y)⁻¹) y := by
    intro y hy
    rcases hy with ⟨_hy0, hyt⟩
    have hpos : 0 < t - y := by linarith
    have hlog : HasDerivAt (fun y : ℝ => Real.log (t - y)) (-(t - y)⁻¹) y := by
      convert ((hasDerivAt_id' y).const_sub t).log hpos.ne' using 1
      ring
    convert hlog.neg using 1
    ring
  have hint : IntervalIntegrable (fun y : ℝ => (t - y)⁻¹) volume (0 : ℝ) (t - 2) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    refine ContinuousOn.inv₀ ?_ ?_
    · exact (continuous_const.sub continuous_id').continuousOn
    · intro y hy
      rcases hy with ⟨_hy0, hyt⟩
      have : 0 < t - y := by linarith
      exact this.ne'
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (a := (0 : ℝ)) (b := t - 2)
    (f := fun y : ℝ => - Real.log (t - y)) (f' := fun y : ℝ => (t - y)⁻¹)
    hle hcont hderiv hint
  rw [hFTC]
  ring_nf

private lemma putnam_1981_a3_double_lower {t : ℝ} (ht : 2 < t) :
    Real.exp (t - 2) * (Real.log t - Real.log 2) ≤
      ∫ y in (0 : ℝ)..t, ∫ x in (0 : ℝ)..t, putnam_1981_a3_kernel y x := by
  let H : ℝ → ℝ := fun y => ∫ x in (0 : ℝ)..t, putnam_1981_a3_kernel y x
  let L : ℝ → ℝ := fun y => Real.exp (t - 2) / (t - y)
  have ht_nonneg : (0 : ℝ) ≤ t := by linarith
  have ht1 : (1 : ℝ) ≤ t := by linarith
  have hle : (0 : ℝ) ≤ t - 2 := by linarith
  have hHcont : Continuous H := by
    dsimp [H]
    simpa [Function.uncurry] using
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume)
        (f := fun y : ℝ => fun x : ℝ => putnam_1981_a3_kernel y x)
        putnam_1981_a3_kernel_continuous (0 : ℝ) t)
  have hHint0t : IntervalIntegrable H volume (0 : ℝ) t := hHcont.intervalIntegrable 0 t
  have hHint02 : IntervalIntegrable H volume (0 : ℝ) (t - 2) :=
    hHcont.intervalIntegrable 0 (t - 2)
  have hLint : IntervalIntegrable L volume (0 : ℝ) (t - 2) := by
    dsimp [L]
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    refine ContinuousOn.div ?_ ?_ ?_
    · exact continuousOn_const
    · exact (continuous_const.sub continuous_id').continuousOn
    · intro y hy
      rcases hy with ⟨_hy0, hyt⟩
      have : 0 < t - y := by linarith
      exact this.ne'
  have hL_le_H : (∫ y in (0 : ℝ)..(t - 2), L y) ≤ ∫ y in (0 : ℝ)..(t - 2), H y := by
    refine intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := t - 2) (μ := volume)
      hle hLint hHint02 ?_
    intro y hy
    exact putnam_1981_a3_inner_lower ht1 hy.2
  have hL_eval :
      (∫ y in (0 : ℝ)..(t - 2), L y) =
        Real.exp (t - 2) * (Real.log t - Real.log 2) := by
    dsimp [L]
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul]
    rw [putnam_1981_a3_reciprocal_integral ht]
  have hH_nonneg_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) t)] H := by
    refine ae_of_all _ ?_
    intro y
    dsimp [H]
    exact intervalIntegral.integral_nonneg ht_nonneg
      (fun x _hx => putnam_1981_a3_kernel_nonneg y x)
  have hpartial_le_full : (∫ y in (0 : ℝ)..(t - 2), H y) ≤ ∫ y in (0 : ℝ)..t, H y := by
    refine intervalIntegral.integral_mono_interval (μ := volume) (f := H)
      (by rfl) hle (by linarith) hH_nonneg_ae hHint0t
  calc
    Real.exp (t - 2) * (Real.log t - Real.log 2) =
        ∫ y in (0 : ℝ)..(t - 2), L y := hL_eval.symm
    _ ≤ ∫ y in (0 : ℝ)..(t - 2), H y := hL_le_H
    _ ≤ ∫ y in (0 : ℝ)..t, H y := hpartial_le_full

private lemma putnam_1981_a3_expr_lower {t : ℝ} (ht : 2 < t) :
    Real.exp (-2) * (Real.log t - Real.log 2) ≤
      Real.exp (-t) *
        ∫ y in Set.Ico (0 : ℝ) t, ∫ x in Set.Ico (0 : ℝ) t,
          (Real.exp x - Real.exp y) / (x - y) := by
  have ht_nonneg : (0 : ℝ) ≤ t := by linarith
  have hJ := putnam_1981_a3_double_lower ht
  have hmul := mul_le_mul_of_nonneg_left hJ (Real.exp_pos (-t)).le
  have hleft :
      Real.exp (-t) * (Real.exp (t - 2) * (Real.log t - Real.log 2)) =
        Real.exp (-2) * (Real.log t - Real.log 2) := by
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  rw [putnam_1981_a3_double_eq ht_nonneg]
  simpa [hleft] using hmul

private lemma putnam_1981_a3_lower_tendsto :
    Tendsto (fun t : ℝ => Real.exp (-2) * (Real.log t - Real.log 2)) atTop atTop := by
  have hshift : Tendsto (fun t : ℝ => Real.log t + (-Real.log 2)) atTop atTop := by
    exact Real.tendsto_log_atTop.atTop_add tendsto_const_nhds
  have hmul := hshift.const_mul_atTop (Real.exp_pos (-2))
  simpa [sub_eq_add_neg] using hmul

private lemma putnam_1981_a3_tendsto_atTop (f : ℝ → ℝ)
    (hf : f = fun t : ℝ => Real.exp (-t) *
      ∫ y in (Ico 0 t), ∫ x in (Ico 0 t), (Real.exp x - Real.exp y) / (x - y)) :
    Tendsto f atTop atTop := by
  have hle_eventual :
      (fun t : ℝ => Real.exp (-2) * (Real.log t - Real.log 2)) ≤ᶠ[atTop] f := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with t ht
    have h := putnam_1981_a3_expr_lower ht
    simpa [hf] using h
  exact Filter.tendsto_atTop_mono' atTop hle_eventual putnam_1981_a3_lower_tendsto

/--
Does the limit $$lim_{t \rightarrow \infty}e^{-t}\int_{0}^{t}\int_{0}^{t}\frac{e^x - e^y}{x - y} dx dy$$exist?
-/
theorem putnam_1981_a3
(f : ℝ → ℝ)
(hf : f = fun t : ℝ => Real.exp (-t) * ∫ y in (Ico 0 t), ∫ x in (Ico 0 t), (Real.exp x - Real.exp y) / (x - y))
: (∃ L : ℝ, Tendsto f atTop (𝓝 L)) ↔ putnam_1981_a3_solution := by
  rw [putnam_1981_a3_solution]
  constructor
  · rintro ⟨L, hL⟩
    exact not_tendsto_nhds_of_tendsto_atTop (putnam_1981_a3_tendsto_atTop f hf) L hL
  · intro h
    cases h
