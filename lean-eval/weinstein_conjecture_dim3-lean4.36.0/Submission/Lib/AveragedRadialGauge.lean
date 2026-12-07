import Submission.Lib.RadialGauge

/-! # Bounded primitives from averaged radial gauges in three dimensions

The change of variables along a chord gives a cubic Jacobian. Splitting its
time integral at the cube root of the mass-to-supremum ratio yields a smooth
primitive whose size interpolates the two curvature bounds.
-/

noncomputable section

namespace Submission.Lib.AveragedRadialGauge

open Set MeasureTheory Filter
open scoped ContDiff Interval Topology
open Submission.Lib.RadialGauge Submission.Lib.MonopoleVortices

private theorem chord_time_bound {g : ℝ → ℝ} {V B J : ℝ} (hV : 0 ≤ V)
    (hB : 0 < B) (hJ : 0 < J) (hg : IntervalIntegrable g volume 0 1)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ V * B)
    (hmass : ∀ t ∈ Ico (0 : ℝ) 1, g t ≤ J / (1 - t)^3) :
    (∫ t in (0 : ℝ)..1, g t) ≤ (V + 1) * B ^ (2/3 : ℝ) * J ^ (1/3 : ℝ) := by
  let h := (J / B) ^ (1/3 : ℝ)
  have hh : 0 < h := Real.rpow_pos_of_pos (div_pos hJ hB) _
  have hcub : h ^ 3 = J / B := by
    dsimp [h]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hJ.le hB.le)]
    norm_num
  have hbal : J / h ^ 2 = B * h := (div_eq_iff (pow_ne_zero _ hh.ne')).mpr (by
    rw [show B * h * h ^ 2 = h ^ 3 * B by ring, hcub, div_mul_cancel₀ _ hB.ne'])
  have hsplit : B ^ (2/3 : ℝ) * B ^ (1/3 : ℝ) = B := by rw [← Real.rpow_add hB]; norm_num
  have hprod : B * h = B ^ (2/3 : ℝ) * J ^ (1/3 : ℝ) := by
    dsimp [h]
    rw [Real.div_rpow hJ.le hB.le, ← mul_div_assoc, div_eq_iff (Real.rpow_pos_of_pos hB _).ne']
    calc
      _ = (B ^ (2/3 : ℝ) * B ^ (1/3 : ℝ)) * J ^ (1/3 : ℝ) := by rw [hsplit]
      _ = _ := by ring
  rw [mul_assoc, ← hprod]
  by_cases hh1 : h ≤ 1
  · let b := 1 - h
    have hb0 : 0 ≤ b := sub_nonneg.mpr hh1
    have hb1 : b < 1 := sub_lt_self _ hh
    have hg₁ := hg.mono_set (c := 0) (d := b) (by
      simp only [uIcc_of_le hb0, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hb1.le)
    have hg₂ := hg.mono_set (c := b) (d := 1) (by
      simp only [uIcc_of_le hb1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left hb0)
    have hpos (u : ℝ) (hu : u ∈ [[0, b]]) : 0 < 1 - u :=
      sub_pos.mpr ((uIcc_of_le hb0 ▸ hu).2.trans_lt hb1)
    let dF (u : ℝ) := J / (1 - u)^3
    let F (u : ℝ) := J / (2*(1 - u)^2)
    have hc : ContinuousOn dF [[0,b]] := continuousOn_const.div
      ((continuousOn_const.sub continuousOn_id).pow 3) (fun u hu ↦ pow_ne_zero 3 (hpos u hu).ne')
    have hd (u : ℝ) (hu : u ∈ [[0,b]]) : HasDerivAt F (dF u) u := by
      have hsub := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      convert! (hasDerivAt_const u J).div ((hsub.pow 2).const_mul 2) (by
        change (2 : ℝ)*(1 - u)^2 ≠ 0
        exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (hpos u hu).ne')) using 1
      dsimp [dF]
      field_simp [(hpos u hu).ne']
      ring
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    have h₁ : (∫ t in 0..b, g t) ≤ J / h^2 := by
      calc
        _ ≤ ∫ t in 0..b, dF t := intervalIntegral.integral_mono_on hb0 hg₁ hc.intervalIntegrable
          fun t ht ↦ hmass t ⟨ht.1, ht.2.trans_lt hb1⟩
        _ = J/(2 * h^2) - J/2 := by simpa [dF, F, b] using hFTC
        _ ≤ J / h^2 := by
          have hp : 0 ≤ J / h ^ 2 := by positivity
          rw [show J / (2 * h^2) = (J / h^2) / 2 by ring]
          linarith
    have h₂ : (∫ t in b..1, g t) ≤ V * B * h := by
      calc
        _ ≤ ∫ _ in b..(1 : ℝ), V * B := intervalIntegral.integral_mono_on hb1.le hg₂
          intervalIntegrable_const (fun t ht ↦ hbound t ⟨hb0.trans ht.1, ht.2⟩)
        _ = _ := by simp [b]; ring
    rw [← intervalIntegral.integral_add_adjacent_intervals hg₁ hg₂]
    rw [hbal] at h₁
    linarith
  · have htop : (∫ t in (0 : ℝ)..1, g t) ≤ V * B := by
      simpa using intervalIntegral.integral_mono_on zero_le_one hg intervalIntegrable_const hbound
    have hh' : 1 ≤ h := (le_of_not_ge hh1)
    calc
      _ ≤ V * B := htop
      _ ≤ V * B * h := le_mul_of_one_le_right (by positivity) hh'
      _ ≤ _ := by nlinarith [mul_pos hB hh]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

/-- In three dimensions the average over chords ending at a fixed point interpolates
between the mass and supremum of a bounded nonnegative density. -/
theorem chord_interpolation (μ : Measure X) [μ.IsAddHaarMeasure] (hdim : Module.finrank ℝ X = 3)
    {T : Set X} (hT : μ T ≠ ⊤) (x : X) {F : X → ℝ} (hm : Measurable F)
    (hi : Integrable F μ) {B J : ℝ} (hB : 0 < B) (hJ : 0 < J)
    (hF : ∀ y, 0 ≤ F y ∧ F y ≤ B) (hmass : (∫ y, F y ∂μ) ≤ J) :
    IntegrableOn (fun a ↦ ∫ t in (0 : ℝ)..1, F (chord a x t)) T μ ∧
    (∫ a in T, (∫ t in (0 : ℝ)..1, F (chord a x t)) ∂μ) ≤
      (μ.real T + 1) * B ^ (2/3 : ℝ) * J ^ (1/3 : ℝ) := by
  let : IsFiniteMeasure (μ.restrict T) := ⟨by simpa using hT.lt_top⟩
  let : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  let f (t : ℝ) (a : X) := F (chord a x t)
  have hp : Continuous (fun p : ℝ × X ↦ chord p.2 x p.1) :=
    (continuous_fst.smul (continuous_const.sub continuous_snd)).add continuous_snd
  have hfm : Measurable f.uncurry := hm.comp hp.measurable
  have hfi : Integrable f.uncurry ((volume.restrict (Ioc (0 : ℝ) 1)).prod (μ.restrict T)) :=
    (integrable_const B).mono' hfm.aestronglyMeasurable (ae_of_all _ (fun p ↦
      (abs_of_nonneg (hF _).1).le.trans (hF _).2))
  refine ⟨?_, ?_⟩
  · simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact hfi.integral_prod_right
  have hswap := intervalIntegral_integral_swap (μ := μ.restrict T) (f := f) (a := 0) (b := 1)
    (by simpa only [uIoc_of_le zero_le_one] using hfi)
  rw [← hswap]
  apply chord_time_bound (measureReal_nonneg) hB hJ
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hfi.integral_prod_left)
  · intro t _
    have hfa : Integrable (f t) (μ.restrict T) :=
      (integrable_const B).mono' ((hfm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (ae_of_all _ fun a ↦ (abs_of_nonneg (hF _).1).le.trans (hF _).2)
    calc
      _ ≤ ∫ _ in T, B ∂μ := integral_mono hfa (integrable_const _) (fun _ ↦ (hF _).2)
      _ = _ := by simp
  · intro t ht
    have htpos := sub_pos.mpr ht.2
    have heq (a : X) : chord a x t = (1 - t) • a + t • x := by
      simp only [chord, smul_sub, sub_smul, one_smul]
      abel
    let G (a : X) := F (a + t • x)
    have hG : Integrable G μ := (measurePreserving_add_right μ (t • x)).integrable_comp_of_integrable hi
    have htint : Integrable (f t) μ := (hG.comp_smul htpos.ne').congr (ae_of_all _ fun a ↦
      congrArg F (heq a).symm)
    calc
      _ ≤ ∫ a, f t a ∂μ := setIntegral_le_integral htint (ae_of_all _ fun _ ↦ (hF _).1)
      _ = ∫ a, G ((1 - t) • a) ∂μ := integral_congr_ae (ae_of_all _ fun a ↦ congrArg F (heq a))
      _ = ((1 - t)^3)⁻¹ * ∫ a, F a ∂μ := by
        rw [Measure.integral_comp_smul_of_nonneg μ G (1 - t) (hR := htpos.le), hdim, smul_eq_mul]
        rw [show (∫ a, G a ∂μ) = ∫ a, F a ∂μ from integral_add_right_eq_self F _]
      _ ≤ _ := by rw [div_eq_inv_mul]; gcongr

/-- A smooth one-form on an open convex three-dimensional chart can be changed
by an exact form to a potential bounded by the two-thirds/one-third product of
its curvature bounds. The constant depends only on the support of the averaging
centers and their maximum distance from points of the chart. -/
theorem exists_small_gauge (μ : Measure X) [μ.IsAddHaarMeasure] (hdim : Module.finrank ℝ X = 3)
    {s T : Set X} (hopen : IsOpen s) (hs : Convex ℝ s) (hT : IsCompact T) (hTs : T ⊆ s)
    (hTpos : μ T ≠ 0) {d : ℝ} (hd : 0 ≤ d) (hdiam : ∀ x ∈ s, ∀ a ∈ T, ‖x - a‖ ≤ d)
    {A : X → X →L[ℝ] ℝ} (hA : ContDiffOn ℝ ∞ A s)
    {F : X → ℝ} (hFc : ContinuousOn F s) (hFi : IntegrableOn F s μ) {B J : ℝ}
    (hB : 0 < B) (hJ : 0 < J) (hcap : ∀ p ∈ s, 0 ≤ F p ∧ F p ≤ B)
    (hmass : (∫ p in s, F p ∂μ) ≤ J)
    (hcurv : ∀ p ∈ s, ∀ v w, |curv A p v w| ≤ F p * ‖v‖ * ‖w‖) :
    ∃ χ : X → ℝ, ContDiffOn ℝ ∞ χ s ∧ ∀ x ∈ s,
      ‖A x - fderiv ℝ χ x‖ ≤ (μ.real T)⁻¹ * (μ.real T + 1) * d * B ^ (2/3 : ℝ) * J ^ (1/3 : ℝ) := by
  classical
  let G := s.indicator F
  have hGm : Measurable G := by
    have hpiece : G = s.piecewise F (fun _ ↦ 0) := by
      ext p
      by_cases hp : p ∈ s <;> simp [G, hp]
    rw [hpiece]
    exact hFc.measurable_piecewise continuousOn_const hopen.measurableSet
  have hGi : Integrable G μ := hFi.integrable_indicator hopen.measurableSet
  have hGcap (p : X) : 0 ≤ G p ∧ G p ≤ B := by
    by_cases hp : p ∈ s
    · simpa only [G, indicator_of_mem hp] using hcap p hp
    · simp [G, indicator_of_notMem hp, hB.le]
  have hGmass : (∫ p, G p ∂μ) ≤ J := by simpa only [G, integral_indicator hopen.measurableSet] using hmass
  have hTfin := (hT.measure_lt_top (μ := μ)).ne
  let ν := (μ T)⁻¹ • μ
  have hν : ν T = 1 := ENNReal.inv_mul_cancel hTpos hTfin
  obtain ⟨χ, hχ, hrepr⟩ := exists_averagedGauge ν hopen hs hT hTs hν hA
  refine ⟨χ, hχ, fun x hx ↦ ?_⟩
  obtain ⟨hint, hnum⟩ := chord_interpolation μ hdim hTfin x hGm hGi hB hJ hGcap hGmass
  have hpos : 0 ≤ (μ.real T)⁻¹ := inv_nonneg.mpr measureReal_nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let K := d * ‖v‖
  have hK : 0 ≤ K := mul_nonneg hd (norm_nonneg v)
  let l (a : X) (t : ℝ) := t * curv A (chord a x t) (x - a) v
  have hlocal (a : X) (ha : a ∈ T) :
      ‖∫ t in (0 : ℝ)..1, l a t‖ ≤ K * ∫ t in (0 : ℝ)..1, G (chord a x t) := by
    have hm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : chord a x t ∈ s := hs.lineMap_mem (hTs ha) hx ht
    have hp : Continuous (chord a x) := (continuous_id.smul continuous_const).add continuous_const
    have hGc : ContinuousOn (fun t ↦ G (chord a x t)) [[(0 : ℝ),1]] := by
      rw [uIcc_of_le zero_le_one]
      exact (hFc.comp hp.continuousOn (fun t ht ↦ hm ht)).congr
        (fun t ht ↦ indicator_of_mem (hm ht) _)
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
      (continuousOn_const.mul hGc).intervalIntegrable
    filter_upwards with t ht
    have ht' := Ioc_subset_Icc_self ht
    have hf' := (hcap _ (hm ht')).1
    have hbd := hcurv _ (hm ht') (x - a) v
    dsimp only [l, K, Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1.le, show G (chord a x t) = _ from
      indicator_of_mem (hm ht') F]
    calc
      _ ≤ |curv A (chord a x t) (x - a) v| :=
        mul_le_of_le_one_left (abs_nonneg _) ht.2
      _ ≤ F (chord a x t) * d * ‖v‖ := hbd.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiam x hx a ha) hf') (norm_nonneg v))
      _ = _ := by ring
  have havg := norm_integral_le_of_norm_le (hint.const_mul K)
    (ae_restrict_of_forall_mem hT.measurableSet hlocal)
  rw [integral_const_mul] at havg
  have hval : A x v - fderiv ℝ χ x v = (μ.real T)⁻¹ * ∫ a in T, (∫ t in (0 : ℝ)..1, l a t) ∂μ := by
    simpa only [ν, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_inv,
      measureReal_def, smul_eq_mul, l] using hrepr x hx v
  change ‖A x v - fderiv ℝ χ x v‖ ≤ _
  rw [hval, norm_mul, Real.norm_eq_abs, abs_of_nonneg hpos]
  calc
    _ ≤ (μ.real T)⁻¹ * (K * ((μ.real T + 1) * B ^ (2/3 : ℝ) * J ^ (1/3 : ℝ))) :=
      mul_le_mul_of_nonneg_left (havg.trans (mul_le_mul_of_nonneg_left hnum hK)) hpos
    _ = _ := by dsimp [K]; ring

/-- A ball admits one interpolation constant for all smooth potentials on it. -/
theorem ball_gauge_constant (μ : Measure X) [μ.IsAddHaarMeasure] (hdim : Module.finrank ℝ X = 3)
    (z : X) {r : ℝ} (hr : 0 < r) : ∃ C > (0 : ℝ),
    ∀ (A : X → X →L[ℝ] ℝ) (F : X → ℝ) (B J : ℝ), 0 < B → 0 < J →
      ContDiffOn ℝ ∞ A (Metric.ball z r) → ContinuousOn F (Metric.ball z r) →
      (∀ p ∈ Metric.ball z r, 0 ≤ F p ∧ F p ≤ B) → (∫ p in Metric.ball z r, F p ∂μ) ≤ J →
      (∀ p ∈ Metric.ball z r, ∀ v w,
        |curv A p v w| ≤ F p * ‖v‖ * ‖w‖) →
      ∃ χ : X → ℝ, ContDiffOn ℝ ∞ χ (Metric.ball z r) ∧ ∀ x ∈ Metric.ball z r,
        ‖A x - fderiv ℝ χ x‖ ≤ C * B ^ (2/3 : ℝ) * J ^ (1/3 : ℝ) := by
  let T := Metric.closedBall z (r / 2)
  have hT : IsCompact T := isCompact_closedBall _ _
  have ht : 0 < μ T := Metric.measure_closedBall_pos μ z (half_pos hr)
  have hvol : 0 < μ.real T := ENNReal.toReal_pos ht.ne' (hT.measure_lt_top.ne)
  have hTs : T ⊆ Metric.ball z r := Metric.closedBall_subset_ball (half_lt_self hr)
  have hdiam : ∀ x ∈ Metric.ball z r, ∀ a ∈ T, ‖x - a‖ ≤ 2 * r := by
    intro x hx a ha
    rw [← dist_eq_norm]
    exact (dist_triangle x z a).trans (by
      have h₁ := Metric.mem_ball.mp hx
      have h₂ := Metric.mem_ball.mp (hTs ha)
      rw [dist_comm a z] at h₂
      linarith)
  refine ⟨(μ.real T)⁻¹ * (μ.real T + 1) * (2 * r), by positivity, ?_⟩
  intro A F B J hB hJ hA hFc hcap hmass hcurv
  have hi : IntegrableOn F (Metric.ball z r) μ :=
    (integrableOn_const (Metric.isBounded_ball.measure_lt_top.ne) (C := B)).mono'
      (hFc.aestronglyMeasurable measurableSet_ball)
      (ae_restrict_of_forall_mem measurableSet_ball fun p hp ↦ by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hcap p hp).1] using (hcap p hp).2)
  exact exists_small_gauge μ hdim Metric.isOpen_ball (convex_ball z r) hT hTs ht.ne'
    (by positivity) hdiam hA hFc hi hB hJ hcap hmass hcurv

end Submission.Lib.AveragedRadialGauge
