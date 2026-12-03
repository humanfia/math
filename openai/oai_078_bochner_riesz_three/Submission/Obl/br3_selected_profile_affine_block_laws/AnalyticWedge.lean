/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AnalyticWedge.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/AnalyticWedge.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o103, branch x0379, commit 0d4e209c639bc053dd5d9470399f9563b10056cf.
Source: Submission/Obl/br3_critical_aspect_plane_certificate/Wedge.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticChain

/-!
# The earlier-time X wedge inequality

Written by session x0379 (Mathlib only).  From the X-prefix gain at the path,
the nonpositive mixed differences of the profile and the affine blow-ups of the
profile in the clock-zero direction at almost every plane point, we prove the
wedge inequality of the o103 certificate:
`∫_{b(u)}^{b(u)+l h} x(i, u-h) di ≥ γ l h` for almost every small `h`.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticCertificate

open MeasureTheory Filter Topology Set

theorem measurableSet_strip : MeasurableSet strip :=
  measurable_snd measurableSet_Ioo

/-- An almost-everywhere statement on the strip holds on almost every
horizontal line `u - h`, for almost every `i`. -/
theorem ae_slices_of_ae_strip {p : ℝ × ℝ → Prop} (hp : ∀ᵐ q ∂volume.restrict strip, p q)
    (u : ℝ) :
    ∀ᵐ h ∂(volume : Measure ℝ), ∀ᵐ i ∂(volume : Measure ℝ),
      (i, u - h) ∈ strip → p (i, u - h) := by
  have h1 : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), q ∈ strip → p q :=
    (ae_restrict_iff' measurableSet_strip).mp hp
  have hT : MeasurePreserving (fun z : ℝ × ℝ => (z.2, u - z.1))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
    have hm : MeasurePreserving (Prod.map (fun h : ℝ => u - h) id)
        ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) u).prod
        (MeasurePreserving.id (volume : Measure ℝ))
    exact (Measure.measurePreserving_swap.comp hm)
  rw [Measure.volume_eq_prod] at h1
  have h2 := hT.quasiMeasurePreserving.ae h1
  exact Measure.ae_ae_of_ae_prod h2

namespace ClockSetting

variable {m : ℝ} (σ : ClockSetting m)

theorem exists_ι (k : Fin σ.n) : ∃ j, σ.ι j = k := by
  classical
  by_contra h
  push Not at h
  have := σ.weight_sum k
  rw [Finset.filter_false_of_mem (fun j _ => h j), Finset.sum_empty] at this
  exact zero_ne_one this

theorem min_le_clock (hm : 0 < m) {k : Fin σ.n} (hk : (k : ℕ) ≠ 0) : min 1 m ≤ σ.c k := by
  obtain ⟨j, rfl⟩ := σ.exists_ι k
  rw [σ.clock j]
  fin_cases j
  · exact absurd σ.first hk
  · simp [certClock]
  · simp [certClock]
  · simp only [certClock]
    simp only [Fin.reduceFinMk, Matrix.cons_val]
    exact (min_le_left _ _).trans (by linarith)

theorem norm_eX : ‖σ.eX‖ = 1 := by
  unfold ClockSetting.eX
  rw [Pi.norm_single]; simp

end ClockSetting

/-- The wedge inequality from the X-prefix gain, mixed signs and blow-ups. -/
theorem wedge_of_blowup {γ m : ℝ} (hm : 0 < m) (σ : ClockSetting m)
    {f : (Fin (σ.n + 1) → ℝ) → ℝ} {K : NNReal} (hf : LipschitzWith K f)
    (hmix : MixedNonpos σ f) (b : ℝ → ℝ) {x : ℝ × ℝ → ℝ} (hx : Measurable x) {M : ℝ}
    (hxb : ∀ q, 0 ≤ x q ∧ x q ≤ M)
    (hblow : ∀ᵐ q ∂volume.restrict strip, ∃ hs : ℕ → ℝ, (∀ l, 0 < hs l) ∧
      Tendsto hs atTop (𝓝 0) ∧
      Tendsto (fun l => (f (σ.plane q + hs l • σ.eX) - f (σ.plane q)) / hs l) atTop (𝓝 (x q)))
    (hgain : ∀ u ∈ Ioo (0:ℝ) 1, ∃ μ : ℝ, 0 < μ ∧ ∀ d : ℝ, 0 ≤ d → d ≤ μ →
      γ * d ≤ f (σ.plane (b u, u) + d • σ.eX) - f (σ.plane (b u, u))) :
    ∀ l : ℝ, 0 < l → l < min 1 m → ∀ u ∈ Ioo (0:ℝ) 1, ∃ e : ℝ, 0 < e ∧ e < u ∧
      ∀ᵐ h ∂volume.restrict (Ioo (0:ℝ) e), γ * l * h ≤ ∫ i in Icc (b u) (b u + l * h), x (i, u - h) := by
  intro l hl hlm u hu
  obtain ⟨μ, hμ, hgu⟩ := hgain u hu
  set b0 := b u with hb0
  set g : ℝ → ℝ := fun d => f (σ.plane (b0, u) + d • σ.eX) - f (σ.plane (b0, u)) with hg
  -- `g` is Lipschitz
  have hgL : LipschitzWith K g := by
    refine LipschitzWith.of_dist_le_mul fun d d' => ?_
    have := hf.dist_le_mul (σ.plane (b0, u) + d • σ.eX) (σ.plane (b0, u) + d' • σ.eX)
    have e1 : dist (σ.plane (b0, u) + d • σ.eX) (σ.plane (b0, u) + d' • σ.eX) = dist d d' := by
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, σ.norm_eX, mul_one,
        Real.dist_eq, Real.norm_eq_abs]
    rw [e1] at this
    simpa [hg, Real.dist_eq] using this
  set e := min (u / 2) (μ / l) with he
  have he0 : 0 < e := lt_min (by linarith [hu.1]) (div_pos hμ hl)
  have heu : e < u := (min_le_left _ _).trans_lt (by linarith [hu.1])
  refine ⟨e, he0, heu, ?_⟩
  -- the almost-everywhere sets
  have hslices := ae_slices_of_ae_strip hblow u
  have hdiff : ∀ᵐ i ∂(volume : Measure ℝ), DifferentiableAt ℝ g (i - b0) := by
    have h0 : ∀ᵐ d ∂(volume : Measure ℝ), DifferentiableAt ℝ g d := hgL.ae_differentiableAt
    exact (measurePreserving_sub_right volume b0).quasiMeasurePreserving.ae h0
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hslices] with h hgood hh
  have hh0 : 0 < h := hh.1
  have hhe : h < e := hh.2
  have hhu : h < u := hhe.trans heu
  have hlh : l * h ≤ μ := by
    have : h ≤ μ / l := hhe.le.trans (min_le_right _ _)
    rw [le_div_iff₀ hl] at this; linarith
  -- the pointwise derivative comparison
  have hcmp : ∀ᵐ i ∂(volume.restrict (Icc b0 (b0 + l * h))),
      deriv g (i - b0) ≤ x (i, u - h) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hgood, hdiff] with i hi hdi hiI
    have hstrip : (i, u - h) ∈ strip := ⟨by simp; linarith, by simp; linarith [hu.2]⟩
    obtain ⟨hs, hs0, hslim, hlim⟩ := hi hstrip
    have hbi : b0 ≤ i := hiI.1
    have hib : ∀ k : Fin σ.n, (k : ℕ) ≠ 0 → i - b0 ≤ σ.c k * h := by
      intro k hk
      have h1 := σ.min_le_clock hm hk
      have h2 : i - b0 ≤ l * h := by linarith [hiI.2]
      nlinarith
    have hineq : ∀ n, (g (i - b0 + hs n) - g (i - b0)) / hs n ≤
        (f (σ.plane (i, u - h) + hs n • σ.eX) - f (σ.plane (i, u - h))) / hs n := by
      intro n
      apply div_le_div_of_nonneg_right _ (hs0 n).le
      have := σ.increment_antitone hmix (b := b0) (i := i) (u := u) (h := h) (t := hs n)
        hh0 hhu hu.2 hbi hib (hs0 n).le
      simp only [hg]
      rw [add_smul, ← add_assoc]
      linarith
    have hderiv : Tendsto (fun n => (g (i - b0 + hs n) - g (i - b0)) / hs n) atTop
        (𝓝 (deriv g (i - b0))) := by
      have h1 := hdi.hasDerivAt.tendsto_slope_zero
      have h2 : Tendsto hs atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hslim
          (Eventually.of_forall fun n => (hs0 n).ne')
      have := h1.comp h2
      refine this.congr fun n => ?_
      simp [div_eq_inv_mul]
    exact le_of_tendsto_of_tendsto hderiv hlim (Eventually.of_forall hineq)
  -- integrate
  have hint_x : IntegrableOn (fun i => x (i, u - h)) (Icc b0 (b0 + l * h)) := by
    refine Measure.integrableOn_of_bounded (M := M) measure_Icc_lt_top.ne
      (hx.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hxb _).1]; exact (hxb _).2
  have hderiv_bd : ∀ d, |deriv g d| ≤ K := by
    intro d
    have := norm_deriv_le_of_lipschitz (x₀ := d) hgL
    simpa [Real.norm_eq_abs] using this
  have hint_g : IntegrableOn (fun i => deriv g (i - b0)) (Icc b0 (b0 + l * h)) := by
    refine Measure.integrableOn_of_bounded (M := K) measure_Icc_lt_top.ne
      ((measurable_deriv g).comp (measurable_id.sub_const b0)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun i => by rw [Real.norm_eq_abs]; exact hderiv_bd _
  have hmono : ∫ i in Icc b0 (b0 + l * h), deriv g (i - b0) ≤
      ∫ i in Icc b0 (b0 + l * h), x (i, u - h) :=
    integral_mono_ae hint_g hint_x hcmp
  have hle : b0 ≤ b0 + l * h := by nlinarith
  have hftc : ∫ i in Icc b0 (b0 + l * h), deriv g (i - b0) = g (l * h) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_comp_sub_right (fun d => deriv g d) b0]
    simp only [sub_self, add_sub_cancel_left]
    rw [(hgL.lipschitzOnWith (s := uIcc 0 (l * h))).absolutelyContinuousOnInterval.integral_deriv_eq_sub]
    simp [hg]
  have hgain' := hgu (l * h) (by positivity) hlh
  have : γ * l * h = γ * (l * h) := by ring
  rw [this]
  calc γ * (l * h) ≤ g (l * h) := hgain'
    _ = _ := hftc.symm
    _ ≤ _ := hmono

end Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticCertificate
