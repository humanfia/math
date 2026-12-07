import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.GreenPerron

/-!
# The Green function near its pole

`green p + log ‖ζ - ζ p‖` extends harmonically across `p` (for the chart `ζ` at `p`): it is
bounded on a punctured disk (from below by the truncated pole `logBump`, which belongs to the
Green family; from above by the maximum principle near a logarithmic pole), hence equals the
Poisson extension of its boundary values. The Green function is positive off its pole (strong
minimum principle on the connected surface `X \ {p}`).
-/

open Set Filter Topology Metric Rado

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem tendsto_chart_symm_nhdsNE (p : X) :
    Tendsto (chartAt ℂ p).symm (𝓝[≠] (chartAt ℂ p p)) (𝓝[≠] p) := by
  have hpe : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have hc : (chartAt ℂ p).symm (chartAt ℂ p p) = p := (chartAt ℂ p).left_inv hpe
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have := (chartAt ℂ p).continuousAt_symm ((chartAt ℂ p).map_source hpe)
    rw [ContinuousAt, hc] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ p).open_target.mem_nhds
      ((chartAt ℂ p).map_source hpe)), self_mem_nhdsWithin] with z hzt hz
    intro h
    apply hz
    calc z = chartAt ℂ p ((chartAt ℂ p).symm z) := ((chartAt ℂ p).right_inv hzt).symm
      _ = chartAt ℂ p p := by rw [show (chartAt ℂ p).symm z = p from h]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem chart_symm_ne_of_ne {p : X} {z : ℂ} (hz : z ∈ (chartAt ℂ p).target)
    (hzc : z ≠ chartAt ℂ p p) : (chartAt ℂ p).symm z ≠ p := fun h ↦ hzc <| by
  calc z = chartAt ℂ p ((chartAt ℂ p).symm z) := ((chartAt ℂ p).right_inv hz).symm
    _ = chartAt ℂ p p := by rw [h]

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- A punctured chart disk at `p` lies in the chart image of `X \ {p}`. -/
theorem mem_chartImage_compl {p : X} {z : ℂ} (hz : z ∈ (chartAt ℂ p).target)
    (hzc : z ≠ chartAt ℂ p p) : z ∈ chartImage (chartAt ℂ p) {p}ᶜ :=
  ⟨(chartAt ℂ p).symm z, ⟨chart_symm_ne_of_ne hz hzc, (chartAt ℂ p).map_target hz⟩,
    (chartAt ℂ p).right_inv hz⟩

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- A connected Riemann surface stays connected after removing a point. -/
theorem isConnected_compl_singleton_of_surface [T2Space X] [ConnectedSpace X] (p : X) :
    IsConnected ({p}ᶜ : Set X) := by
  have hpe : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (chartAt ℂ p).open_target _
    ((chartAt ℂ p).map_source hpe)
  set c := chartAt ℂ p p with hc
  have hD : IsOpen ((chartAt ℂ p).symm '' ball c r) :=
    (chartAt ℂ p).symm.isOpen_image_of_subset_source isOpen_ball hball
  have hpD : p ∈ (chartAt ℂ p).symm '' ball c r := ⟨c, mem_ball_self hr, (chartAt ℂ p).left_inv hpe⟩
  have hDK : (chartAt ℂ p).symm '' ball c r \ {p} =
      (chartAt ℂ p).symm '' {z : ℂ | 0 < ‖z - c‖ ∧ ‖z - c‖ < r} := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hzp⟩
      refine ⟨z, ⟨norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hzp ?_), by
        rwa [mem_ball, dist_eq_norm] at hz⟩, rfl⟩
      rw [h, hc, (chartAt ℂ p).left_inv hpe]; rfl
    · rintro ⟨z, ⟨hz0, hzr⟩, rfl⟩
      have hzb : z ∈ ball c r := by rwa [mem_ball, dist_eq_norm]
      exact ⟨⟨z, hzb, rfl⟩, chart_symm_ne_of_ne (hball hzb)
        (fun h ↦ by rw [h, sub_self, norm_zero] at hz0; exact lt_irrefl _ hz0)⟩
  have hconn : IsConnected ((chartAt ℂ p).symm '' ball c r \ {p}) := by
    rw [hDK]
    refine (isConnected_annulus c le_rfl hr).image _ ((chartAt ℂ p).continuousOn_symm.mono ?_)
    intro z hz
    exact hball (by rw [mem_ball, dist_eq_norm]; exact hz.2)
  have := isConnected_sdiff_of_connected_collar isOpen_univ isConnected_univ isClosed_singleton
    hD (singleton_subset_iff.mpr hpD) (subset_univ _) hconn
  rwa [← compl_eq_univ_sdiff] at this

/-- **Strong minimum principle**, with holes: a nonnegative harmonic function on an open
`W ⊆ Y`, `Y` preconnected, which is `≥ 1` near the points of `Y \ W` and vanishes somewhere,
vanishes on all of `Y`, and then `W = Y`. -/
theorem eq_zero_of_harmonic_nonneg {k : X → ℝ} {Y W : Set X} (hYc : IsPreconnected Y)
    (hWo : IsOpen W) (hWY : W ⊆ Y) (hk : SurfaceHarmonicOn k W) (hk0 : ∀ y ∈ W, 0 ≤ k y)
    (hholes : ∀ y ∈ Y \ W, ∀ᶠ z in 𝓝 y, z ∈ W → 1 ≤ k z) {x : X} (hx : x ∈ W)
    (hkx : k x = 0) : Y ⊆ W ∧ ∀ y ∈ Y, k y = 0 := by
  set E : Set X := {y | y ∈ W ∧ k y = 0} with hEdef
  have hEo : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyW, hy0⟩
    have hsub : SurfaceSubharmonicOn (-k) W := hk.neg.surfaceSubharmonicOn
    have hmax : IsLocalMax (-k) y := by
      filter_upwards [hWo.mem_nhds hyW] with z hz
      simp only [Pi.neg_apply, hy0, neg_zero, neg_nonpos]
      exact hk0 z hz
    filter_upwards [surfaceSubharmonicOn_eventually_eq_of_isLocalMax hWo hsub hyW hmax,
      hWo.mem_nhds hyW] with z hz hzW
    refine ⟨hzW, ?_⟩
    simp only [Pi.neg_apply, hy0, neg_zero, neg_eq_zero] at hz
    exact hz
  have hYE : Y ⊆ E := by
    refine hYc.subset_of_closure_inter_subset hEo ⟨x, hWY hx, hx, hkx⟩ ?_
    rintro y ⟨hycl, hyY⟩
    have hne : (𝓝[E] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hycl
    by_cases hyW : y ∈ W
    · refine ⟨hyW, ?_⟩
      have hcont : ContinuousAt k y := hk.continuousOn.continuousAt (hWo.mem_nhds hyW)
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall (s := E) fun z hz ↦ hz.2.symm))
    · exfalso
      have h1 : ∀ᶠ z in 𝓝[E] y, z ∈ W → 1 ≤ k z := nhdsWithin_le_nhds (hholes y ⟨hyY, hyW⟩)
      obtain ⟨z, hz1, hz2⟩ := (h1.and self_mem_nhdsWithin).exists
      have := hz1 hz2.1
      rw [hz2.2] at this
      linarith
  exact ⟨fun y hy ↦ (hYE hy).1, fun y hy ↦ (hYE hy).2⟩

open Classical in
/-- The truncated logarithmic pole `max 0 (log R - log ‖ζ - ζ p‖)` in the chart `ζ` at `p`. -/
noncomputable def logBump (p : X) (R : ℝ) : X → ℝ := fun x ↦
  if x ∈ (chartAt ℂ p).source then
    max 0 (Real.log R - Real.log ‖chartAt ℂ p x - chartAt ℂ p p‖) else 0

theorem logBump_mem_greenFamily [T2Space X] {p : X} {R : ℝ} (hR : 0 < R)
    (hRt : closedBall (chartAt ℂ p p) R ⊆ (chartAt ℂ p).target) :
    logBump p R ∈ greenFamily p := by
  have hpζ : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  set D := (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) R with hD
  have hDc : IsCompact D :=
    (isCompact_closedBall _ R).image_of_continuousOn ((chartAt ℂ p).continuousOn_symm.mono hRt)
  have hDs : D ⊆ (chartAt ℂ p).source := by
    rintro _ ⟨z, hz, rfl⟩; exact (chartAt ℂ p).map_target (hRt hz)
  have hpD : p ∈ D := ⟨chartAt ℂ p p, mem_closedBall_self hR.le, (chartAt ℂ p).left_inv hpζ⟩
  have hzero : ∀ x ∉ D, logBump p R x = 0 := by
    intro x hx
    simp only [logBump]
    split_ifs with hxs
    · have hlt : R < ‖chartAt ℂ p x - chartAt ℂ p p‖ := by
        by_contra hle
        push Not at hle
        exact hx ⟨chartAt ℂ p x, by rw [mem_closedBall, dist_eq_norm]; exact hle,
          (chartAt ℂ p).left_inv hxs⟩
      have : Real.log R ≤ Real.log ‖chartAt ℂ p x - chartAt ℂ p p‖ := Real.log_le_log hR hlt.le
      exact max_eq_left (by linarith)
    · rfl
  have hharm : SurfaceHarmonicOn
      (fun x ↦ Real.log R - Real.log ‖chartAt ℂ p x - chartAt ℂ p p‖)
      ((chartAt ℂ p).source ∩ {p}ᶜ) := by
    refine surfaceHarmonicOn_sub (surfaceHarmonicOn_const _)
      (surfaceHarmonicOn_log_norm ((holomorphicOn_chart_sub p _).mono inter_subset_left) ?_)
    rintro x ⟨hxs, hxp⟩ h
    exact hxp ((chartAt ℂ p).injOn hxs hpζ (sub_eq_zero.mp h))
  refine ⟨?_, ?_, ⟨D, hDc, hzero⟩, max (Real.log R) 0, ?_⟩
  · refine SurfaceSubharmonicOn.of_locally fun x hx ↦ ?_
    by_cases hxs : x ∈ (chartAt ℂ p).source
    · refine ⟨(chartAt ℂ p).source ∩ {p}ᶜ,
        (chartAt ℂ p).open_source.inter isOpen_compl_singleton, ⟨hxs, hx⟩, inter_subset_right, ?_⟩
      refine surfaceSubharmonicOn_congr
        ((surfaceSubharmonicOn_const 0).max hharm.surfaceSubharmonicOn) ?_
      intro y hy
      simp only [logBump, hy.1, ite_true]
    · refine ⟨Dᶜ, hDc.isClosed.isOpen_compl, fun h ↦ hxs (hDs h), fun y hy hyp ↦ hy ?_, ?_⟩
      · rw [show y = p from hyp]; exact hpD
      · exact surfaceSubharmonicOn_congr (surfaceSubharmonicOn_const 0) fun y hy ↦ hzero y hy
  · intro x
    simp only [logBump]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds hpζ),
      (tendsto_log_norm_chart p).eventually_le_atBot 0] with x hxs hxL
    simp only [logBump, hxs, ite_true]
    exact max_le (by linarith [le_max_right (Real.log R) 0])
      (by linarith [le_max_left (Real.log R) 0])

section Pole

variable [T2Space X] [ConnectedSpace X] {p : X} {F : X → ℂ}

theorem log_sub_le_green (hF : HolomorphicOn F univ) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (hFp : F p = 0) (hFne : ∃ x, F x ≠ 0) {R : ℝ} (hR : 0 < R)
    (hRt : closedBall (chartAt ℂ p p) R ⊆ (chartAt ℂ p).target) {x : X}
    (hxs : x ∈ (chartAt ℂ p).source) (hxp : x ≠ p) :
    Real.log R - Real.log ‖chartAt ℂ p x - chartAt ℂ p p‖ ≤ green p x := by
  have := le_green hF hF1 hFp hFne (logBump_mem_greenFamily hR hRt) hxp
  simp only [logBump, hxs, ite_true] at this
  exact (le_max_right _ _).trans this

theorem green_le_log_div_add (hF : HolomorphicOn F univ) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (hFp : F p = 0) (hFne : ∃ x, F x ≠ 0) {R : ℝ} (hR : 0 < R)
    (hRt : closedBall (chartAt ℂ p p) R ⊆ (chartAt ℂ p).target) :
    ∃ M, ∀ z ∈ ball (chartAt ℂ p p) R, z ≠ chartAt ℂ p p →
      green p ((chartAt ℂ p).symm z) ≤ Real.log (R / ‖z - chartAt ℂ p p‖) + M := by
  have hpζ : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have hζ : chartAt ℂ p ∈ riemannAtlas X := chartAt_mem_riemannAtlas p
  have hgh := surfaceHarmonicOn_green hF hF1 hFp hFne
  have hsub : closedBall (chartAt ℂ p p) R \ {chartAt ℂ p p} ⊆ chartImage (chartAt ℂ p) {p}ᶜ :=
    fun z hz ↦ mem_chartImage_compl (hRt hz.1) hz.2
  have hsph : sphere (chartAt ℂ p p) R ⊆ closedBall (chartAt ℂ p p) R \ {chartAt ℂ p p} :=
    fun z hz ↦ ⟨sphere_subset_closedBall hz, fun h ↦ by
      rw [show z = chartAt ℂ p p from h, mem_sphere, dist_self] at hz; exact hR.ne' hz.symm⟩
  have hgc : ContinuousOn (green p ∘ (chartAt ℂ p).symm) (sphere (chartAt ℂ p p) R) :=
    (continuousOn_comp_chart_symm _ hgh.continuousOn).mono (hsph.trans hsub)
  obtain ⟨M, hM⟩ := (isCompact_sphere _ R).bddAbove_image hgc
  refine ⟨M, fun z hz hzc ↦ green_le fun v hv ↦ ?_⟩
  have hf : SubMeanOn (v ∘ (chartAt ℂ p).symm) (ball (chartAt ℂ p p) R \ {chartAt ℂ p p}) :=
    (hv.1.subMeanOn _ hζ).mono fun w hw ↦ hsub ⟨ball_subset_closedBall hw.1, hw.2⟩
  have hfc : ContinuousOn (v ∘ (chartAt ℂ p).symm)
      (closedBall (chartAt ℂ p p) R \ {chartAt ℂ p p}) :=
    (continuousOn_comp_chart_symm _ hv.1.continuousOn).mono hsub
  obtain ⟨C, hC⟩ := hv.2.2.2
  have hsing : ∀ᶠ w in 𝓝[≠] (chartAt ℂ p p),
      (v ∘ (chartAt ℂ p).symm) w ≤ C - 1 * Real.log ‖w - chartAt ℂ p p‖ := by
    filter_upwards [(tendsto_chart_symm_nhdsNE p).eventually hC,
      nhdsWithin_le_nhds ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source hpζ))]
      with w hw hwt
    rw [one_mul]
    rw [(chartAt ℂ p).right_inv hwt] at hw
    exact hw
  have hMv : ∀ w ∈ sphere (chartAt ℂ p p) R, (v ∘ (chartAt ℂ p).symm) w ≤ M := by
    intro w hw
    have hw' := hsph hw
    exact (le_green hF hF1 hFp hFne hv (chart_symm_ne_of_ne (hRt hw'.1) hw'.2)).trans
      (hM ⟨w, hw, rfl⟩)
  have := le_mul_log_add_of_subMeanOn hR hf hfc hsing hMv z hz hzc
  rwa [one_mul] at this

/-- **The logarithmic singularity of the Green function.** Near `p`, `green p` is a harmonic
function minus `log ‖ζ - ζ p‖`. -/
theorem exists_harmonic_green_add_log (hF : HolomorphicOn F univ) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (hFp : F p = 0) (hFne : ∃ x, F x ≠ 0) :
    ∃ V₀ : Set X, IsOpen V₀ ∧ p ∈ V₀ ∧ V₀ ⊆ (chartAt ℂ p).source ∧ ∃ h : X → ℝ,
      SurfaceHarmonicOn h V₀ ∧
        ∀ x ∈ V₀, x ≠ p → green p x = h x - Real.log ‖chartAt ℂ p x - chartAt ℂ p p‖ := by
  have hpζ : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp (chartAt ℂ p).open_target _
    ((chartAt ℂ p).map_source hpζ)
  set R := R₀ / 2 with hRdef
  have hR : 0 < R := by positivity
  have hRt : closedBall (chartAt ℂ p p) R ⊆ (chartAt ℂ p).target :=
    (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨M, hM⟩ := green_le_log_div_add hF hF1 hFp hFne hR hRt
  have hgh := surfaceHarmonicOn_green hF hF1 hFp hFne
  set c := chartAt ℂ p p with hc
  set d : ℂ → ℝ := fun z ↦ green p ((chartAt ℂ p).symm z) + Real.log ‖z - c‖ with hd
  have hsub : closedBall c R \ {c} ⊆ chartImage (chartAt ℂ p) {p}ᶜ :=
    fun z hz ↦ mem_chartImage_compl (hRt hz.1) hz.2
  have hsph : sphere c R ⊆ closedBall c R \ {c} :=
    fun z hz ↦ ⟨sphere_subset_closedBall hz, fun h ↦ by
      rw [show z = c from h, mem_sphere, dist_self] at hz; exact hR.ne' hz.symm⟩
  have hdh : InnerProductSpace.HarmonicOnNhd d (ball c R \ {c}) := by
    intro z hz
    exact (hgh _ (chartAt_mem_riemannAtlas p) z
      (hsub ⟨ball_subset_closedBall hz.1, hz.2⟩)).add (harmonicOnNhd_log_norm_sub c z hz.2)
  have hdc : ContinuousOn d (closedBall c R \ {c}) := by
    refine ((continuousOn_comp_chart_symm _ hgh.continuousOn).mono hsub).add ?_
    refine ContinuousOn.log (by fun_prop) fun z hz ↦ ?_
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.2)
  have hds : ContinuousOn d (sphere c R) := hdc.mono hsph
  set P := poissonExtension d c R with hP
  have hPh : InnerProductSpace.HarmonicOnNhd P (ball c R) := poissonExtension_harmonicOnNhd hR hds
  have hPc : ContinuousOn P (closedBall c R) := poissonExtension_continuousOn hR hds
  have hPs : EqOn P d (sphere c R) := poissonExtension_eqOn_sphere hR hds
  obtain ⟨Pmax, hPmax⟩ := (isCompact_closedBall c R).bddAbove_image hPc
  obtain ⟨Pmin, hPmin⟩ := (isCompact_closedBall c R).bddBelow_image hPc
  have hdup : ∀ z ∈ ball c R, z ≠ c → d z ≤ Real.log R + M := by
    intro z hz hzc
    have h1 := hM z hz hzc
    have hpos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
    rw [Real.log_div hR.ne' hpos.ne'] at h1
    simp only [hd]
    linarith
  have hdlow : ∀ z ∈ ball c R, z ≠ c → Real.log R ≤ d z := by
    intro z hz hzc
    have hzt := hRt (ball_subset_closedBall hz)
    have h1 := log_sub_le_green hF hF1 hFp hFne hR hRt ((chartAt ℂ p).map_target hzt)
      (chart_symm_ne_of_ne hzt hzc)
    rw [(chartAt ℂ p).right_inv hzt] at h1
    simp only [hd]
    linarith
  have hmean : MeanEqOn (fun z ↦ d z - P z) (ball c R \ {c}) :=
    HarmonicOnNhd.meanEqOn fun z hz ↦ (hdh z hz).sub (hPh z hz.1)
  have hmean' : MeanEqOn (fun z ↦ P z - d z) (ball c R \ {c}) :=
    HarmonicOnNhd.meanEqOn fun z hz ↦ (hPh z hz.1).sub (hdh z hz)
  have hle1 : ∀ z ∈ ball c R, z ≠ c → d z - P z ≤ 0 := by
    have key := le_mul_log_add_of_subMeanOn (a := 0) (f := fun z ↦ d z - P z) hR
      hmean.subMeanOn (hdc.sub (hPc.mono sdiff_subset)) (C := Real.log R + M - Pmin) ?_
      (M := 0) ?_
    · intro z hz hzc
      have := key z hz hzc
      simpa using this
    · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds c hR), self_mem_nhdsWithin]
        with z hz hzc
      have h1 := hdup z hz hzc
      have h2 := hPmin ⟨z, ball_subset_closedBall hz, rfl⟩
      simp only [zero_mul, sub_zero]
      linarith
    · intro z hz
      simp [hPs hz]
  have hle2 : ∀ z ∈ ball c R, z ≠ c → P z - d z ≤ 0 := by
    have key := le_mul_log_add_of_subMeanOn (a := 0) (f := fun z ↦ P z - d z) hR
      hmean'.subMeanOn ((hPc.mono sdiff_subset).sub hdc) (C := Pmax - Real.log R) ?_
      (M := 0) ?_
    · intro z hz hzc
      have := key z hz hzc
      simpa using this
    · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds c hR), self_mem_nhdsWithin]
        with z hz hzc
      have h1 := hdlow z hz hzc
      have h2 := hPmax ⟨z, ball_subset_closedBall hz, rfl⟩
      simp only [zero_mul, sub_zero]
      linarith
    · intro z hz
      simp [hPs hz]
  have hbt : ball c R ⊆ (chartAt ℂ p).target := ball_subset_closedBall.trans hRt
  refine ⟨(chartAt ℂ p).symm '' ball c R,
    (chartAt ℂ p).symm.isOpen_image_of_subset_source isOpen_ball hbt,
    ⟨c, mem_ball_self hR, (chartAt ℂ p).left_inv hpζ⟩,
    by rintro _ ⟨z, hz, rfl⟩; exact (chartAt ℂ p).map_target (hbt hz),
    fun x ↦ P (chartAt ℂ p x), ?_, ?_⟩
  · refine SurfaceHarmonicOn.of_chartwise ?_
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨chartAt ℂ p, chartAt_mem_riemannAtlas p, (chartAt ℂ p).map_target (hbt hz), ?_⟩
    rw [(chartAt ℂ p).right_inv (hbt hz)]
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mpr (hPh z hz)
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp only [Function.comp_apply, (chartAt ℂ p).right_inv (hbt hw)]
  · rintro _ ⟨z, hz, rfl⟩ hzp
    have hzc : z ≠ c := fun h ↦ hzp (by rw [h, hc, (chartAt ℂ p).left_inv hpζ])
    beta_reduce
    rw [(chartAt ℂ p).right_inv (hbt hz)]
    have h1 := hle1 z hz hzc
    have h2 := hle2 z hz hzc
    simp only [hd] at h1 h2
    linarith

/-- The Green function is positive off its pole. -/
theorem green_pos (hF : HolomorphicOn F univ) (hF1 : ∀ x, ‖F x‖ ≤ 1)
    (hFp : F p = 0) (hFne : ∃ x, F x ≠ 0) {x : X} (hx : x ≠ p) : 0 < green p x := by
  rcases (green_nonneg hF hF1 hFp hFne hx).lt_or_eq with h | h
  · exact h
  exfalso
  have hpζ : p ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.mp (chartAt ℂ p).open_target _
    ((chartAt ℂ p).map_source hpζ)
  set R := R₀ / 2 with hRdef
  have hR : 0 < R := by positivity
  have hRt : closedBall (chartAt ℂ p p) R ⊆ (chartAt ℂ p).target :=
    (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨-, hzero⟩ := eq_zero_of_harmonic_nonneg
    (isConnected_compl_singleton_of_surface p).isPreconnected isOpen_compl_singleton subset_rfl
    (surfaceHarmonicOn_green hF hF1 hFp hFne) (fun y hy ↦ green_nonneg hF hF1 hFp hFne hy)
    (fun y hy ↦ (hy.2 hy.1).elim) hx h.symm
  -- a point near `p` where the Green function is positive
  have hN : IsOpen ((chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' ball (chartAt ℂ p p) R) :=
    (chartAt ℂ p).continuousOn.isOpen_inter_preimage (chartAt ℂ p).open_source isOpen_ball
  obtain ⟨y, ⟨hys, hyb⟩, hyp⟩ := exists_mem_ne_of_isOpen hN ⟨hpζ, mem_ball_self (x := chartAt ℂ p p) hR⟩ p
  have h1 := log_sub_le_green hF hF1 hFp hFne hR hRt hys hyp
  rw [hzero y hyp] at h1
  have hpos : 0 < ‖chartAt ℂ p y - chartAt ℂ p p‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyp ((chartAt ℂ p).injOn hys hpζ h))
  have hlt : ‖chartAt ℂ p y - chartAt ℂ p p‖ < R := by
    rwa [mem_preimage, mem_ball, dist_eq_norm] at hyb
  have := Real.log_lt_log hpos hlt
  linarith

end Pole

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
