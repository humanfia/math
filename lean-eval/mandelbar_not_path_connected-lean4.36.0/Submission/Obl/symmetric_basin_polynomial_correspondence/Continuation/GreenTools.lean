import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.SurfacePotential
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.GreenBasics
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.GreenConjugate

/-!
# Tools for Green functions on Riemann surfaces

Algebra of (sub)harmonic functions on a Riemann surface, harmonicity of `log ‖ψ‖` for a
nonvanishing holomorphic `ψ`, isolated zeros, linearity of the Poisson extension and of the
harmonic replacement, and a maximum principle on a punctured disk with a weighted logarithmic
pole.
-/

open Set Filter Topology Metric Rado

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

section Algebra

variable {u v h : X → ℝ} {s : Set X}

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem surfaceHarmonicOn_const_mul (a : ℝ) (hh : SurfaceHarmonicOn h s) :
    SurfaceHarmonicOn (fun x ↦ a * h x) s := fun e he z hz ↦
  (hh e he z hz).const_smul (c := a)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem surfaceHarmonicOn_add (hu : SurfaceHarmonicOn u s) (hh : SurfaceHarmonicOn h s) :
    SurfaceHarmonicOn (fun x ↦ u x + h x) s := fun e he z hz ↦
  (hu e he z hz).add (hh e he z hz)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem surfaceHarmonicOn_sub (hu : SurfaceHarmonicOn u s) (hh : SurfaceHarmonicOn h s) :
    SurfaceHarmonicOn (fun x ↦ u x - h x) s := fun e he z hz ↦
  (hu e he z hz).sub (hh e he z hz)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem surfaceHarmonicOn_const (a : ℝ) : SurfaceHarmonicOn (fun _ : X ↦ a) s :=
  fun _ _ _ _ ↦ InnerProductSpace.harmonicAt_const a

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- Harmonicity is a local property. -/
theorem surfaceHarmonicOn_of_locally
    (hloc : ∀ x ∈ s, ∃ V, x ∈ V ∧ SurfaceHarmonicOn u V) : SurfaceHarmonicOn u s := by
  rintro e he z ⟨x, ⟨hxs, hxe⟩, rfl⟩
  obtain ⟨V, hxV, hV⟩ := hloc x hxs
  exact hV e he (e x) ⟨x, ⟨hxV, hxe⟩, rfl⟩

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- Harmonicity transfers along equality on an open set. -/
theorem surfaceHarmonicOn_congr (hs : IsOpen s) (hu : SurfaceHarmonicOn u s)
    (heq : EqOn v u s) : SurfaceHarmonicOn v s := by
  rintro e he z ⟨x, ⟨hxs, hxe⟩, rfl⟩
  have hopen : IsOpen (chartImage e s) := isOpen_chartImage e hs
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).mpr
    (hu e he (e x) ⟨x, ⟨hxs, hxe⟩, rfl⟩)
  filter_upwards [hopen.mem_nhds ⟨x, ⟨hxs, hxe⟩, rfl⟩] with w hw
  obtain ⟨y, ⟨hys, hye⟩, rfl⟩ := hw
  simp only [Function.comp_apply, e.left_inv hye]
  exact heq hys

theorem surfaceSubharmonicOn_add_harmonic (hv : SurfaceSubharmonicOn v s)
    (hh : SurfaceHarmonicOn h s) : SurfaceSubharmonicOn (fun x ↦ v x + h x) s :=
  ⟨hv.continuousOn.add hh.continuousOn, fun e he ↦
    (hv.subMeanOn e he).add_meanEq (HarmonicOnNhd.meanEqOn (hh e he))⟩

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem surfaceSubharmonicOn_const (a : ℝ) : SurfaceSubharmonicOn (fun _ : X ↦ a) s :=
  ⟨continuousOn_const, fun _ _ ↦ SubMeanOn.const⟩

/-- Scaling a sub-mean-value function by a nonnegative constant. -/
theorem subMeanOn_const_mul {g : ℂ → ℝ} {t : Set ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hg : SubMeanOn g t) : SubMeanOn (fun z ↦ a * g z) t := by
  refine ⟨continuousOn_const.mul hg.continuousOn, fun c r hr hsub ↦ ?_⟩
  have h1 : Real.circleAverage (fun z ↦ a * g z) c r = a * Real.circleAverage g c r :=
    Real.circleAverage_fun_smul (a := a) (f := g)
  rw [h1]
  exact mul_le_mul_of_nonneg_left (hg.submean c r hr hsub) ha

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem surfaceSubharmonicOn_const_mul {a : ℝ} (ha : 0 ≤ a) (hv : SurfaceSubharmonicOn v s) :
    SurfaceSubharmonicOn (fun x ↦ a * v x) s :=
  ⟨continuousOn_const.mul hv.continuousOn, fun e he ↦ subMeanOn_const_mul ha (hv.subMeanOn e he)⟩

end Algebra

section LogNorm

variable {ψ : X → ℂ} {s : Set X}

/-- `log ‖ψ‖` is harmonic where the holomorphic function `ψ` does not vanish. -/
theorem surfaceHarmonicOn_log_norm (hψ : HolomorphicOn ψ s) (h0 : ∀ x ∈ s, ψ x ≠ 0) :
    SurfaceHarmonicOn (fun x ↦ Real.log ‖ψ x‖) s := by
  refine SurfaceHarmonicOn.of_chartwise fun x hx ↦
    ⟨chartAt ℂ x, chartAt_mem_riemannAtlas x, mem_chart_source ℂ x, ?_⟩
  have h1 : AnalyticAt ℂ (ψ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := hψ x hx
  have h2 : (ψ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
    simpa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using h0 x hx
  exact h1.harmonicAt_log_norm h2

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- A holomorphic function vanishing at `p` is `O(‖ζ - ζ p‖)` near `p`, for the chart `ζ`
at `p`. -/
theorem exists_norm_le_mul_chart {p : X} (hψ : HolomorphicOn ψ s) (hp : p ∈ s) (hψp : ψ p = 0) :
    ∃ C > 0, ∀ᶠ x in 𝓝 p, ‖ψ x‖ ≤ C * ‖chartAt ℂ p x - chartAt ℂ p p‖ := by
  set e := chartAt ℂ p
  have hpe : p ∈ e.source := mem_chart_source ℂ p
  have h1 : AnalyticAt ℂ (ψ ∘ e.symm) (e p) := hψ p hp
  have hO := h1.differentiableAt.isBigO_sub
  obtain ⟨C, hC, hCb⟩ := hO.exists_pos
  refine ⟨C, hC, ?_⟩
  have htend : Tendsto e (𝓝 p) (𝓝 (e p)) := e.continuousAt hpe
  filter_upwards [htend.eventually hCb.bound, e.open_source.mem_nhds hpe] with x hx hxe
  simpa [Function.comp_apply, e.left_inv hxe, e.left_inv hpe, hψp] using hx

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- The chart at `p` maps a punctured neighbourhood of `p` into a punctured neighbourhood
of `chartAt ℂ p p`. -/
theorem tendsto_chart_nhdsNE (p : X) :
    Tendsto (chartAt ℂ p) (𝓝[≠] p) (𝓝[≠] (chartAt ℂ p p)) := by
  set e := chartAt ℂ p
  have hpe : p ∈ e.source := mem_chart_source ℂ p
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((e.continuousAt hpe).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds hpe), self_mem_nhdsWithin]
    with x hxe hxp
  intro h
  exact hxp (e.injOn hxe hpe h)

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- `log ‖ζ - ζ p‖ → -∞` at `p`. -/
theorem tendsto_log_norm_chart (p : X) :
    Tendsto (fun x ↦ Real.log ‖chartAt ℂ p x - chartAt ℂ p p‖) (𝓝[≠] p) atBot := by
  have h1 : Tendsto (fun x ↦ ‖chartAt ℂ p x - chartAt ℂ p p‖) (𝓝[≠] p) (𝓝[>] 0) := by
    have h2 : Tendsto (fun z : ℂ ↦ ‖z - chartAt ℂ p p‖) (𝓝[≠] (chartAt ℂ p p)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun z : ℂ ↦ ‖z - chartAt ℂ p p‖) (𝓝 (chartAt ℂ p p)) (𝓝 0) := by
          have hc : Continuous fun z : ℂ ↦ ‖z - chartAt ℂ p p‖ := by fun_prop
          simpa using hc.tendsto (chartAt ℂ p p)
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    exact h2.comp (tendsto_chart_nhdsNE p)
  exact Real.tendsto_log_nhdsGT_zero.comp h1

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- **Isolated zeros.** A holomorphic function on a connected Riemann surface which does not
vanish identically has no zeros in a punctured neighbourhood of any point. -/
theorem eventually_ne_zero_of_holomorphicOn [ConnectedSpace X] (hψ : HolomorphicOn ψ univ)
    (hne : ∃ x, ψ x ≠ 0) (x₀ : X) : ∀ᶠ y in 𝓝[≠] x₀, ψ y ≠ 0 := by
  set e := chartAt ℂ x₀
  have hxe : x₀ ∈ e.source := mem_chart_source ℂ x₀
  have h1 : AnalyticAt ℂ (ψ ∘ e.symm) (e x₀) := hψ x₀ trivial
  rcases h1.eventually_eq_zero_or_eventually_ne_zero with h0 | hne'
  · exfalso
    have hev : ψ =ᶠ[𝓝 x₀] fun _ ↦ 0 := by
      filter_upwards [(e.continuousAt hxe).eventually h0, e.open_source.mem_nhds hxe] with y hy hye
      simpa [Function.comp_apply, e.left_inv hye] using hy
    have hzero : HolomorphicOn (fun _ : X ↦ (0 : ℂ)) univ := fun _ _ ↦ analyticAt_const
    have heq := HolomorphicOn.eqOn_of_eventuallyEq hψ hzero isOpen_univ isPreconnected_univ
      (mem_univ x₀) hev
    obtain ⟨x, hx⟩ := hne
    exact hx (heq (mem_univ x))
  · filter_upwards [(tendsto_chart_nhdsNE x₀).eventually hne',
      nhdsWithin_le_nhds (e.open_source.mem_nhds hxe)] with y hy hye
    change ψ (e.symm (e y)) ≠ 0 at hy
    rwa [e.left_inv hye] at hy

end LogNorm

section Poisson

variable {f : ℂ → ℝ} {c : ℂ} {R : ℝ}

/-- The Poisson extension is linear: scaling the boundary data scales the extension. -/
theorem poissonExtension_const_mul (hR : 0 < R) (hf : ContinuousOn f (sphere c R)) (a : ℝ) :
    EqOn (poissonExtension (fun z ↦ a * f z) c R) (fun z ↦ a * poissonExtension f c R z)
      (closedBall c R) := by
  have haf : ContinuousOn (fun z ↦ a * f z) (sphere c R) := continuousOn_const.mul hf
  have hcl : closure (ball c R) = closedBall c R := closure_ball c hR.ne'
  have h1 : MeanEqOn (poissonExtension (fun z ↦ a * f z) c R) (ball c R) :=
    HarmonicOnNhd.meanEqOn (poissonExtension_harmonicOnNhd hR haf)
  have h2 : MeanEqOn (fun z ↦ a * poissonExtension f c R z) (ball c R) :=
    HarmonicOnNhd.meanEqOn fun z hz ↦ (poissonExtension_harmonicOnNhd hR hf z hz).const_smul
      (c := a)
  have := MeanEqOn.eqOn_closure_of_frontier isOpen_ball isBounded_ball h1 h2
    (by rw [hcl]; exact poissonExtension_continuousOn hR haf)
    (by rw [hcl]; exact continuousOn_const.mul (poissonExtension_continuousOn hR hf))
    (by
      rw [frontier_ball c hR.ne']
      intro z hz
      show poissonExtension _ c R z = a * poissonExtension f c R z
      rw [poissonExtension_eqOn_sphere hR haf hz, poissonExtension_eqOn_sphere hR hf hz])
  rwa [hcl] at this

end Poisson

section Replace

variable {g : X → ℝ} {s : Set X} {e : OpenPartialHomeomorph X ℂ} {c : ℂ} {r : ℝ}

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
theorem replaceDisk_continuousOn_sphere (hd : IsReplaceDisk e c r s)
    (hg : SurfaceSubharmonicOn g s) : ContinuousOn (g ∘ e.symm) (sphere c r) := by
  refine (continuousOn_comp_chart_symm e hg.continuousOn).mono fun w hw ↦ ?_
  have hwb : w ∈ closedBall c r := sphere_subset_closedBall hw
  exact ⟨e.symm w, ⟨hd.preimage_subset ⟨w, hwb, rfl⟩, e.map_target (hd.closedBall_subset hwb)⟩,
    e.right_inv (hd.closedBall_subset hwb)⟩

omit [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X] in
/-- Harmonic replacement commutes with scaling. -/
theorem surfaceReplace_const_mul (hd : IsReplaceDisk e c r s) (hg : SurfaceSubharmonicOn g s)
    (a : ℝ) : surfaceReplace (fun x ↦ a * g x) e c r = fun x ↦ a * surfaceReplace g e c r x := by
  funext x
  have hgs := replaceDisk_continuousOn_sphere hd hg
  by_cases hx : x ∈ e.source ∧ e x ∈ closedBall c r
  · simp only [surfaceReplace, hx, and_self, ↓reduceDIte]
    exact poissonExtension_const_mul hd.r_pos hgs a hx.2
  · simp only [surfaceReplace, hx, ↓reduceDIte]

end Replace

/-- **Maximum principle on a punctured disk with a weighted logarithmic pole.** A sub-mean-value
function on a punctured disk bounded above near the centre by `C - a log ‖z - c‖`
is bounded by `a log (R / ‖z - c‖)` plus its maximum on the boundary circle. -/
theorem le_mul_log_add_of_subMeanOn {f : ℂ → ℝ} {c : ℂ} {R a : ℝ} (hR : 0 < R)
    (hf : SubMeanOn f (ball c R \ {c})) (hfc : ContinuousOn f (closedBall c R \ {c}))
    {C : ℝ} (hsing : ∀ᶠ z in 𝓝[≠] c, f z ≤ C - a * Real.log ‖z - c‖)
    {M : ℝ} (hM : ∀ z ∈ sphere c R, f z ≤ M) :
    ∀ z ∈ ball c R, z ≠ c → f z ≤ a * Real.log (R / ‖z - c‖) + M := by
  intro z₀ hz₀ hz₀c
  have hd₀ : 0 < ‖z₀ - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₀c)
  have hd₀R : ‖z₀ - c‖ < R := by rwa [mem_ball, dist_eq_norm] at hz₀
  obtain ⟨ρ, hρ, hρsing⟩ : ∃ ρ > 0, ∀ z, dist z c < ρ → z ≠ c → f z ≤ C - a * Real.log ‖z - c‖ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hsing)
  -- it suffices to prove the bound with an extra `δ log` for every `δ > 0`
  suffices key : ∀ δ > 0, f z₀ ≤ (a + δ) * Real.log (R / ‖z₀ - c‖) + M by
    have hlog : 0 ≤ Real.log (R / ‖z₀ - c‖) :=
      Real.log_nonneg ((one_le_div hd₀).mpr hd₀R.le)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set δ := ε / (Real.log (R / ‖z₀ - c‖) + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have h1 := key δ hδ
    have h2 : δ * Real.log (R / ‖z₀ - c‖) < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    nlinarith
  intro δ hδ
  -- the comparison function on an annulus `ε < ‖z - c‖ < R`
  set F : ℂ → ℝ := fun z ↦ f z - (a + δ) * (Real.log R - Real.log ‖z - c‖) with hF
  -- choose the inner radius so that `F ≤ M` on the inner circle
  obtain ⟨ε, hε0, hεz, hερ, hεM⟩ : ∃ ε, 0 < ε ∧ ε < ‖z₀ - c‖ ∧ ε < ρ ∧
      C - (a + δ) * Real.log R + δ * Real.log ε ≤ M := by
    have htend : Tendsto (fun ε : ℝ ↦ C - (a + δ) * Real.log R + δ * Real.log ε)
        (𝓝[>] 0) atBot := by
      have := (Real.tendsto_log_nhdsGT_zero).const_mul_atBot hδ
      exact tendsto_atBot_add_const_left _ _ this
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ‖z₀ - c‖ :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hd₀) fun ε hε ↦ hε.2
    have h2' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ρ :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hρ) fun ε hε ↦ hε.2
    have h3 := htend.eventually_le_atBot M
    exact (h1.and (h2.and (h2'.and h3))).exists
  set U : Set ℂ := {z | ε < ‖z - c‖ ∧ ‖z - c‖ < R} with hU
  have hnc : Continuous fun z : ℂ ↦ ‖z - c‖ := continuous_norm.comp (continuous_id.sub continuous_const)
  have hUo : IsOpen U := (isOpen_lt continuous_const hnc).inter (isOpen_lt hnc continuous_const)
  have hUb : Bornology.IsBounded U := isBounded_ball.subset fun z hz ↦ by
    rw [mem_ball, dist_eq_norm]; exact hz.2
  have hclU : closure U ⊆ {z | ε ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R} :=
    closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const hnc).inter (isClosed_le hnc continuous_const))
  have hclsub : {z : ℂ | ε ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R} ⊆ closedBall c R \ {c} := by
    intro z hz
    refine ⟨by rw [mem_closedBall, dist_eq_norm]; exact hz.2, fun hzc ↦ ?_⟩
    have hzz : z = c := hzc
    subst hzz
    simp only [mem_ofPred_eq, sub_self, norm_zero] at hz
    linarith [hz.1]
  -- `F` is a sub-mean-value function on `U`, continuous up to the boundary
  have hlogh : MeanEqOn (fun z ↦ (a + δ) * (Real.log ‖z - c‖ - Real.log R)) U := by
    have hh : InnerProductSpace.HarmonicOnNhd
        (fun z ↦ (a + δ) * (Real.log ‖z - c‖ - Real.log R)) U := by
      intro z hz
      have hzc : z ∈ ({c}ᶜ : Set ℂ) := fun h ↦ by
        have hzz : z = c := h
        subst hzz
        simp only [hU, mem_ofPred_eq, sub_self, norm_zero] at hz
        linarith [hz.1]
      have h1 := (harmonicOnNhd_log_norm_sub c z hzc).sub
        (InnerProductSpace.harmonicAt_const (Real.log R))
      have h2 := h1.const_smul (c := a + δ)
      convert h2 using 1
    exact HarmonicOnNhd.meanEqOn hh
  have hFsub : SubMeanOn F U := by
    have h1 : SubMeanOn f U := hf.mono fun z hz ↦ ⟨by
      rw [mem_ball, dist_eq_norm]; exact hz.2, fun hzc ↦ by
        have hzz : z = c := hzc
        subst hzz
        simp only [hU, mem_ofPred_eq, sub_self, norm_zero] at hz
        linarith [hz.1]⟩
    have := h1.add_meanEq hlogh
    convert this using 1
    ext z
    simp only [hF, Pi.add_apply]
    ring
  have hFc : ContinuousOn F (closure U) := by
    refine (hfc.mono (hclU.trans hclsub)).sub (ContinuousOn.mul continuousOn_const ?_)
    refine continuousOn_const.sub (ContinuousOn.log (by fun_prop) fun z hz ↦ ?_)
    have := (hclU.trans hclsub) hz
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr this.2)
  have hbd : ∀ z ∈ frontier U, F z ≤ M := by
    intro z hz
    have hzcl := hclU hz.1
    have hznot : z ∉ U := by
      have := hz.2
      rwa [hUo.interior_eq] at this
    by_cases hzR : ‖z - c‖ = R
    · have hzs : z ∈ sphere c R := by rw [mem_sphere, dist_eq_norm]; exact hzR
      simp only [hF, hzR, sub_self, mul_zero, sub_zero]
      exact hM z hzs
    · have hzε : ‖z - c‖ = ε := by
        by_contra hne
        exact hznot ⟨lt_of_le_of_ne hzcl.1 (Ne.symm hne), lt_of_le_of_ne hzcl.2 hzR⟩
      have hzc : z ≠ c := fun h ↦ by rw [h, sub_self, norm_zero] at hzε; linarith
      have hzρ : dist z c < ρ := by rw [dist_eq_norm, hzε]; exact hερ
      have := hρsing z hzρ hzc
      simp only [hF, hzε]
      rw [hzε] at this
      nlinarith
  have hz₀U : z₀ ∈ U := ⟨hεz, hd₀R⟩
  have := hFsub.le_of_frontier_le hUo hUb hFc hbd z₀ (subset_closure hz₀U)
  simp only [hF] at this
  rw [Real.log_div hR.ne' hd₀.ne']
  nlinarith

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
