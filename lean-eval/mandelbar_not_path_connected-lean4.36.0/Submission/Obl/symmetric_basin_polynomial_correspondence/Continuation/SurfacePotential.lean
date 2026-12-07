import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.Rado.Surface.Perron

/-!
# Potential theory tools on Riemann surfaces

Maximum principle for subharmonic functions on relatively compact open subsets of a connected
Riemann surface, with boundary conditions in `limsup` form.
-/

open Set Filter Topology Rado

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [IsManifold (modelWithCornersSelf ℂ ℂ) 1 X]

/-- Local strong maximum principle: a subharmonic function with a local maximum at a point of
its (open) domain is constant near that point. -/
theorem surfaceSubharmonicOn_eventually_eq_of_isLocalMax {w : X → ℝ} {U : Set X}
    (hU : IsOpen U) (hw : SurfaceSubharmonicOn w U) {x : X} (hx : x ∈ U)
    (hmax : IsLocalMax w x) : ∀ᶠ y in 𝓝 x, w y = w x := by
  set e := chartAt ℂ x with he
  have he_mem : e ∈ riemannAtlas X := chartAt_mem_riemannAtlas x
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  have hsub : SubMeanOn (w ∘ e.symm) (chartImage e U) := hw.subMeanOn e he_mem
  have hopen : IsOpen (chartImage e U) := isOpen_chartImage e hU
  have hmem : e x ∈ chartImage e U := mem_chartImage_of_mem hx hxe
  -- the local maximum read in the chart
  have hmax' : ∀ᶠ z in 𝓝 (e x), (w ∘ e.symm) z ≤ (w ∘ e.symm) (e x) := by
    have htend : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have := e.continuousAt_symm (e.map_source hxe)
      rwa [ContinuousAt, e.left_inv hxe] at this
    filter_upwards [htend.eventually hmax] with z hz
    simpa [Function.comp_apply, e.left_inv hxe] using hz
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hmax'.and (hopen.mem_nhds hmem))
  have hballU : Metric.ball (e x) ρ ⊆ chartImage e U := fun z hz ↦ (hball z hz).2
  have hconst : EqOn (w ∘ e.symm) (fun _ ↦ (w ∘ e.symm) (e x)) (Metric.ball (e x) ρ) :=
    (hsub.mono hballU).eqOn_const_of_isMaxOn Metric.isOpen_ball
      (convex_ball _ _).isPreconnected (Metric.mem_ball_self hρ) fun z hz ↦ (hball z hz).1
  have htend' : Tendsto e (𝓝 x) (𝓝 (e x)) := e.continuousAt hxe
  filter_upwards [htend'.eventually (Metric.ball_mem_nhds _ hρ), e.open_source.mem_nhds hxe]
    with y hy hye
  have := hconst hy
  simpa [Function.comp_apply, e.left_inv hye, e.left_inv hxe] using this

variable [ConnectedSpace X]

/-- **Maximum principle.** A subharmonic function on a relatively compact open set `U ≠ X` of a
connected Riemann surface whose upper limits at the frontier are `≤ 0` is `≤ 0` on `U`. -/
theorem surfaceSubharmonicOn_le_zero_of_limsup {U : Set X} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hUne : U ≠ univ) {w : X → ℝ}
    (hw : SurfaceSubharmonicOn w U)
    (hbd : ∀ q ∈ frontier U, ∀ ε > 0, ∀ᶠ x in 𝓝[U] q, w x ≤ ε) :
    ∀ x ∈ U, w x ≤ 0 := by
  have : LocallyConnectedSpace X := Rado.locallyConnectedSpace
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀U, hx₀⟩ := hcon
  set m := w x₀
  set F : Set X := {x | x ∈ U ∧ m / 2 ≤ w x} with hFdef
  -- `F` avoids a neighbourhood of the frontier, hence is compact
  have hFclosed : IsClosed F := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    have hyU' : y ∈ closure U := closure_mono (fun z (hz : z ∈ F) ↦ hz.1) hy
    by_cases hyU : y ∈ U
    · refine ⟨hyU, ?_⟩
      have hcont : ContinuousAt w y := hw.continuousOn.continuousAt (hU.mem_nhds hyU)
      have hne : (𝓝[F] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
      exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall (s := F) fun z hz ↦ hz.2)
    · exfalso
      have hyfr : y ∈ frontier U := ⟨hyU', by rwa [hU.interior_eq]⟩
      have hm4 : (0 : ℝ) < m / 4 := by positivity
      have hev := hbd y hyfr (m / 4) hm4
      have hne : (𝓝[F] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy
      have hFU : 𝓝[F] y ≤ 𝓝[U] y := nhdsWithin_mono _ fun z hz ↦ hz.1
      have h1 : ∀ᶠ x in 𝓝[F] y, w x ≤ m / 4 := hFU hev
      have h2 : ∀ᶠ x in 𝓝[F] y, m / 2 ≤ w x :=
        eventually_nhdsWithin_of_forall (s := F) fun z hz ↦ hz.2
      obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
      linarith
  have hFc : IsCompact F := hUc.of_isClosed_subset hFclosed fun z hz ↦ subset_closure hz.1
  have hFne : F.Nonempty := ⟨x₀, hx₀U, by linarith⟩
  have hwF : ContinuousOn w F := hw.continuousOn.mono fun z hz ↦ hz.1
  obtain ⟨xs, hxsF, hxsmax⟩ := hFc.exists_isMaxOn hFne hwF
  have hxsU : xs ∈ U := hxsF.1
  have hmaxU : ∀ y ∈ U, w y ≤ w xs := by
    intro y hy
    by_cases hyF : m / 2 ≤ w y
    · exact hxsmax ⟨hy, hyF⟩
    · push Not at hyF
      have : m ≤ w xs := hxsmax ⟨hx₀U, by linarith⟩
      linarith
  -- the set where the maximum is attained is clopen in `U`
  set M := w xs
  set C := connectedComponentIn U xs
  have hCo : IsOpen C := hU.connectedComponentIn
  have hxsC : xs ∈ C := mem_connectedComponentIn hxsU
  have hCU : C ⊆ U := connectedComponentIn_subset _ _
  have hEq : ∀ y ∈ C, w y = M := by
    set E : Set X := {y | y ∈ U ∧ w y = M} with hEdef
    have hEo : IsOpen E := by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨hyU, hyM⟩
      have hloc : IsLocalMax w y := by
        filter_upwards [hU.mem_nhds hyU] with z hz
        rw [hyM]; exact hmaxU z hz
      filter_upwards [surfaceSubharmonicOn_eventually_eq_of_isLocalMax hU hw hyU hloc, hU.mem_nhds hyU] with z hz hzU
      exact ⟨hzU, hz.trans hyM⟩
    have hCE : C ⊆ E := by
      have hpre : IsPreconnected C := isPreconnected_connectedComponentIn
      refine hpre.subset_of_closure_inter_subset hEo ⟨xs, hxsC, hxsU, rfl⟩ ?_
      rintro y ⟨hycl, hyC⟩
      refine ⟨hCU hyC, ?_⟩
      have hcont : ContinuousAt w y := hw.continuousOn.continuousAt (hU.mem_nhds (hCU hyC))
      have hne : (𝓝[E] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hycl
      exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall (s := E) fun z hz ↦ hz.2.symm))
    exact fun y hy ↦ (hCE hy).2
  -- the component has a frontier point, which lies on the frontier of `U`
  have hCne : C ≠ univ := fun h ↦ hUne (eq_univ_of_univ_subset (h ▸ hCU))
  have hfrC : (frontier C).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hclo : IsClopen C := ⟨by
      rw [← closure_subset_iff_isClosed]
      intro y hy
      by_contra hyC
      have : y ∈ frontier C := ⟨hy, by rwa [hCo.interior_eq]⟩
      rw [hemp] at this
      exact this, hCo⟩
    exact hCne (hclo.eq_univ ⟨xs, hxsC⟩)
  obtain ⟨q, hqcl, hqint⟩ := hfrC
  rw [hCo.interior_eq] at hqint
  have hqU : q ∉ U := by
    intro hqU
    have hqC' : q ∈ connectedComponentIn U q := mem_connectedComponentIn hqU
    obtain ⟨z, hzC', hzC⟩ := mem_closure_iff.mp hqcl _ hU.connectedComponentIn hqC'
    have : connectedComponentIn U q = C :=
      (connectedComponentIn_eq hzC').trans (connectedComponentIn_eq hzC).symm
    exact hqint (this ▸ hqC')
  have hqfr : q ∈ frontier U :=
    ⟨closure_mono hCU hqcl, by rwa [hU.interior_eq]⟩
  have hm4 : (0 : ℝ) < m / 4 := by positivity
  have hev := hbd q hqfr (m / 4) hm4
  have hneC : (𝓝[C] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hqcl
  have h1 : ∀ᶠ x in 𝓝[C] q, w x ≤ m / 4 := nhdsWithin_mono _ hCU hev
  have h2 : ∀ᶠ x in 𝓝[C] q, w x = M := eventually_nhdsWithin_of_forall hEq
  obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
  have : m ≤ M := hxsmax ⟨hx₀U, by linarith⟩
  linarith

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
