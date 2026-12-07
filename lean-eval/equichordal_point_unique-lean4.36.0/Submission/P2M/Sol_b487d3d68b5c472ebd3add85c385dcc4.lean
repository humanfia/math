import Submission.P2M.Context_721efde7a205482dbf5e5227e132ccb5
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Bases
                                           
                                                
                                                      
                                             
                             

open Set Filter Topology IsManifold
open scoped Manifold ContDiff

private lemma constant_germ_chart_neighborhood {M : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (f : M → ℂ) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, (∀ᶠ z in 𝓝 y, f z = f y) → ∀ z ∈ U, f z = f y := by
  let e := chartAt ℂ x
  let F : ℂ → ℂ := f ∘ e.symm
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have hF : AnalyticOnNhd ℂ F e.target := by
    intro z hz
    exact ((hf _).comp z (contMDiffAt_symm_of_mem_maximalAtlas
      (chart_mem_maximalAtlas x) hz)).contDiffAt.analyticAt
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  let U := e.source ∩ e ⁻¹' Metric.ball (e x) ε
  have hU : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  refine ⟨U, hU, ⟨hx, Set.mem_preimage.mpr (Metric.mem_ball_self hε)⟩, ?_⟩
  intro y hy hyf z hz
  have hymap : Filter.map e.symm (𝓝 (e y)) = 𝓝 y := by
    rw [e.symm.map_nhds_eq (e.map_source hy.1), e.left_inv hy.1]
  have hconst : ∀ᶠ w in 𝓝 (e y), F w = f y := by
    rw [← hymap] at hyf
    exact hyf
  have heq := (hF.mono hεsub).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (convex_ball (e x) ε).isPreconnected hy.2 hconst
  simpa only [F, Function.comp_apply, e.left_inv hz.1] using heq hz.2

theorem _root_.P2M_Sol_b487d3d68b5c472ebd3add85c385dcc4.solution {M : Type*}
    [TopologicalSpace M] [SecondCountableTopology M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (f : M → ℂ) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) :
    let C : Set M := {x | ∀ᶠ y in 𝓝 x, f y = f x}
    IsClopen C ∧ (f '' C).Countable ∧
      (∀ K : Set M, IsCompact K → (f '' (K ∩ C)).Finite) ∧
      range f \ interior (range f) ⊆ f '' C := by
  classical
  dsimp only
  let C : Set M := {x | ∀ᶠ y in 𝓝 x, f y = f x}
  have hCopen : IsOpen C := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨U, hU, hxU, heq⟩ := constant_germ_chart_neighborhood f hf x
    apply mem_of_superset (hU.mem_nhds hxU)
    intro y hy
    exact eventually_of_mem (hU.mem_nhds hy) fun z hz => (heq x hxU hx z hz).trans
      (heq x hxU hx y hy).symm
  have hCclosed : IsClosed C := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨U, hU, hxU, heq⟩ := constant_germ_chart_neighborhood f hf x
    apply mem_of_superset (hU.mem_nhds hxU)
    intro y hy hyC
    apply hx
    exact eventually_of_mem (hU.mem_nhds hxU) fun z hz => (heq y hy hyC z hz).trans
      (heq y hy hyC x hxU).symm
  have hlocal : IsLocallyConstant (fun x : C => f x.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    exact continuous_subtype_val.continuousAt.tendsto.eventually x.property
  have hcount : (f '' C).Countable := by
    obtain ⟨A, hA, hdense⟩ := TopologicalSpace.exists_countable_dense C
    apply (hA.image (fun x : C => f x.val)).mono
    rintro v ⟨x, hx, rfl⟩
    obtain ⟨y, heq, hy⟩ := hdense.inter_open_nonempty _
      (hlocal.isOpen_fiber (f x)) ⟨⟨x, hx⟩, rfl⟩
    exact ⟨y, hy, heq⟩
  refine ⟨⟨hCclosed, hCopen⟩, hcount, ?_, ?_⟩
  · intro K hK
    let S := K ∩ C
    have hS : IsCompact S := hK.inter_right hCclosed
    let : CompactSpace S := isCompact_iff_compactSpace.mp hS
    have hl : IsLocallyConstant (fun x : S => f x.val) := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro x
      exact continuous_subtype_val.continuousAt.tendsto.eventually x.property.2
    have heq : range (fun x : S => f x.val) = f '' (K ∩ C) := by
      ext z
      exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩,
        fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩⟩
    rw [← heq]
    exact hl.range_finite
  · rintro v ⟨⟨x, rfl⟩, hx⟩
    refine ⟨x, ?_, rfl⟩
    let e := chartAt ℂ x
    let F : ℂ → ℂ := f ∘ e.symm
    have hxe : x ∈ e.source := mem_chart_source ℂ x
    have he : e.symm (e x) = x := e.left_inv hxe
    have hF : AnalyticAt ℂ F (e x) :=
      ((hf x).comp_of_eq (contMDiffAt_symm_of_mem_maximalAtlas
        (chart_mem_maximalAtlas x) (e.map_source hxe)) he).contDiffAt.analyticAt
    have hmap : Filter.map F (𝓝 (e x)) = Filter.map f (𝓝 x) := by
      change Filter.map (f ∘ e.symm) _ = _
      rw [← Filter.map_map, e.symm.map_nhds_eq (e.map_source hxe), he]
    obtain hconst | hopen := hF.eventually_constant_or_nhds_le_map_nhds
    · have hc : ∀ᶠ y in Filter.map F (𝓝 (e x)), y = f x := by
        apply Filter.eventually_map.mpr
        simpa only [F, Function.comp_apply, he] using hconst
      rw [hmap] at hc
      exact hc
    · have hrange : range f ∈ 𝓝 (f x) := by
        have hle : 𝓝 (f x) ≤ Filter.map f (𝓝 x) := by
          simpa only [F, Function.comp_apply, he, hmap] using hopen
        exact hle (Filter.mem_map.mpr (by simp))
      exact False.elim (hx (mem_interior_iff_mem_nhds.mpr hrange))

