import Submission.P2M.Context_04a03e90fd864a8ebf6e79870857019f
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_curve_germs_eq_or_isolated
import Submission.Theorems.Thm_Geometry_Equichordal_openPartialHomeomorph_map_filter_injective
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Topology.Maps.Proper.Basic
                                                                               
                                                                                   
                                                                  
                                         

open Geometry.Equichordal Topology Filter Set

theorem _root_.P2M_Sol_222519efae674e9d88d3ec9cabaa8135.solution {X Y E : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : X → Y) (hproper : IsProperMap f)
    (s : X → OpenPartialHomeomorph ℂ X) (hs : ∀ x, x ∈ (s x).target)
    (c : Y → OpenPartialHomeomorph Y E) (hc : ∀ y, y ∈ (c y).source)
    (han : ∀ x, AnalyticAt ℂ ((c (f x)) ∘ f ∘ s x) ((s x).symm x))
    (hnon : ∀ x, ¬ ∀ᶠ z in 𝓝 ((s x).symm x),
      c (f x) (f (s x z)) = c (f x) (f x))
    (g : ℂ → Y) (a : ℂ) (hg : ContinuousAt g a)
    (hga : AnalyticAt ℂ ((c (g a)) ∘ g) a)
    (hgn : ¬ ∀ᶠ z in 𝓝 a, c (g a) (g z) = c (g a) (g a))
    (hmeet : ∃ᶠ z in 𝓝[≠] a, g z ∈ range f) :
    ∃ x : X, pointedImageGerm g a = pointedImageGerm f x := by
  classical
  have hf := hproper.continuous
  obtain ⟨_, x₀, _⟩ := hmeet.exists
  let l := 𝓝[≠] a ⊓ 𝓟 {z | g z ∈ range f}
  have : l.NeBot := frequently_iff_neBot.mp hmeet
  let u : ℂ → X := fun z => if hz : g z ∈ range f then hz.choose else x₀
  have hu : ∀ᶠ z in l, f (u z) = g z := by
    have hm : ∀ᶠ z in l, g z ∈ range f :=
      (Filter.eventually_principal.mpr (fun z hz => hz)).filter_mono inf_le_right
    filter_upwards [hm] with z hz
    simpa only [u, dif_pos hz] using hz.choose_spec
  have hl : l ≤ 𝓝 a := inf_le_left.trans nhdsWithin_le_nhds
  have hu' : f ∘ u =ᶠ[l] g := hu
  have hlim : Tendsto (f ∘ u) l (𝓝 (g a)) := (hg.mono_left hl).congr' hu'.symm
  have hmap : MapClusterPt (g a) (Filter.map u l) f := by
    rw [← mapClusterPt_comp]
    exact hlim.mapClusterPt
  obtain ⟨x, hbase, hx⟩ := hproper.clusterPt_of_mapClusterPt hmap
  have hux : MapClusterPt x l u := hx
  let e := s x
  let t := c (f x)
  let F : ℂ → E := t ∘ f ∘ e
  let G : ℂ → E := t ∘ g
  have he : x ∈ e.target := hs x
  have hF : AnalyticAt ℂ F (e.symm x) := han x
  have hG : AnalyticAt ℂ G a := by simpa only [G, t, hbase] using hga
  have hFn : ¬ ∀ᶠ z in 𝓝 (e.symm x), F z = F (e.symm x) := by
    simpa only [F, Function.comp_apply, e.right_inv he] using hnon x
  have hGn : ¬ ∀ᶠ z in 𝓝 a, G z = G a := by
    simpa only [G, Function.comp_apply, t, hbase] using hgn
  have hFG : F (e.symm x) = G a := by
    simp only [F, G, Function.comp_apply, e.right_inv he, hbase]
  rcases holomorphic_curve_germs_eq_or_isolated
    F G (e.symm x) a hF hG hFn hGn hFG with
    hsame | ⟨U, V, hU, hxU, hV, haV, hiso⟩
  · refine ⟨x, Prod.ext hbase.symm ?_⟩
    have hmF : Filter.map F (𝓝 (e.symm x)) =
        Filter.map t (Filter.map f (𝓝 x)) := by
      rw [← Filter.map_map, ← Filter.map_map,
        e.map_nhds_eq (e.map_target he), e.right_inv he]
    have hmG : Filter.map G (𝓝 a) = Filter.map t (Filter.map g (𝓝 a)) :=
      Filter.map_map.symm
    rw [hmF, hmG] at hsame
    exact (openPartialHomeomorph_map_filter_injective t _ _
      (hg (t.open_source.mem_nhds (by simpa only [t, hbase] using hc (g a))))
      (hf.continuousAt (t.open_source.mem_nhds (hc (f x))))).mp hsame.symm
  · have hN : e '' (e.source ∩ U) ∈ 𝓝 x := by
      rw [← e.right_inv he]
      exact e.image_mem_nhds (e.map_target he)
        (inter_mem (e.open_source.mem_nhds (e.map_target he)) (hU.mem_nhds hxU))
    have hnear : ∃ᶠ z in l, u z ∈ e '' (e.source ∩ U) := hux.frequently hN
    have hVevent : ∀ᶠ z in l, z ∈ V := Filter.Eventually.filter_mono hl (hV.mem_nhds haV)
    have hne : ∀ᶠ z in l, z ≠ a :=
      (show ∀ᶠ z in 𝓝[≠] a, z ≠ a from self_mem_nhdsWithin).filter_mono inf_le_left
    obtain ⟨z, ⟨v, hv, hvu⟩, hzV, hzNe, hzEq⟩ :=
      (hnear.and_eventually (hVevent.and (hne.and hu))).exists
    have hFGvz : F v = G z := by
      change t (f (e v)) = t (g z)
      rw [hvu, hzEq]
    exact (hzNe ((hiso v hv.2 z hzV).mp hFGvz).2).elim

