import Submission.P2M.Context_af58385afc984af1a041ec7de8e5e04f
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_curve_germ_limit
import Submission.Theorems.Thm_Geometry_Equichordal_openPartialHomeomorph_map_filter_injective
import Mathlib.Topology.ClusterPt
                                                                     
                                                                                   
                                 

open Geometry.Equichordal Topology Filter Set

private theorem map_germ_in_charts {X Y E : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    (f : X → Y) (e : OpenPartialHomeomorph ℂ X) (c : OpenPartialHomeomorph Y E)
    (x : X) (hx : x ∈ e.target) :
    Filter.map ((c : Y → E) ∘ f ∘ (e : ℂ → X)) (𝓝 (e.symm x)) =
      Filter.map c (Filter.map f (𝓝 x)) := by
  rw [← Filter.map_map, ← Filter.map_map, e.map_nhds_eq (e.map_target hx), e.right_inv hx]

theorem _root_.P2M_Sol_7ee05deffbed46faac8d6f755701b852.solution {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : X → Y) (hf : Continuous f)
    (s : X → OpenPartialHomeomorph ℂ X) (hs : ∀ x, x ∈ (s x).target)
    (c : Y → OpenPartialHomeomorph Y E) (hc : ∀ y, y ∈ (c y).source)
    (han : ∀ x, AnalyticAt ℂ
      ((c (f x) : Y → E) ∘ f ∘ (s x : ℂ → X)) ((s x).symm x))
    (hnon : ∀ x, ¬ ∀ᶠ z in 𝓝 ((s x).symm x),
      c (f x) (f (s x z)) = c (f x) (f x)) :
    IsClosed {p : X × X | f p.1 = f p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map f (𝓝 p.2)} := by
  apply isClosed_iff_forall_filter.mpr
  intro p l hl hrel hp
  letI : l.NeBot := hl
  have hrel' : ∀ᶠ q in l, f q.1 = f q.2 ∧
      Filter.map f (𝓝 q.1) = Filter.map f (𝓝 q.2) := Filter.le_principal_iff.mp hrel
  have hx : Tendsto Prod.fst l (𝓝 p.1) := continuous_fst.continuousAt.tendsto.mono_left hp
  have hy : Tendsto Prod.snd l (𝓝 p.2) := continuous_snd.continuousAt.tendsto.mono_left hp
  have hbase : f p.1 = f p.2 :=
    tendsto_nhds_unique_of_eventuallyEq (hf.continuousAt.tendsto.comp hx)
      (hf.continuousAt.tendsto.comp hy) (hrel'.mono fun q hq => hq.1)
  let e := s p.1
  let d := s p.2
  let t := c (f p.1)
  let F : ℂ → E := (t : Y → E) ∘ f ∘ (e : ℂ → X)
  let G : ℂ → E := (t : Y → E) ∘ f ∘ (d : ℂ → X)
  have he : p.1 ∈ e.target := hs p.1
  have hd : p.2 ∈ d.target := hs p.2
  have hF : AnalyticAt ℂ F (e.symm p.1) := han p.1
  have hG : AnalyticAt ℂ G (d.symm p.2) := by
    simpa only [G, t, d, hbase] using han p.2
  have hFn : ¬ ∀ᶠ z in 𝓝 (e.symm p.1), F z = F (e.symm p.1) := by
    simpa only [F, Function.comp_apply, e.right_inv he] using hnon p.1
  have hGn : ¬ ∀ᶠ z in 𝓝 (d.symm p.2), G z = G (d.symm p.2) := by
    simpa only [G, Function.comp_apply, d.right_inv hd, t, d, hbase] using hnon p.2
  have hu : Tendsto (fun q : X × X => e.symm q.1) l (𝓝 (e.symm p.1)) :=
    (e.symm.continuousAt he).tendsto.comp hx
  have hv : Tendsto (fun q : X × X => d.symm q.2) l (𝓝 (d.symm p.2)) :=
    (d.symm.continuousAt hd).tendsto.comp hy
  have hpairs : ∀ᶠ q in l, F (e.symm q.1) = G (d.symm q.2) ∧
      Filter.map F (𝓝 (e.symm q.1)) = Filter.map G (𝓝 (d.symm q.2)) := by
    filter_upwards [hrel', hx (e.open_target.mem_nhds he), hy (d.open_target.mem_nhds hd)]
      with q hq hqe hqd
    constructor
    · dsimp only [F, G, Function.comp_apply]
      rw [e.right_inv hqe, d.right_inv hqd, hq.1]
    · rw [show Filter.map F (𝓝 (e.symm q.1)) =
          Filter.map t (Filter.map f (𝓝 q.1)) from map_germ_in_charts f e t q.1 hqe,
        show Filter.map G (𝓝 (d.symm q.2)) =
          Filter.map t (Filter.map f (𝓝 q.2)) from map_germ_in_charts f d t q.2 hqd, hq.2]
  have hlimit := (holomorphic_curve_germ_limit F G (e.symm p.1) (d.symm p.2)
    hF hG hFn hGn l _ _ hu hv hpairs).2
  rw [show Filter.map F (𝓝 (e.symm p.1)) =
        Filter.map t (Filter.map f (𝓝 p.1)) from map_germ_in_charts f e t p.1 he,
      show Filter.map G (𝓝 (d.symm p.2)) =
        Filter.map t (Filter.map f (𝓝 p.2)) from map_germ_in_charts f d t p.2 hd] at hlimit
  refine ⟨hbase, (openPartialHomeomorph_map_filter_injective t _ _ ?_ ?_).mp hlimit⟩
  · exact hf.continuousAt (t.open_source.mem_nhds (hc (f p.1)))
  · have hyt : f p.2 ∈ t.source := hbase ▸ hc (f p.1)
    exact hf.continuousAt (t.open_source.mem_nhds hyt)

