import Submission.P2M.Context_6a5e0f8fa44b450a9b60befec34dede5
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_curve_germs_locally_same_branch
import Submission.Theorems.Thm_Geometry_Equichordal_openPartialHomeomorph_map_filter_injective
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
                                                                                    
                                                                                   
                                                                  

open Geometry.Equichordal Topology Filter Set

private theorem map_in_charts {X Y E : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    (f : X → Y) (e : OpenPartialHomeomorph ℂ X) (c : OpenPartialHomeomorph Y E)
    (z : ℂ) (hz : z ∈ e.source) :
    Filter.map ((c : Y → E) ∘ f ∘ (e : ℂ → X)) (𝓝 z) =
      Filter.map c (Filter.map f (𝓝 (e z))) := by
  rw [← Filter.map_map, ← Filter.map_map, e.map_nhds_eq hz]

theorem _root_.P2M_Sol_2bff7b8d29a14563bd66c692aaee9123.solution {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : X → Y) (hf : Continuous f)
    (s : X → OpenPartialHomeomorph ℂ X) (hs : ∀ x, x ∈ (s x).target)
    (c : Y → OpenPartialHomeomorph Y E) (hc : ∀ y, y ∈ (c y).source)
    (han : ∀ x, AnalyticAt ℂ
      ((c (f x) : Y → E) ∘ f ∘ (s x : ℂ → X)) ((s x).symm x))
    (hnon : ∀ x, ¬ ∀ᶠ z in 𝓝 ((s x).symm x),
      c (f x) (f (s x z)) = c (f x) (f x)) :
    ∀ a b, pointedImageGerm f a = pointedImageGerm f b →
      ∃ U V : Set X, IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ b ∈ V ∧
        ∀ x ∈ U, ∀ y ∈ V, f x = f y →
          pointedImageGerm f x = pointedImageGerm f y := by
  intro a b hab
  have hbase : f a = f b := congrArg Prod.fst hab
  have hgerm : Filter.map f (𝓝 a) = Filter.map f (𝓝 b) := congrArg Prod.snd hab
  let e := s a
  let d := s b
  let t := c (f a)
  let F : ℂ → E := (t : Y → E) ∘ f ∘ (e : ℂ → X)
  let G : ℂ → E := (t : Y → E) ∘ f ∘ (d : ℂ → X)
  have he : a ∈ e.target := hs a
  have hd : b ∈ d.target := hs b
  have hF : AnalyticAt ℂ F (e.symm a) := han a
  have hG : AnalyticAt ℂ G (d.symm b) := by
    simpa only [G, t, d, hbase] using han b
  have hFn : ¬ ∀ᶠ z in 𝓝 (e.symm a), F z = F (e.symm a) := by
    simpa only [F, Function.comp_apply, e.right_inv he] using hnon a
  have hGn : ¬ ∀ᶠ z in 𝓝 (d.symm b), G z = G (d.symm b) := by
    simpa only [G, Function.comp_apply, d.right_inv hd, t, d, hbase] using hnon b
  have hFG : F (e.symm a) = G (d.symm b) := by
    simp only [F, G, Function.comp_apply, e.right_inv he, d.right_inv hd, hbase]
  have hFGmap : Filter.map F (𝓝 (e.symm a)) = Filter.map G (𝓝 (d.symm b)) := by
    rw [map_in_charts f e t _ (e.map_target he), map_in_charts f d t _ (d.map_target hd),
      e.right_inv he, d.right_inv hd, hgerm]
  obtain ⟨U, V, hU, haU, hV, hbV, hUV⟩ :=
    holomorphic_curve_germs_locally_same_branch F G _ _ hF hG hFn hGn hFG hFGmap
  refine ⟨(e '' (e.source ∩ U)) ∩ f ⁻¹' t.source,
    (d '' (d.source ∩ V)) ∩ f ⁻¹' t.source,
    (e.isOpen_image_source_inter hU).inter (t.open_source.preimage hf),
    ⟨⟨e.symm a, ⟨e.map_target he, haU⟩, e.right_inv he⟩, hc (f a)⟩,
    (d.isOpen_image_source_inter hV).inter (t.open_source.preimage hf),
    ⟨⟨d.symm b, ⟨d.map_target hd, hbV⟩, d.right_inv hd⟩, by
      change f b ∈ t.source
      rw [← hbase]
      exact hc (f a)⟩, ?_⟩
  rintro x ⟨⟨u, hu, rfl⟩, hx⟩ y ⟨⟨v, hv, rfl⟩, hy⟩ hxy
  apply Prod.ext
  · exact hxy
  · have hmap := hUV u hu.2 v hv.2 (congrArg t hxy)
    rw [map_in_charts f e t u hu.1, map_in_charts f d t v hv.1] at hmap
    exact (openPartialHomeomorph_map_filter_injective t _ _
      (hf.continuousAt (t.open_source.mem_nhds hx))
      (hf.continuousAt (t.open_source.mem_nhds hy))).mp hmap

