import Submission.P2M.Context_8487bffb292447feae25594329bd5e61
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Submission.Theorems.Thm_Geometry_Equichordal_primitive_image_germ_biholomorphic_unique
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
                                                                  
                                                                                  
                                                        

open Geometry.Equichordal
open Topology Filter Set

theorem _root_.P2M_Sol_62375710c3d64d3e84c8841708ea5153.solution {I M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (U : I → Set ℂ) (f : I → ℂ → M)
    (hU : ∀ i, IsOpen (U i)) (hf : ∀ i, ContinuousOn (f i) (U i))
    (c : M → OpenPartialHomeomorph M E) (hc : ∀ y, y ∈ (c y).source)
    (han : ∀ i z, z ∈ U i → AnalyticAt ℂ ((c (f i z)) ∘ f i) z)
    (hinj : ∀ i, InjOn (f i) (U i)) :
    ∀ (p q : Σ i, U i), (imageGermSetoid U f).r p q →
      ∃ e : OpenPartialHomeomorph ℂ ℂ,
        p.2.1 ∈ e.source ∧ e p.2.1 = q.2.1 ∧
        AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
        ∃ hs : e.source ⊆ U p.1, ∃ ht : e.target ⊆ U q.1,
          ∀ z (hz : z ∈ e.source),
            (imageGermSetoid U f).r
              ⟨p.1, ⟨z, hs hz⟩⟩ ⟨q.1, ⟨e z, ht (e.map_source hz)⟩⟩ := by
  intro p q hpq
  have hval : f p.1 p.2.1 = f q.1 q.2.1 := congrArg Prod.fst hpq
  have hmap : Filter.map (f p.1) (𝓝 p.2.1) = Filter.map (f q.1) (𝓝 q.2.1) :=
    congrArg Prod.snd hpq
  let C := c (f p.1 p.2.1)
  let V : I → Set ℂ := fun i => U i ∩ f i ⁻¹' C.source
  have hpV : V p.1 ∈ 𝓝 p.2.1 := inter_mem ((hU _).mem_nhds p.2.2)
    (((hf _).continuousAt ((hU _).mem_nhds p.2.2))
      (C.open_source.mem_nhds (hc _)))
  have hqV : V q.1 ∈ 𝓝 q.2.1 := inter_mem ((hU _).mem_nhds q.2.2)
    (((hf _).continuousAt ((hU _).mem_nhds q.2.2))
      (C.open_source.mem_nhds (by rw [← hval]; exact hc _)))
  have hcinj : ∀ i, InjOn (C ∘ f i) (V i) := by
    intro i z hz w hw hzw
    exact hinj i hz.1 hw.1 (C.injOn hz.2 hw.2 hzw)
  have hqanalytic : AnalyticAt ℂ (C ∘ f q.1) q.2.1 := by
    simpa only [C, hval] using han q.1 q.2.1 q.2.2
  obtain ⟨e, hep, hs, heq, ht, hea, heia, heval, _⟩ :=
    primitive_image_germ_biholomorphic_unique (C ∘ f p.1) (C ∘ f q.1)
      p.2.1 q.2.1 (han _ _ p.2.2) hqanalytic
      (V p.1) (V q.1) hpV hqV (hcinj _) (hcinj _)
      (congrArg C hval) (by rw [← Filter.map_map, ← Filter.map_map, hmap])
  have hvalues : ∀ z ∈ e.source, f q.1 (e z) = f p.1 z := by
    intro z hz
    exact C.injOn (ht (e.map_source hz)).2 (hs hz).2 (heval z hz)
  refine ⟨e, hep, heq, hea, heia, fun z hz => (hs hz).1,
    fun z hz => (ht hz).1, ?_⟩
  intro z hz
  change pointedImageGerm (f p.1) z = pointedImageGerm (f q.1) (e z)
  apply Prod.ext (hvalues z hz).symm
  change Filter.map (f p.1) (𝓝 z) = Filter.map (f q.1) (𝓝 (e z))
  have hnear : f p.1 =ᶠ[𝓝 z] (f q.1 ∘ e) := by
    filter_upwards [e.open_source.mem_nhds hz] with t ht
    exact (hvalues t ht).symm
  rw [Filter.map_congr hnear, ← Filter.map_map, e.map_nhds_eq hz]

