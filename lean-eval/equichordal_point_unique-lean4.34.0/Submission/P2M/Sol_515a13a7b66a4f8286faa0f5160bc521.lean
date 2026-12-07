import Submission.P2M.Context_018c310be3af4e28a5b547ba5009be2f
import Submission.Theorems.Thm_Geometry_Equichordal_proper_map_connected_filter_limit
import Submission.Theorems.Thm_Geometry_Equichordal_complex_curve_punctured_neighborhoods
                                                                          
                                                                              

open Geometry.Equichordal Filter Topology Set

theorem _root_.P2M_Sol_515a13a7b66a4f8286faa0f5160bc521.solution {M X Y : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace X] [T3Space X] [TopologicalSpace Y]
    (p : X → Y) (hp : IsProperMap p) (y : Y)
    (hfinite : (p ⁻¹' {y}).Finite)
    (F : M → X) (a : M)
    (hF : ∀ᶠ z in 𝓝[≠] a, ContinuousAt F z)
    (hbase : Tendsto (p ∘ F) (𝓝[≠] a) (𝓝 y)) :
    ∃! x, p x = y ∧ Tendsto F (𝓝[≠] a) (𝓝 x) := by
  obtain ⟨hne, hbasis⟩ := complex_curve_punctured_neighborhoods a
  letI := hne
  let l := map F (𝓝[≠] a)
  have hconnected : ∀ U ∈ l, ∃ V ∈ l, V ⊆ U ∧ IsPreconnected V := by
    intro U hU
    have hU' : F ⁻¹' U ∈ 𝓝[≠] a := hU
    obtain ⟨V, hV, hVsub, hVcon⟩ := hbasis _ (inter_mem hU' hF)
    refine ⟨F '' V, image_mem_map hV, ?_, ?_⟩
    · rintro x ⟨z, hz, rfl⟩
      exact (hVsub hz).1
    · exact hVcon.isPreconnected.image F
        (fun z hz => ((hVsub hz).2).continuousWithinAt)
  have hpbase : Tendsto p l (𝓝 y) := by
    simpa only [l, Tendsto, map_map] using hbase
  obtain ⟨x, hpx, hx⟩ := proper_map_connected_filter_limit p hp y hfinite l hconnected hpbase
  refine ⟨x, ⟨hpx, hx⟩, ?_⟩
  intro z hz
  exact tendsto_nhds_unique hz.2 hx

