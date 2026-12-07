import Submission.P2M.Context_09164c27b5bf480a901b72338168cc78
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.ContinuousOn
                                                                  
                                  
                                    

open Geometry.Equichordal
open Topology TopologicalSpace Filter Set

theorem _root_.P2M_Sol_cf64e33d831b427fb8fe3318ce1659f2.solution {I H E : Type*} [TopologicalSpace H] [TopologicalSpace E]
    (U : I → Set H) (f : I → H → E)
    (hU : ∀ i, IsOpen (U i)) (hf : ∀ i, ContinuousOn (f i) (U i))
    (hchart : ∀ i, IsOpenEmbedding (imageGermChart U f i)) :
    Continuous (imageGermProjection U f) ∧
      Set.range (imageGermProjection U f) = ⋃ i, f i '' U i ∧
      ∀ i (z : U i),
        pointedImageGerm (imageGermProjection U f) (imageGermChart U f i z) =
          pointedImageGerm (f i) z.1 := by
  have hcont : Continuous (fun p : Σ i, U i => f p.1 p.2.1) :=
    continuous_sigma (fun i => continuousOn_iff_continuous_domRestrict.mp (hf i))
  refine ⟨hcont.quotient_lift _, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      induction y using Quotient.inductionOn with
      | h p => exact mem_iUnion.mpr ⟨p.1, ⟨p.2.1, p.2.2, rfl⟩⟩
    · intro hx
      obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.mp hx
      exact ⟨imageGermChart U f i ⟨z, hz⟩, hzx⟩
  · intro i z
    apply Prod.ext
    · rfl
    · change Filter.map (imageGermProjection U f) (𝓝 (imageGermChart U f i z)) =
      Filter.map (f i) (𝓝 z.1)
      rw [← (hchart i).map_nhds_eq z, Filter.map_map]
      change Filter.map (f i ∘ (Subtype.val : U i → H)) (𝓝 z) = _
      rw [← Filter.map_map, (hU i).isOpenEmbedding_subtypeVal.map_nhds_eq z]

