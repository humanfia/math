import Submission.P2M.Context_e7b2bd0bfc044c469c124fcd29ed4f60
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_proper_product_connected_filter_limit
import Mathlib.Topology.Order.IntermediateValue
                                                                                                    
                                               

open Geometry.Equichordal Filter Topology Set

theorem _root_.P2M_Sol_5f907e992d434bd383f4053876e24892.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {ι X : Type*} [Finite ι] [TopologicalSpace X] [T3Space X]
    (P : X → (ι → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P) (F : ℝ → X)
    (hF : ∀ᶠ t in atTop, ContinuousAt F t) (v : ι → ℂ)
    (hfiber : IsDiscrete {x | ∀ i, T.parameter (P x i) = v i})
    (hlimit : ∀ i, Tendsto (fun t => T.parameter (P (F t) i)) atTop (𝓝 (v i))) :
    ∃! x : X, (∀ i, T.parameter (P x i) = v i) ∧ Tendsto F atTop (𝓝 x) := by
  have hconnected : ∀ U ∈ Filter.map F atTop,
      ∃ V ∈ Filter.map F atTop, V ⊆ U ∧ IsPreconnected V := by
    intro U hU
    obtain ⟨a, -, ha⟩ := (atTop_basis (α := ℝ)).mem_iff.mp
      (inter_mem hU hF)
    refine ⟨F '' Ici a, image_mem_map (Ici_mem_atTop a), ?_,
      isPreconnected_Ici.image F ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (ha ht).1
    · intro t ht
      exact (ha ht).2.continuousWithinAt
  exact rawBoundaryTrajectory_proper_product_connected_filter_limit cfg D T P hP
    (Filter.map F atTop) hconnected v hfiber (fun i => by
      simpa only [Tendsto, Filter.map_map, Function.comp_def] using hlimit i)

