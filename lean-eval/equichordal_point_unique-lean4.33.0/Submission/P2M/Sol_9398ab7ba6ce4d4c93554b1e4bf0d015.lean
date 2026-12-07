import Submission.P2M.Context_8c43f8b2b8e14c449f66020d4ce5b2ff
import Submission.Theorems.Thm_Geometry_Equichordal_continuous_map_precompact_connected_filter_limit
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_proper_product_precompact_iff
import Mathlib.Analysis.Normed.Group.Bounded
                                                                                         
                                                                                            
                                            

open Geometry.Equichordal Filter Topology Set

theorem _root_.P2M_Sol_9398ab7ba6ce4d4c93554b1e4bf0d015.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {ι X : Type*} [Finite ι] [TopologicalSpace X] [T3Space X]
    (P : X → (ι → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P) (l : Filter X) [l.NeBot]
    (hconnected : ∀ U ∈ l, ∃ V ∈ l, V ⊆ U ∧ IsPreconnected V)
    (v : ι → ℂ)
    (hfiber : IsDiscrete {x | ∀ i, T.parameter (P x i) = v i})
    (hlimit : ∀ i, Tendsto (fun x => T.parameter (P x i)) l (𝓝 (v i))) :
    ∃! x : X, (∀ i, T.parameter (P x i) = v i) ∧ l ≤ 𝓝 x := by
  let q : X → (ι → ℂ) := fun x i => T.parameter (P x i)
  have hq : Continuous q := continuous_pi fun i =>
    T.parameter_continuous.comp ((continuous_apply i).comp hP.continuous)
  have hbounded : {x | ∀ i, ‖q x i‖ < ‖v i‖ + 1} ∈ l := by
    apply Filter.eventually_all.mpr
    intro i
    exact (hlimit i).norm.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨A, hAl, hAb, hAc⟩ := hconnected _ hbounded
  have hK : IsCompact (closure A) :=
    (rawBoundaryTrajectory_proper_product_precompact_iff cfg D T P hP A hAc).mpr
      (fun i => (isBounded_iff_forall_norm_le).mpr ⟨‖v i‖ + 1, by
        rintro z ⟨x, hx, rfl⟩
        exact (hAb hx i).le⟩)
  have hKl : closure A ∈ l := mem_of_superset hAl subset_closure
  have hf : IsDiscrete (q ⁻¹' {v}) := by
    convert hfiber using 1
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, funext_iff, q]
  obtain ⟨x, ⟨hx, hxl⟩, huniq⟩ := continuous_map_precompact_connected_filter_limit
    q hq l hconnected (closure A) hK hKl v hf (tendsto_pi_nhds.mpr hlimit)
  refine ⟨x, ⟨fun i => congrFun hx i, hxl⟩, ?_⟩
  intro y hy
  exact huniq y ⟨funext hy.1, hy.2⟩

