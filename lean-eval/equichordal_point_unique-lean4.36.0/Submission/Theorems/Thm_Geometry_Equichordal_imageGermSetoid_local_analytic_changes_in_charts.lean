import Submission.P2M.Sol_62375710c3d64d3e84c8841708ea5153
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

open Geometry.Equichordal Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.imageGermSetoid_local_analytic_changes_in_charts {I M E : Type*} [TopologicalSpace M]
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
  first
    | (revert I M E U f hU hf c hc han hinj; exact @_root_.P2M_Sol_62375710c3d64d3e84c8841708ea5153.solution)
    | (revert I M E U f hU hf c hc han hinj; exact no_implicit_lambda% _root_.P2M_Sol_62375710c3d64d3e84c8841708ea5153.solution)
    | (revert I M E U f hU hf c hc han hinj; exact _root_.P2M_Sol_62375710c3d64d3e84c8841708ea5153.solution)
    | (apply _root_.P2M_Sol_62375710c3d64d3e84c8841708ea5153.solution <;> assumption)
    | exact _root_.P2M_Sol_62375710c3d64d3e84c8841708ea5153.solution
    | (intros; apply _root_.P2M_Sol_62375710c3d64d3e84c8841708ea5153.solution <;> assumption)
