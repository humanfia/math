import Submission.P2M.Sol_1e8a3904f469434bbf2cb9c31726639e
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

open Geometry.Equichordal Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.imageGermSetoid_isClosed_in_charts {I M E : Type*} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : I → Set ℂ) (f : I → ℂ → M)
    (hU : ∀ i, IsOpen (U i)) (hf : ∀ i, ContinuousOn (f i) (U i))
    (c : M → OpenPartialHomeomorph M E) (hc : ∀ y, y ∈ (c y).source)
    (han : ∀ i z, z ∈ U i → AnalyticAt ℂ ((c (f i z)) ∘ f i) z)
    (hinj : ∀ i, InjOn (f i) (U i)) :
    IsClosed {p : (Σ i, U i) × (Σ i, U i) | (imageGermSetoid U f).r p.1 p.2} := by
  first
    | (revert I M E U f hU hf c hc han hinj; exact @_root_.P2M_Sol_1e8a3904f469434bbf2cb9c31726639e.solution)
    | (revert I M E U f hU hf c hc han hinj; exact no_implicit_lambda% _root_.P2M_Sol_1e8a3904f469434bbf2cb9c31726639e.solution)
    | (revert I M E U f hU hf c hc han hinj; exact _root_.P2M_Sol_1e8a3904f469434bbf2cb9c31726639e.solution)
    | (apply _root_.P2M_Sol_1e8a3904f469434bbf2cb9c31726639e.solution <;> assumption)
    | exact _root_.P2M_Sol_1e8a3904f469434bbf2cb9c31726639e.solution
    | (intros; apply _root_.P2M_Sol_1e8a3904f469434bbf2cb9c31726639e.solution <;> assumption)
