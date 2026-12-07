import Submission.P2M.Context_25b4f7aff48c4606bd5b177ed18c16ef
import Submission.Definitions.Def_Geometry_Equichordal_EndpointFlip
                                                        

open LeanEval.Geometry.Equichordal Geometry.Equichordal

theorem _root_.P2M_Sol_49921d3b388a4031b9c18f365e56d7e1.solution (e : Plane →ₗᵢ[ℝ] Plane) (O X : Plane) :
    (e X ∈ flipDomain (e O) ↔ X ∈ flipDomain O) ∧
      endpointFlip (e O) (e X) = e (endpointFlip O X) := by
  have hnorm : ‖e X - e O‖ = ‖X - O‖ := by
    rw [← map_sub, e.norm_map]
  constructor
  · simp only [flipDomain, Set.mem_ofPred_eq, hnorm]
  · simp only [endpointFlip, hnorm, map_sub, map_smul]


