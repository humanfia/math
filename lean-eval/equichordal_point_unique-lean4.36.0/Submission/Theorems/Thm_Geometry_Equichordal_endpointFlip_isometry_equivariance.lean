import Submission.P2M.Sol_49921d3b388a4031b9c18f365e56d7e1
import Submission.Definitions.Def_Geometry_Equichordal_EndpointFlip

open LeanEval.Geometry.Equichordal Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.endpointFlip_isometry_equivariance (e : Plane →ₗᵢ[ℝ] Plane) (O X : Plane) :
    (e X ∈ flipDomain (e O) ↔ X ∈ flipDomain O) ∧
      endpointFlip (e O) (e X) = e (endpointFlip O X) := by
  first
    | (revert e O X; exact @_root_.P2M_Sol_49921d3b388a4031b9c18f365e56d7e1.solution)
    | (revert e O X; exact no_implicit_lambda% _root_.P2M_Sol_49921d3b388a4031b9c18f365e56d7e1.solution)
    | (revert e O X; exact _root_.P2M_Sol_49921d3b388a4031b9c18f365e56d7e1.solution)
    | (apply _root_.P2M_Sol_49921d3b388a4031b9c18f365e56d7e1.solution <;> assumption)
    | exact _root_.P2M_Sol_49921d3b388a4031b9c18f365e56d7e1.solution
    | (intros; apply _root_.P2M_Sol_49921d3b388a4031b9c18f365e56d7e1.solution <;> assumption)
