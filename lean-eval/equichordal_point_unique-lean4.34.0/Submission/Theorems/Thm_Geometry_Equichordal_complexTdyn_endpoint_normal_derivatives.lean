import Submission.P2M.Sol_3dc9005d5d844061987c057bb77edb8f
import Submission.Definitions.Def_Geometry_Equichordal_ComplexAxialDynamics
import Submission.Definitions.Def_Geometry_Equichordal_AxisEndpoints

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexTdyn_endpoint_normal_derivatives (cfg : GeneralizedConfig) (E : AxisEndpointData cfg) :
    fderiv ℂ (complexTdyn cfg.b) (complexifyPoint E.left) (0, 1) =
      (0, (E.leftNormalMultiplier : ℂ)) ∧
    fderiv ℂ (complexTdynInv cfg.b) (complexifyPoint E.right) (0, 1) =
      (0, (E.leftNormalMultiplier : ℂ)) := by
  first
    | (revert cfg E; exact @_root_.P2M_Sol_3dc9005d5d844061987c057bb77edb8f.solution)
    | (revert cfg E; exact no_implicit_lambda% _root_.P2M_Sol_3dc9005d5d844061987c057bb77edb8f.solution)
    | (revert cfg E; exact _root_.P2M_Sol_3dc9005d5d844061987c057bb77edb8f.solution)
    | (apply _root_.P2M_Sol_3dc9005d5d844061987c057bb77edb8f.solution <;> assumption)
    | exact _root_.P2M_Sol_3dc9005d5d844061987c057bb77edb8f.solution
    | (intros; apply _root_.P2M_Sol_3dc9005d5d844061987c057bb77edb8f.solution <;> assumption)
