import Submission.P2M.Sol_4731ddb46ca846b4b8830a1ce7b535a0
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.endpointFlip_axis_formulas (x b : ℝ) :
    ‖axisPoint x - axisPoint b‖ = |x - b| ∧
    (x < b → endpointFlip (axisPoint b) (axisPoint x) = axisPoint (x + 1)) ∧
    (b < x → endpointFlip (axisPoint b) (axisPoint x) = axisPoint (x - 1)) := by
  first
    | (revert x b; exact @_root_.P2M_Sol_4731ddb46ca846b4b8830a1ce7b535a0.solution)
    | (revert x b; exact no_implicit_lambda% _root_.P2M_Sol_4731ddb46ca846b4b8830a1ce7b535a0.solution)
    | (revert x b; exact _root_.P2M_Sol_4731ddb46ca846b4b8830a1ce7b535a0.solution)
    | (apply _root_.P2M_Sol_4731ddb46ca846b4b8830a1ce7b535a0.solution <;> assumption)
    | exact _root_.P2M_Sol_4731ddb46ca846b4b8830a1ce7b535a0.solution
    | (intros; apply _root_.P2M_Sol_4731ddb46ca846b4b8830a1ce7b535a0.solution <;> assumption)
