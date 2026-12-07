import Submission.P2M.Sol_0ba2ba9d964a4f30a93216ff5abd574e
import Submission.Definitions.Def_Geometry_Equichordal_EndpointPlaques

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.endpointStrongPlaques_exists (cfg : GeneralizedConfig) (E : AxisEndpointData cfg) :
    Nonempty (EndpointStrongPlaques cfg E) := by
  first
    | (revert cfg E; exact @_root_.P2M_Sol_0ba2ba9d964a4f30a93216ff5abd574e.solution)
    | (revert cfg E; exact no_implicit_lambda% _root_.P2M_Sol_0ba2ba9d964a4f30a93216ff5abd574e.solution)
    | (revert cfg E; exact _root_.P2M_Sol_0ba2ba9d964a4f30a93216ff5abd574e.solution)
    | (apply _root_.P2M_Sol_0ba2ba9d964a4f30a93216ff5abd574e.solution <;> assumption)
    | exact _root_.P2M_Sol_0ba2ba9d964a4f30a93216ff5abd574e.solution
    | (intros; apply _root_.P2M_Sol_0ba2ba9d964a4f30a93216ff5abd574e.solution <;> assumption)
