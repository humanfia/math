import Submission.P2M.Sol_080d0ed67d6d4ac280e967e901ebed80
import Submission.Definitions.Def_Geometry_Equichordal_AxisEndpoints

open LeanEval.Geometry.Equichordal Geometry.Equichordal Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.normalized_axis_center_eq_zero (cfg : GeneralizedConfig) (E : AxisEndpointData cfg) :
    E.center = 0 := by
  first
    | (revert cfg E; exact @_root_.P2M_Sol_080d0ed67d6d4ac280e967e901ebed80.solution)
    | (revert cfg E; exact no_implicit_lambda% _root_.P2M_Sol_080d0ed67d6d4ac280e967e901ebed80.solution)
    | (revert cfg E; exact _root_.P2M_Sol_080d0ed67d6d4ac280e967e901ebed80.solution)
    | (apply _root_.P2M_Sol_080d0ed67d6d4ac280e967e901ebed80.solution <;> assumption)
    | exact _root_.P2M_Sol_080d0ed67d6d4ac280e967e901ebed80.solution
    | (intros; apply _root_.P2M_Sol_080d0ed67d6d4ac280e967e901ebed80.solution <;> assumption)
