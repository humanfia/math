import Submission.P2M.Sol_14526c923cab43eebf8b051e5a9503cd
import Submission.Definitions.Def_Geometry_Equichordal_AxisEndpoints

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.axisEndpointData_exists (cfg : GeneralizedConfig) :
    Nonempty (AxisEndpointData cfg) := by
  first
    | (revert cfg; exact @_root_.P2M_Sol_14526c923cab43eebf8b051e5a9503cd.solution)
    | (revert cfg; exact no_implicit_lambda% _root_.P2M_Sol_14526c923cab43eebf8b051e5a9503cd.solution)
    | (revert cfg; exact _root_.P2M_Sol_14526c923cab43eebf8b051e5a9503cd.solution)
    | (apply _root_.P2M_Sol_14526c923cab43eebf8b051e5a9503cd.solution <;> assumption)
    | exact _root_.P2M_Sol_14526c923cab43eebf8b051e5a9503cd.solution
    | (intros; apply _root_.P2M_Sol_14526c923cab43eebf8b051e5a9503cd.solution <;> assumption)
