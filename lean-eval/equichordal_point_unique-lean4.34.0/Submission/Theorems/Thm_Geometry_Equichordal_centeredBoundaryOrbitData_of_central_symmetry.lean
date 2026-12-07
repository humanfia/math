import Submission.P2M.Sol_c6ae6af88f614f94b7561011685e1465
import Submission.Definitions.Def_Geometry_Equichordal_CenteredBoundaryOrbits
import Submission.Definitions.Def_Geometry_Equichordal_AxisEndpoints

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.centeredBoundaryOrbitData_of_central_symmetry (cfg : GeneralizedConfig) (E : AxisEndpointData cfg)
    (hcenter : E.center = 0)
    (hneg : MapsTo (fun p : Plane ↦ -p) (frontier cfg.K) (frontier cfg.K)) :
    Nonempty (CenteredBoundaryOrbitData cfg) := by
  first
    | (revert cfg E hcenter hneg; exact @_root_.P2M_Sol_c6ae6af88f614f94b7561011685e1465.solution)
    | (revert cfg E hcenter hneg; exact no_implicit_lambda% _root_.P2M_Sol_c6ae6af88f614f94b7561011685e1465.solution)
    | (revert cfg E hcenter hneg; exact _root_.P2M_Sol_c6ae6af88f614f94b7561011685e1465.solution)
    | (apply _root_.P2M_Sol_c6ae6af88f614f94b7561011685e1465.solution <;> assumption)
    | exact _root_.P2M_Sol_c6ae6af88f614f94b7561011685e1465.solution
    | (intros; apply _root_.P2M_Sol_c6ae6af88f614f94b7561011685e1465.solution <;> assumption)
