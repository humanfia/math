import Submission.P2M.Sol_040aef34a8364bcda2d538072a2493f5
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryFanData

open LeanEval.Geometry.Equichordal Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_exists (cfg : GeneralizedConfig) (R : ℝ) (hR : 0 < R) :
    ∃ D : BoundaryFanData cfg, D.r < R := by
  first
    | (revert cfg R hR; exact @_root_.P2M_Sol_040aef34a8364bcda2d538072a2493f5.solution)
    | (revert cfg R hR; exact no_implicit_lambda% _root_.P2M_Sol_040aef34a8364bcda2d538072a2493f5.solution)
    | (revert cfg R hR; exact _root_.P2M_Sol_040aef34a8364bcda2d538072a2493f5.solution)
    | (apply _root_.P2M_Sol_040aef34a8364bcda2d538072a2493f5.solution <;> assumption)
    | exact _root_.P2M_Sol_040aef34a8364bcda2d538072a2493f5.solution
    | (intros; apply _root_.P2M_Sol_040aef34a8364bcda2d538072a2493f5.solution <;> assumption)
