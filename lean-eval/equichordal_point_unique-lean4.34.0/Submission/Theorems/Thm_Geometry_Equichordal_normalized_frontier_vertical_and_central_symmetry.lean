import Submission.P2M.Sol_c95f041545d94017a7a8d56cd591b8ca
import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig
import Submission.Definitions.Def_Geometry_Equichordal_VerticalReflection

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.normalized_frontier_vertical_and_central_symmetry (cfg : GeneralizedConfig) :
    reflectVertical '' frontier cfg.K = frontier cfg.K ∧
      (fun q : Plane => -q) '' frontier cfg.K = frontier cfg.K := by
  first
    | (revert cfg; exact @_root_.P2M_Sol_c95f041545d94017a7a8d56cd591b8ca.solution)
    | (revert cfg; exact no_implicit_lambda% _root_.P2M_Sol_c95f041545d94017a7a8d56cd591b8ca.solution)
    | (revert cfg; exact _root_.P2M_Sol_c95f041545d94017a7a8d56cd591b8ca.solution)
    | (apply _root_.P2M_Sol_c95f041545d94017a7a8d56cd591b8ca.solution <;> assumption)
    | exact _root_.P2M_Sol_c95f041545d94017a7a8d56cd591b8ca.solution
    | (intros; apply _root_.P2M_Sol_c95f041545d94017a7a8d56cd591b8ca.solution <;> assumption)
