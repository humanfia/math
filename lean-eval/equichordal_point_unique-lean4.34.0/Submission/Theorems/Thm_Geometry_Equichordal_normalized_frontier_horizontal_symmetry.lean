import Submission.P2M.Sol_03795bf16fd0417495877a957f6d4754
import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryGerms

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.normalized_frontier_horizontal_symmetry (cfg : GeneralizedConfig) :
    reflectHorizontal '' frontier cfg.K = frontier cfg.K := by
  first
    | (revert cfg; exact @_root_.P2M_Sol_03795bf16fd0417495877a957f6d4754.solution)
    | (revert cfg; exact no_implicit_lambda% _root_.P2M_Sol_03795bf16fd0417495877a957f6d4754.solution)
    | (revert cfg; exact _root_.P2M_Sol_03795bf16fd0417495877a957f6d4754.solution)
    | (apply _root_.P2M_Sol_03795bf16fd0417495877a957f6d4754.solution <;> assumption)
    | exact _root_.P2M_Sol_03795bf16fd0417495877a957f6d4754.solution
    | (intros; apply _root_.P2M_Sol_03795bf16fd0417495877a957f6d4754.solution <;> assumption)
