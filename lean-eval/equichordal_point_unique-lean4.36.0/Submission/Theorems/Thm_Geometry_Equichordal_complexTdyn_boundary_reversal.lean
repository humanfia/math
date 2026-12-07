import Submission.P2M.Sol_9f7b017644e9496db7d69dc2b974002f
import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig
import Submission.Definitions.Def_Geometry_Equichordal_ComplexAxialDynamics
import Submission.Definitions.Def_Geometry_Equichordal_VerticalReflection

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexTdyn_boundary_reversal (cfg : GeneralizedConfig)
    (T : frontier cfg.K ≃ₜ frontier cfg.K)
    (hT : ∀ q : frontier cfg.K, (T q).1 = tdynFormula cfg.b q.1)
    (q : frontier cfg.K) :
    complexTdyn cfg.b (complexifyPoint (reflectVertical q.1)) =
      complexifyPoint (reflectVertical (T.symm q).1) := by
  first
    | (revert cfg T hT q; exact @_root_.P2M_Sol_9f7b017644e9496db7d69dc2b974002f.solution)
    | (revert cfg T hT q; exact no_implicit_lambda% _root_.P2M_Sol_9f7b017644e9496db7d69dc2b974002f.solution)
    | (revert cfg T hT q; exact _root_.P2M_Sol_9f7b017644e9496db7d69dc2b974002f.solution)
    | (apply _root_.P2M_Sol_9f7b017644e9496db7d69dc2b974002f.solution <;> assumption)
    | exact _root_.P2M_Sol_9f7b017644e9496db7d69dc2b974002f.solution
    | (intros; apply _root_.P2M_Sol_9f7b017644e9496db7d69dc2b974002f.solution <;> assumption)
