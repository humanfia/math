import Submission.P2M.Sol_4bfa3f45318448e0acdfd06883cf5479
import Submission.Definitions.Def_Geometry_Equichordal_AxisEndpoints
import Submission.Definitions.Def_Geometry_Equichordal_VerticalReflection

open LeanEval.Geometry.Equichordal Geometry.Equichordal Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.normalized_frontier_reflected_pair (cfg : GeneralizedConfig) (E : AxisEndpointData cfg)
    (hcenter : E.center ≠ 0) :
    ∃ p q : frontier cfg.K,
      0 < p.1 1 ∧ 0 < q.1 1 ∧ p.1 = reflectVertical q.1 := by
  first
    | (revert cfg E hcenter; exact @_root_.P2M_Sol_4bfa3f45318448e0acdfd06883cf5479.solution)
    | (revert cfg E hcenter; exact no_implicit_lambda% _root_.P2M_Sol_4bfa3f45318448e0acdfd06883cf5479.solution)
    | (revert cfg E hcenter; exact _root_.P2M_Sol_4bfa3f45318448e0acdfd06883cf5479.solution)
    | (apply _root_.P2M_Sol_4bfa3f45318448e0acdfd06883cf5479.solution <;> assumption)
    | exact _root_.P2M_Sol_4bfa3f45318448e0acdfd06883cf5479.solution
    | (intros; apply _root_.P2M_Sol_4bfa3f45318448e0acdfd06883cf5479.solution <;> assumption)
