import Submission.P2M.Sol_c47351784195422daab1a2cc458ab150
import Submission.Definitions.Def_Geometry_Equichordal_BoundaryAnchoredHistories

open Geometry.Equichordal LeanEval.Geometry.Equichordal Metric Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_open_precompact_history_append (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    Continuous (boundaryHistoryAnchor D) ∧
    ∃ h : ∀ z, CartesianProjectiveRelation (cfg.b : ℂ)
        (boundaryHistoryAnchor D z) (boundaryHistoryAnchor D (boundaryHistoryScale D z)),
      (∀ n, IsOpenEmbedding (anchoredHistoryAppend (boundaryHistoryScale D) h n)) ∧
      (∀ n, IsCompact (closure (range (anchoredHistoryAppend (boundaryHistoryScale D) h n)))) := by
  first
    | (revert cfg D; exact @_root_.P2M_Sol_c47351784195422daab1a2cc458ab150.solution)
    | (revert cfg D; exact no_implicit_lambda% _root_.P2M_Sol_c47351784195422daab1a2cc458ab150.solution)
    | (revert cfg D; exact _root_.P2M_Sol_c47351784195422daab1a2cc458ab150.solution)
    | (apply _root_.P2M_Sol_c47351784195422daab1a2cc458ab150.solution <;> assumption)
    | exact _root_.P2M_Sol_c47351784195422daab1a2cc458ab150.solution
    | (intros; apply _root_.P2M_Sol_c47351784195422daab1a2cc458ab150.solution <;> assumption)
