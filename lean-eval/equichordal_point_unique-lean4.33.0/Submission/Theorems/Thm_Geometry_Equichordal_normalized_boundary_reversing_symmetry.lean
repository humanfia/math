import Submission.P2M.Sol_70d581455f254832bbc9529a9f043280
import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig
import Submission.Definitions.Def_Geometry_Equichordal_VerticalReflection

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.normalized_boundary_reversing_symmetry (cfg : GeneralizedConfig)
    (T : frontier cfg.K ≃ₜ frontier cfg.K)
    (hT : ∀ q : frontier cfg.K, (T q).1 = tdynFormula cfg.b q.1) :
    ∀ (q : frontier cfg.K) (hq : reflectVertical q.1 ∈ frontier cfg.K),
      (T ⟨reflectVertical q.1, hq⟩).1 = reflectVertical (T.symm q).1 := by
  first
    | (revert cfg T hT; exact @_root_.P2M_Sol_70d581455f254832bbc9529a9f043280.solution)
    | (revert cfg T hT; exact no_implicit_lambda% _root_.P2M_Sol_70d581455f254832bbc9529a9f043280.solution)
    | (revert cfg T hT; exact _root_.P2M_Sol_70d581455f254832bbc9529a9f043280.solution)
    | (apply _root_.P2M_Sol_70d581455f254832bbc9529a9f043280.solution <;> assumption)
    | exact _root_.P2M_Sol_70d581455f254832bbc9529a9f043280.solution
    | (intros; apply _root_.P2M_Sol_70d581455f254832bbc9529a9f043280.solution <;> assumption)
