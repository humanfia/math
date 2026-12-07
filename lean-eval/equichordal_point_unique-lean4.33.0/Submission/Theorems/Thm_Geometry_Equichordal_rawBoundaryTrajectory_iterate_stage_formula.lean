import Submission.P2M.Sol_7bc0bc096e1146d3a2e6fdf04253fd2e
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Logic.Function.Iterate

open Geometry.Equichordal Metric Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_iterate_stage_formula (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    let j := fun z : ball (0 : ℂ) D.r =>
      (⟦⟨0, anchoredHistoryZero (boundaryHistoryAnchor D) z⟩⟧ :
        DirectLimit (BoundaryAnchoredHistory D) T.transition)
    IsOpenEmbedding j ∧
      (∀ z, T.shift (j z) = j (boundaryHistoryScale D z)) ∧
      (∀ n k (x : BoundaryAnchoredHistory D n),
        T.shift^[n + k] ⟦⟨n, x⟩⟧ =
          j ((boundaryHistoryScale D)^[k] (anchoredHistoryParameter x))) ∧
      ∀ k (z : ball (0 : ℂ) D.r),
        ((boundaryHistoryScale D)^[k] z).val = (D.B.μ : ℂ)^k * z.val := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_7bc0bc096e1146d3a2e6fdf04253fd2e.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_7bc0bc096e1146d3a2e6fdf04253fd2e.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_7bc0bc096e1146d3a2e6fdf04253fd2e.solution)
    | (apply _root_.P2M_Sol_7bc0bc096e1146d3a2e6fdf04253fd2e.solution <;> assumption)
    | exact _root_.P2M_Sol_7bc0bc096e1146d3a2e6fdf04253fd2e.solution
    | (intros; apply _root_.P2M_Sol_7bc0bc096e1146d3a2e6fdf04253fd2e.solution <;> assumption)
