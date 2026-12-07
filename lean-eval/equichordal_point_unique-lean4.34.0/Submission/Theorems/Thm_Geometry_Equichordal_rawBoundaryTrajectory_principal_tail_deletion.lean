import Submission.P2M.Sol_38d5c8ad2f9e448ebe737f2f847be364
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories

open Geometry.Equichordal Set Metric Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_principal_tail_deletion (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) (n k : ℕ)
    (H : BoundaryAnchoredHistory D (n + k)) (z : ball (0 : ℂ) D.r)
    (hp : anchoredHistoryParameter H = (boundaryHistoryScale D)^[k] z)
    (ht : ∀ i : Fin (k + 1), anchoredHistoryPhase H ⟨n + i.val, by omega⟩ =
      boundaryHistoryAnchor D ((boundaryHistoryScale D)^[i.val] z)) :
    ∃ G : BoundaryAnchoredHistory D n,
      anchoredHistoryParameter G = z ∧
      (∀ i : Fin (n + 1), anchoredHistoryPhase G i =
        anchoredHistoryPhase H ⟨i.val, by omega⟩) ∧
      (⟦⟨n + k, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition) = ⟦⟨n, G⟩⟧ := by
  first
    | (revert cfg D T n k H z hp ht; exact @_root_.P2M_Sol_38d5c8ad2f9e448ebe737f2f847be364.solution)
    | (revert cfg D T n k H z hp ht; exact no_implicit_lambda% _root_.P2M_Sol_38d5c8ad2f9e448ebe737f2f847be364.solution)
    | (revert cfg D T n k H z hp ht; exact _root_.P2M_Sol_38d5c8ad2f9e448ebe737f2f847be364.solution)
    | (apply _root_.P2M_Sol_38d5c8ad2f9e448ebe737f2f847be364.solution <;> assumption)
    | exact _root_.P2M_Sol_38d5c8ad2f9e448ebe737f2f847be364.solution
    | (intros; apply _root_.P2M_Sol_38d5c8ad2f9e448ebe737f2f847be364.solution <;> assumption)
