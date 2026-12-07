import Submission.P2M.Sol_7b867293abf64e368aa2d7cccb2d97ab
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories

open Geometry.Equichordal Metric Set Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_phase_itinerary (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) :
    (∀ n (x : BoundaryAnchoredHistory D n) (i : Fin (n + 1)),
      T.phase (T.shift^[i.val] (⟦⟨n, x⟩⟧ :
        DirectLimit (BoundaryAnchoredHistory D) T.transition)) = anchoredHistoryPhase x i) ∧
    Function.Injective (fun x : DirectLimit (BoundaryAnchoredHistory D) T.transition =>
      fun n : ℕ => T.phase (T.shift^[n] x)) := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_7b867293abf64e368aa2d7cccb2d97ab.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_7b867293abf64e368aa2d7cccb2d97ab.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_7b867293abf64e368aa2d7cccb2d97ab.solution)
    | (apply _root_.P2M_Sol_7b867293abf64e368aa2d7cccb2d97ab.solution <;> assumption)
    | exact _root_.P2M_Sol_7b867293abf64e368aa2d7cccb2d97ab.solution
    | (intros; apply _root_.P2M_Sol_7b867293abf64e368aa2d7cccb2d97ab.solution <;> assumption)
