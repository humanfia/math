import Submission.P2M.Sol_bd240724f7694202b1a76d2172949696
import Submission.Definitions.Def_Geometry_Equichordal_FanCoordinates
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanPredecessor_projective_complete_fiber (b : ℂ) (q : ℂ × ℂ) (hq : q ∈ fanPredecessorDomain b) :
    (∀ s : Bool, CartesianProjectiveRelation b
      (affineToCP2 (semiProjectivePoint b
        (fanPredecessor b s q).1 (fanPredecessor b s q).2))
      (affineToCP2 (semiProjectivePoint b q.1 q.2))) ∧
    Function.Injective (fun s : Bool => affineToCP2
      (semiProjectivePoint b (fanPredecessor b s q).1 (fanPredecessor b s q).2)) ∧
    ∀ p : CP2,
      CartesianProjectiveRelation b p (affineToCP2 (semiProjectivePoint b q.1 q.2)) ↔
        ∃! s : Bool, p = affineToCP2 (semiProjectivePoint b
          (fanPredecessor b s q).1 (fanPredecessor b s q).2) := by
  first
    | (revert b q hq; exact @_root_.P2M_Sol_bd240724f7694202b1a76d2172949696.solution)
    | (revert b q hq; exact no_implicit_lambda% _root_.P2M_Sol_bd240724f7694202b1a76d2172949696.solution)
    | (revert b q hq; exact _root_.P2M_Sol_bd240724f7694202b1a76d2172949696.solution)
    | (apply _root_.P2M_Sol_bd240724f7694202b1a76d2172949696.solution <;> assumption)
    | exact _root_.P2M_Sol_bd240724f7694202b1a76d2172949696.solution
    | (intros; apply _root_.P2M_Sol_bd240724f7694202b1a76d2172949696.solution <;> assumption)
