import Submission.P2M.Sol_a3e2abb63fbe4adea6e7da049ca4dc92
import Submission.Definitions.Def_Geometry_Equichordal_FanCoordinates
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanPredecessor_projective_reflected_complete_fiber (b : ℂ) (q : ℂ × ℂ) (hq : q ∈ fanPredecessorDomain b) :
    ∀ p : CP2,
      CartesianProjectiveRelation b
        (affineToCP2 (-semiProjectivePoint b q.1 q.2)) p ↔
      ∃! s : Bool, p = affineToCP2
        (-semiProjectivePoint b (fanPredecessor b s q).1 (fanPredecessor b s q).2) := by
  first
    | (revert b q hq; exact @_root_.P2M_Sol_a3e2abb63fbe4adea6e7da049ca4dc92.solution)
    | (revert b q hq; exact no_implicit_lambda% _root_.P2M_Sol_a3e2abb63fbe4adea6e7da049ca4dc92.solution)
    | (revert b q hq; exact _root_.P2M_Sol_a3e2abb63fbe4adea6e7da049ca4dc92.solution)
    | (apply _root_.P2M_Sol_a3e2abb63fbe4adea6e7da049ca4dc92.solution <;> assumption)
    | exact _root_.P2M_Sol_a3e2abb63fbe4adea6e7da049ca4dc92.solution
    | (intros; apply _root_.P2M_Sol_a3e2abb63fbe4adea6e7da049ca4dc92.solution <;> assumption)
