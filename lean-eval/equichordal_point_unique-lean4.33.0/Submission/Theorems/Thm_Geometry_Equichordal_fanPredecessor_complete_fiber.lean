import Submission.P2M.Sol_ec665b7b71ab49ccaa4cd3cf0818b432
import Submission.Definitions.Def_Geometry_Equichordal_FanCoordinates
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine

open Geometry.Equichordal Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanPredecessor_complete_fiber (b : ℂ) (q : ℂ × ℂ) (hq : q ∈ fanPredecessorDomain b) :
    (∀ s : Bool, CartesianAffineRelation b
      (semiProjectivePoint b (fanPredecessor b s q).1 (fanPredecessor b s q).2)
      (semiProjectivePoint b q.1 q.2)) ∧
    Function.Injective (fun s : Bool ↦
      semiProjectivePoint b (fanPredecessor b s q).1 (fanPredecessor b s q).2) ∧
    ∀ p : ℂ × ℂ,
      CartesianAffineRelation b p (semiProjectivePoint b q.1 q.2) ↔
        ∃! s : Bool, p = semiProjectivePoint b (fanPredecessor b s q).1
          (fanPredecessor b s q).2 := by
  first
    | (revert b q hq; exact @_root_.P2M_Sol_ec665b7b71ab49ccaa4cd3cf0818b432.solution)
    | (revert b q hq; exact no_implicit_lambda% _root_.P2M_Sol_ec665b7b71ab49ccaa4cd3cf0818b432.solution)
    | (revert b q hq; exact _root_.P2M_Sol_ec665b7b71ab49ccaa4cd3cf0818b432.solution)
    | (apply _root_.P2M_Sol_ec665b7b71ab49ccaa4cd3cf0818b432.solution <;> assumption)
    | exact _root_.P2M_Sol_ec665b7b71ab49ccaa4cd3cf0818b432.solution
    | (intros; apply _root_.P2M_Sol_ec665b7b71ab49ccaa4cd3cf0818b432.solution <;> assumption)
