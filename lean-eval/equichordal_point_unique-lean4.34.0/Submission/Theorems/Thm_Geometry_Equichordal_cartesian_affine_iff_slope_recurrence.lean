import Submission.P2M.Sol_fae69f87ce21479b82180f117a9e615d
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Submission.Definitions.Def_Geometry_Equichordal_FanCoordinates

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_affine_iff_slope_recurrence (b x w x' w' : ℂ) (hx : x - b ≠ 0)
    (hx' : x' + b ≠ 0) (hw : ‖w‖ < 1) :
    CartesianAffineRelation b (semiProjectivePoint b x w)
      (semiProjectivePoint b x' w') ↔
      w = fanSlopeTransfer b x' * w' ∧
        ∃ s : Bool,
          x = -x' + (if s then 1 else -1) * fanDirectionFunction w := by
  first
    | (revert b x w x' w' hx hx' hw; exact @_root_.P2M_Sol_fae69f87ce21479b82180f117a9e615d.solution)
    | (revert b x w x' w' hx hx' hw; exact no_implicit_lambda% _root_.P2M_Sol_fae69f87ce21479b82180f117a9e615d.solution)
    | (revert b x w x' w' hx hx' hw; exact _root_.P2M_Sol_fae69f87ce21479b82180f117a9e615d.solution)
    | (apply _root_.P2M_Sol_fae69f87ce21479b82180f117a9e615d.solution <;> assumption)
    | exact _root_.P2M_Sol_fae69f87ce21479b82180f117a9e615d.solution
    | (intros; apply _root_.P2M_Sol_fae69f87ce21479b82180f117a9e615d.solution <;> assumption)
