import Submission.P2M.Sol_21ee1ebca274405ca3112f13ac57de32
import Submission.Definitions.Def_Geometry_Equichordal_FanCoordinates

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanSlopeTransfer_perturbation_bound (b c x : ℂ) (d ε : ℝ) (hd : 0 < d)
    (hcm : d ≤ ‖c - b‖) (hcp : d ≤ ‖c + b‖)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hxc : ‖x - c‖ ≤ ε * d) :
    x + b ≠ 0 ∧
      ‖fanSlopeTransfer b x‖ ≤
        ‖fanSlopeTransfer b c‖ * ((1 + ε) / (1 - ε)) := by
  first
    | (revert b c x d ε hd hcm hcp hε0 hε1 hxc; exact @_root_.P2M_Sol_21ee1ebca274405ca3112f13ac57de32.solution)
    | (revert b c x d ε hd hcm hcp hε0 hε1 hxc; exact no_implicit_lambda% _root_.P2M_Sol_21ee1ebca274405ca3112f13ac57de32.solution)
    | (revert b c x d ε hd hcm hcp hε0 hε1 hxc; exact _root_.P2M_Sol_21ee1ebca274405ca3112f13ac57de32.solution)
    | (apply _root_.P2M_Sol_21ee1ebca274405ca3112f13ac57de32.solution <;> assumption)
    | exact _root_.P2M_Sol_21ee1ebca274405ca3112f13ac57de32.solution
    | (intros; apply _root_.P2M_Sol_21ee1ebca274405ca3112f13ac57de32.solution <;> assumption)
