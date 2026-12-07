import Submission.P2M.Sol_39990f8e26ec46adae10ce777f4b98bd
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWord_centered_append (b : ℝ) (u v : List Bool) (hv : fanWordIndex 0 v = 0) :
    fanWordIndex 0 (u ++ v) = fanWordIndex 0 u ∧
    fanWordTrace (u ++ v) = fanWordTrace u ++ fanWordTrace v ∧
    fanWordCharacteristic b (u ++ v) =
      fanWordCharacteristic b u * fanWordCharacteristic b v := by
  first
    | (revert b u v hv; exact @_root_.P2M_Sol_39990f8e26ec46adae10ce777f4b98bd.solution)
    | (revert b u v hv; exact no_implicit_lambda% _root_.P2M_Sol_39990f8e26ec46adae10ce777f4b98bd.solution)
    | (revert b u v hv; exact _root_.P2M_Sol_39990f8e26ec46adae10ce777f4b98bd.solution)
    | (apply _root_.P2M_Sol_39990f8e26ec46adae10ce777f4b98bd.solution <;> assumption)
    | exact _root_.P2M_Sol_39990f8e26ec46adae10ce777f4b98bd.solution
    | (intros; apply _root_.P2M_Sol_39990f8e26ec46adae10ce777f4b98bd.solution <;> assumption)
