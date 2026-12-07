import Submission.P2M.Sol_213bedd75c2d4a2a94714c7986bd67f1
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWordCharacteristic_eq_one_iff_principal (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2) (w : List Bool) :
    (fanWordIndex 0 w = 0 ∧ fanWordCharacteristic b w = 1) ↔
      w = List.replicate w.length false := by
  first
    | (revert b hb hb1 w; exact @_root_.P2M_Sol_213bedd75c2d4a2a94714c7986bd67f1.solution)
    | (revert b hb hb1 w; exact no_implicit_lambda% _root_.P2M_Sol_213bedd75c2d4a2a94714c7986bd67f1.solution)
    | (revert b hb hb1 w; exact _root_.P2M_Sol_213bedd75c2d4a2a94714c7986bd67f1.solution)
    | (apply _root_.P2M_Sol_213bedd75c2d4a2a94714c7986bd67f1.solution <;> assumption)
    | exact _root_.P2M_Sol_213bedd75c2d4a2a94714c7986bd67f1.solution
    | (intros; apply _root_.P2M_Sol_213bedd75c2d4a2a94714c7986bd67f1.solution <;> assumption)
