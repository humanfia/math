import Submission.P2M.Sol_36c139ef206b4defa4e754ef46113201
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWordCharacteristic_explicit_strict_maximum (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 2) :
    let ν := ((1 - 2 * b) / (1 + 2 * b)) * ((3 - 2 * b) / (3 + 2 * b))
    0 < ν ∧ ν < 1 ∧ fanWordCharacteristic b [true, true] = ν ∧
      ∀ w : List Bool, fanWordCharacteristic b w ≠ 1 → fanWordCharacteristic b w ≤ ν := by
  first
    | (revert b hb hb'; exact @_root_.P2M_Sol_36c139ef206b4defa4e754ef46113201.solution)
    | (revert b hb hb'; exact no_implicit_lambda% _root_.P2M_Sol_36c139ef206b4defa4e754ef46113201.solution)
    | (revert b hb hb'; exact _root_.P2M_Sol_36c139ef206b4defa4e754ef46113201.solution)
    | (apply _root_.P2M_Sol_36c139ef206b4defa4e754ef46113201.solution <;> assumption)
    | exact _root_.P2M_Sol_36c139ef206b4defa4e754ef46113201.solution
    | (intros; apply _root_.P2M_Sol_36c139ef206b4defa4e754ef46113201.solution <;> assumption)
