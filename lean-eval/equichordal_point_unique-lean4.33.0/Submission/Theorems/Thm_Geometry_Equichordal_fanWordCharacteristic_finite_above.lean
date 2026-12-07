import Submission.P2M.Sol_5922b19d1f1647b4a4fc4fc23d709ee0
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWordCharacteristic_finite_above (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 2)
    (c : ℝ) (hc : 0 < c) :
    {ν : ℝ | c ≤ ν ∧ ∃ w : List Bool, fanWordCharacteristic b w = ν}.Finite := by
  first
    | (revert b hb hb' c hc; exact @_root_.P2M_Sol_5922b19d1f1647b4a4fc4fc23d709ee0.solution)
    | (revert b hb hb' c hc; exact no_implicit_lambda% _root_.P2M_Sol_5922b19d1f1647b4a4fc4fc23d709ee0.solution)
    | (revert b hb hb' c hc; exact _root_.P2M_Sol_5922b19d1f1647b4a4fc4fc23d709ee0.solution)
    | (apply _root_.P2M_Sol_5922b19d1f1647b4a4fc4fc23d709ee0.solution <;> assumption)
    | exact _root_.P2M_Sol_5922b19d1f1647b4a4fc4fc23d709ee0.solution
    | (intros; apply _root_.P2M_Sol_5922b19d1f1647b4a4fc4fc23d709ee0.solution <;> assumption)
