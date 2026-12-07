import Submission.P2M.Sol_7f500976b1a340739da58d5c8dde1e04
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWordCurve_characteristic_bound (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (φ : ℂ → ℂ × ℂ) (P Q R : ℝ) (hP : 0 ≤ P) (hQ : 0 < Q) (hR : 0 < R)
    (hfamily : ∀ (w : List Bool) (z : ℂ), ‖z‖ < R →
      ‖(fanWordCurve (b : ℂ) ((1 - 2 * b) / (1 + 2 * b)) φ w z).1 -
        fanHalfCenter (fanWordIndex 0 w)‖ ≤ P * ‖z‖ ^ 2 ∧
      ‖(fanWordCurve (b : ℂ) ((1 - 2 * b) / (1 + 2 * b)) φ w z).2‖ ≤ Q * ‖z‖) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    ∃ r C : ℝ, 0 < r ∧ r < R ∧ 0 < C ∧
      ∀ (w : List Bool) (z : ℂ), ‖z‖ < r →
        ‖(fanWordCurve (b : ℂ) μ φ w z).1 - fanHalfCenter (fanWordIndex 0 w)‖ ≤
          C * fanWordCharacteristic b w * ‖z‖ ^ 2 ∧
        ‖(fanWordCurve (b : ℂ) μ φ w z).2‖ ≤
          C * fanWordCharacteristic b w * ‖z‖ := by
  first
    | (revert b hb hb1 φ P Q R hP hQ hR hfamily; exact @_root_.P2M_Sol_7f500976b1a340739da58d5c8dde1e04.solution)
    | (revert b hb hb1 φ P Q R hP hQ hR hfamily; exact no_implicit_lambda% _root_.P2M_Sol_7f500976b1a340739da58d5c8dde1e04.solution)
    | (revert b hb hb1 φ P Q R hP hQ hR hfamily; exact _root_.P2M_Sol_7f500976b1a340739da58d5c8dde1e04.solution)
    | (apply _root_.P2M_Sol_7f500976b1a340739da58d5c8dde1e04.solution <;> assumption)
    | exact _root_.P2M_Sol_7f500976b1a340739da58d5c8dde1e04.solution
    | (intros; apply _root_.P2M_Sol_7f500976b1a340739da58d5c8dde1e04.solution <;> assumption)
