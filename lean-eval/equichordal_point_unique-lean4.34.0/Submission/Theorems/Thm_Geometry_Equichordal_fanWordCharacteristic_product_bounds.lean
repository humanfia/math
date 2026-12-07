import Submission.P2M.Sol_2714c3822cee4d338c78693ba420e6e8
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWordCharacteristic_product_bounds (b : ℝ) (hb : 0 < b) (hb' : b < 1 / 2) :
    let q := ((1 - 2 * b) / (1 + 2 * b)) * ((3 + 2 * b) / (3 - 2 * b))
    0 < q ∧ q < 1 ∧ ∀ w : List Bool,
      fanWordCharacteristic b w =
        ((fanWordActiveTrace w).map (fanAxialMultiplier b)).prod ∧
      0 < fanWordCharacteristic b w ∧
      fanWordCharacteristic b w ≤ q ^ (fanWordActiveTrace w).length ∧
      (fanWordCharacteristic b w = 1 ↔ fanWordActiveTrace w = []) := by
  first
    | (revert b hb hb'; exact @_root_.P2M_Sol_2714c3822cee4d338c78693ba420e6e8.solution)
    | (revert b hb hb'; exact no_implicit_lambda% _root_.P2M_Sol_2714c3822cee4d338c78693ba420e6e8.solution)
    | (revert b hb hb'; exact _root_.P2M_Sol_2714c3822cee4d338c78693ba420e6e8.solution)
    | (apply _root_.P2M_Sol_2714c3822cee4d338c78693ba420e6e8.solution <;> assumption)
    | exact _root_.P2M_Sol_2714c3822cee4d338c78693ba420e6e8.solution
    | (intros; apply _root_.P2M_Sol_2714c3822cee4d338c78693ba420e6e8.solution <;> assumption)
