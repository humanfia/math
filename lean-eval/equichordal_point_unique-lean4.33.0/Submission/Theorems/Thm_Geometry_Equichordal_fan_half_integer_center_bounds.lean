import Submission.P2M.Sol_f5baadbbf0064b52a747d22af6abd975
import Submission.Definitions.Def_Geometry_Equichordal_FanWords

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fan_half_integer_center_bounds (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2) (k : ℤ) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    0 < μ ∧ μ < 1 ∧
      1 / 2 - b ≤ ‖fanHalfCenter k - (b : ℂ)‖ ∧
      1 / 2 - b ≤ ‖fanHalfCenter k + (b : ℂ)‖ ∧
      μ * ‖fanSlopeTransfer (b : ℂ) (fanHalfCenter k)‖ ≤ 1 ∧
      ∀ s : Bool, fanHalfCenter (fanNextIndex s k) = (if s then 1 else -1) - fanHalfCenter k := by
  first
    | (revert b hb hb1 k; exact @_root_.P2M_Sol_f5baadbbf0064b52a747d22af6abd975.solution)
    | (revert b hb hb1 k; exact no_implicit_lambda% _root_.P2M_Sol_f5baadbbf0064b52a747d22af6abd975.solution)
    | (revert b hb hb1 k; exact _root_.P2M_Sol_f5baadbbf0064b52a747d22af6abd975.solution)
    | (apply _root_.P2M_Sol_f5baadbbf0064b52a747d22af6abd975.solution <;> assumption)
    | exact _root_.P2M_Sol_f5baadbbf0064b52a747d22af6abd975.solution
    | (intros; apply _root_.P2M_Sol_f5baadbbf0064b52a747d22af6abd975.solution <;> assumption)
