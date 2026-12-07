import Submission.P2M.Sol_3528f42e1f024427bba20d85a0fe92f2
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanAxialMultiplier_even_lower_bound (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let ν := μ * ((3 - 2 * b) / (3 + 2 * b))
    0 < μ ∧ μ < 1 ∧ μ ^ 2 < ν ∧ ν < 1 ∧
      (∀ k : ℤ, μ * ‖fanSlopeTransfer (b : ℂ) (fanHalfCenter k)‖ =
        fanAxialMultiplier b k) ∧
      ∀ k : ℤ, Even k → ν ≤ fanAxialMultiplier b k := by
  first
    | (revert b hb hb1; exact @_root_.P2M_Sol_3528f42e1f024427bba20d85a0fe92f2.solution)
    | (revert b hb hb1; exact no_implicit_lambda% _root_.P2M_Sol_3528f42e1f024427bba20d85a0fe92f2.solution)
    | (revert b hb hb1; exact _root_.P2M_Sol_3528f42e1f024427bba20d85a0fe92f2.solution)
    | (apply _root_.P2M_Sol_3528f42e1f024427bba20d85a0fe92f2.solution <;> assumption)
    | exact _root_.P2M_Sol_3528f42e1f024427bba20d85a0fe92f2.solution
    | (intros; apply _root_.P2M_Sol_3528f42e1f024427bba20d85a0fe92f2.solution <;> assumption)
