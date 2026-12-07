import Submission.P2M.Sol_2895a4a255864ae9aeec922cd19a895a
import Mathlib.Data.Real.Basic

open Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.positive_lower_bound_contraction_obstruction {X : Type*} [Nonempty X]
    (w : X → ℝ) (δ q : ℝ) (hδ : 0 < δ) (hq : q < 1)
    (hlower : ∀ x, δ ≤ w x)
    (hdesc : ∀ x, ∃ y, w y ≤ q * w x) : False := by
  first
    | (revert X w δ q hδ hq hlower hdesc; exact @_root_.P2M_Sol_2895a4a255864ae9aeec922cd19a895a.solution)
    | (revert X w δ q hδ hq hlower hdesc; exact no_implicit_lambda% _root_.P2M_Sol_2895a4a255864ae9aeec922cd19a895a.solution)
    | (revert X w δ q hδ hq hlower hdesc; exact _root_.P2M_Sol_2895a4a255864ae9aeec922cd19a895a.solution)
    | (apply _root_.P2M_Sol_2895a4a255864ae9aeec922cd19a895a.solution <;> assumption)
    | exact _root_.P2M_Sol_2895a4a255864ae9aeec922cd19a895a.solution
    | (intros; apply _root_.P2M_Sol_2895a4a255864ae9aeec922cd19a895a.solution <;> assumption)
