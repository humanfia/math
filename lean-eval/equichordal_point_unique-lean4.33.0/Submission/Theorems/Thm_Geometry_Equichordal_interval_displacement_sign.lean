import Submission.P2M.Sol_aeae0ec70c6942258373ba0d2ca73ab0
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

open Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.interval_displacement_sign
    (F : Ioo (0 : ℝ) 1 → Ioo (0 : ℝ) 1)
    (hF : Continuous F) (hfix : ∀ t, F t ≠ t) :
    (∀ t, (F t).1 < t.1) ∨ (∀ t, t.1 < (F t).1) := by
  first
    | (revert F hF hfix; exact @_root_.P2M_Sol_aeae0ec70c6942258373ba0d2ca73ab0.solution)
    | (revert F hF hfix; exact no_implicit_lambda% _root_.P2M_Sol_aeae0ec70c6942258373ba0d2ca73ab0.solution)
    | (revert F hF hfix; exact _root_.P2M_Sol_aeae0ec70c6942258373ba0d2ca73ab0.solution)
    | (apply _root_.P2M_Sol_aeae0ec70c6942258373ba0d2ca73ab0.solution <;> assumption)
    | exact _root_.P2M_Sol_aeae0ec70c6942258373ba0d2ca73ab0.solution
    | (intros; apply _root_.P2M_Sol_aeae0ec70c6942258373ba0d2ca73ab0.solution <;> assumption)
