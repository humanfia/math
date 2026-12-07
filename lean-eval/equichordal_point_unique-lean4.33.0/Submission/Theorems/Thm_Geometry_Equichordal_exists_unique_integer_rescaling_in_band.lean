import Submission.P2M.Sol_85fad7769bc3425da5b33a8ffb44f7c3
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.exists_unique_integer_rescaling_in_band (μ x a : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hx : 0 < x) (ha : 0 < a) :
    ∃! n : ℤ, a ≤ μ ^ n * x ∧ μ ^ n * x < a / μ := by
  first
    | (revert μ x a hμ0 hμ1 hx ha; exact @_root_.P2M_Sol_85fad7769bc3425da5b33a8ffb44f7c3.solution)
    | (revert μ x a hμ0 hμ1 hx ha; exact no_implicit_lambda% _root_.P2M_Sol_85fad7769bc3425da5b33a8ffb44f7c3.solution)
    | (revert μ x a hμ0 hμ1 hx ha; exact _root_.P2M_Sol_85fad7769bc3425da5b33a8ffb44f7c3.solution)
    | (apply _root_.P2M_Sol_85fad7769bc3425da5b33a8ffb44f7c3.solution <;> assumption)
    | exact _root_.P2M_Sol_85fad7769bc3425da5b33a8ffb44f7c3.solution
    | (intros; apply _root_.P2M_Sol_85fad7769bc3425da5b33a8ffb44f7c3.solution <;> assumption)
