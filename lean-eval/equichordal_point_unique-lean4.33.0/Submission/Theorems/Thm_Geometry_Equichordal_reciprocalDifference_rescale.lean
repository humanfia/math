import Submission.P2M.Sol_922089f3535741b19ceb9198b8fab787
import Submission.Definitions.Def_Geometry_Equichordal_RationalDynamics
import Mathlib.Tactic

open Polynomial Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.reciprocalDifference_rescale (e : ℂˣ) (f : RatFunc ℂ) (μ : ℂ) (hμ : μ ≠ 0) :
  reciprocalDifference (rescaleRat e f) μ hμ =
    rescaleRat e (reciprocalDifference f μ hμ) := by
  first
    | (revert e f μ hμ; exact @_root_.P2M_Sol_922089f3535741b19ceb9198b8fab787.solution)
    | (revert e f μ hμ; exact no_implicit_lambda% _root_.P2M_Sol_922089f3535741b19ceb9198b8fab787.solution)
    | (revert e f μ hμ; exact _root_.P2M_Sol_922089f3535741b19ceb9198b8fab787.solution)
    | (apply _root_.P2M_Sol_922089f3535741b19ceb9198b8fab787.solution <;> assumption)
    | exact _root_.P2M_Sol_922089f3535741b19ceb9198b8fab787.solution
    | (intros; apply _root_.P2M_Sol_922089f3535741b19ceb9198b8fab787.solution <;> assumption)
