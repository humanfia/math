import Submission.P2M.Sol_8a7e01b9e7744b23b8393ff9ce244f84
import Submission.Definitions.Def_Geometry_Equichordal_ComplexAxialDynamics

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexTdyn_reflection (b : ℝ) (z : AffinePoint) :
    complexTdyn b (z.1, -z.2) = ((complexTdyn b z).1, -(complexTdyn b z).2) := by
  first
    | (revert b z; exact @_root_.P2M_Sol_8a7e01b9e7744b23b8393ff9ce244f84.solution)
    | (revert b z; exact no_implicit_lambda% _root_.P2M_Sol_8a7e01b9e7744b23b8393ff9ce244f84.solution)
    | (revert b z; exact _root_.P2M_Sol_8a7e01b9e7744b23b8393ff9ce244f84.solution)
    | (apply _root_.P2M_Sol_8a7e01b9e7744b23b8393ff9ce244f84.solution <;> assumption)
    | exact _root_.P2M_Sol_8a7e01b9e7744b23b8393ff9ce244f84.solution
    | (intros; apply _root_.P2M_Sol_8a7e01b9e7744b23b8393ff9ce244f84.solution <;> assumption)
