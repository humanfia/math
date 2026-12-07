import Submission.P2M.Sol_d61ee011230e4a29a034910b9c4ad12f
import Submission.Definitions.Def_Geometry_Equichordal_ComplexAxialDynamics

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexTdyn_axis_fixed (b x : ℝ)
    (hx : x ∈ Ioo (max b (-b) - 1) (min b (-b)) ∪
      Ioo (max b (-b)) (1 + min b (-b))) :
    axisPoint x ∈ dynDomain b ∧
      complexTdyn b ((x : ℂ), 0) = ((x : ℂ), 0) := by
  first
    | (revert b x hx; exact @_root_.P2M_Sol_d61ee011230e4a29a034910b9c4ad12f.solution)
    | (revert b x hx; exact no_implicit_lambda% _root_.P2M_Sol_d61ee011230e4a29a034910b9c4ad12f.solution)
    | (revert b x hx; exact _root_.P2M_Sol_d61ee011230e4a29a034910b9c4ad12f.solution)
    | (apply _root_.P2M_Sol_d61ee011230e4a29a034910b9c4ad12f.solution <;> assumption)
    | exact _root_.P2M_Sol_d61ee011230e4a29a034910b9c4ad12f.solution
    | (intros; apply _root_.P2M_Sol_d61ee011230e4a29a034910b9c4ad12f.solution <;> assumption)
