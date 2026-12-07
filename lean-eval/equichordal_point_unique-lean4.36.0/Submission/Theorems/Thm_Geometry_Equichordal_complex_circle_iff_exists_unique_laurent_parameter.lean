import Submission.P2M.Sol_a44896539bfc417e879d0d98e9ee804a
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine

open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complex_circle_iff_exists_unique_laurent_parameter (d e : ℂ) :
    d^2 + e^2 = 1 ↔
      ∃! t : ℂˣ, complexCircleDirection (t : ℂ) = (d, e) := by
  first
    | (revert d e; exact @_root_.P2M_Sol_a44896539bfc417e879d0d98e9ee804a.solution)
    | (revert d e; exact no_implicit_lambda% _root_.P2M_Sol_a44896539bfc417e879d0d98e9ee804a.solution)
    | (revert d e; exact _root_.P2M_Sol_a44896539bfc417e879d0d98e9ee804a.solution)
    | (apply _root_.P2M_Sol_a44896539bfc417e879d0d98e9ee804a.solution <;> assumption)
    | exact _root_.P2M_Sol_a44896539bfc417e879d0d98e9ee804a.solution
    | (intros; apply _root_.P2M_Sol_a44896539bfc417e879d0d98e9ee804a.solution <;> assumption)
