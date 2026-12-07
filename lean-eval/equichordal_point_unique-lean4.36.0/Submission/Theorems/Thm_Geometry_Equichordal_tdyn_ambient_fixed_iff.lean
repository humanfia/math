import Submission.P2M.Sol_e8310bedc87b4ac09a25ffd3cecc8115
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal
open Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.tdyn_ambient_fixed_iff {b : ℝ} {X : Plane}
    (hb : b ∈ Set.Ioo 0 (1/2)) (hX : X ∈ dynDomain b) :
    tdynFormula b X = X ↔
      ∃ x : ℝ, X = axisPoint x ∧
        x ∈ Set.Ioo (b-1) (-b) ∪ Set.Ioo b (1-b) := by
  first
    | (revert b X hb hX; exact @_root_.P2M_Sol_e8310bedc87b4ac09a25ffd3cecc8115.solution)
    | (revert b X hb hX; exact no_implicit_lambda% _root_.P2M_Sol_e8310bedc87b4ac09a25ffd3cecc8115.solution)
    | (revert b X hb hX; exact _root_.P2M_Sol_e8310bedc87b4ac09a25ffd3cecc8115.solution)
    | (apply _root_.P2M_Sol_e8310bedc87b4ac09a25ffd3cecc8115.solution <;> assumption)
    | exact _root_.P2M_Sol_e8310bedc87b4ac09a25ffd3cecc8115.solution
    | (intros; apply _root_.P2M_Sol_e8310bedc87b4ac09a25ffd3cecc8115.solution <;> assumption)
