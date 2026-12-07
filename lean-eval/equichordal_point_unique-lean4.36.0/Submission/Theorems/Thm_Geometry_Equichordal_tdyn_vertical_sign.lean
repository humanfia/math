import Submission.P2M.Sol_2a4c49df4186487c88516efc1ddaa00c
import Submission.Definitions.Def_Geometry_Equichordal_AxialDynamics

open LeanEval.Geometry.Equichordal
open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.tdyn_vertical_sign {b : ℝ} {X : Plane} (hX : X ∈ dynDomain b) :
    (0 < (tdynFormula b X) 1 ↔ 0 < X 1) ∧
    ((tdynFormula b X) 1 < 0 ↔ X 1 < 0) := by
  first
    | (revert b X hX; exact @_root_.P2M_Sol_2a4c49df4186487c88516efc1ddaa00c.solution)
    | (revert b X hX; exact no_implicit_lambda% _root_.P2M_Sol_2a4c49df4186487c88516efc1ddaa00c.solution)
    | (revert b X hX; exact _root_.P2M_Sol_2a4c49df4186487c88516efc1ddaa00c.solution)
    | (apply _root_.P2M_Sol_2a4c49df4186487c88516efc1ddaa00c.solution <;> assumption)
    | exact _root_.P2M_Sol_2a4c49df4186487c88516efc1ddaa00c.solution
    | (intros; apply _root_.P2M_Sol_2a4c49df4186487c88516efc1ddaa00c.solution <;> assumption)
