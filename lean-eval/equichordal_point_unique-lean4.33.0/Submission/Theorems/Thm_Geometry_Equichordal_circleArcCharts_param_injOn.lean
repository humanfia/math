import Submission.P2M.Sol_a95da368167b4cda80ac15b6680dc8d5
import Submission.Definitions.Def_Geometry_Equichordal_CircleArcCharts

open Topology Filter Set Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.circleArcCharts_param_injOn {C : Type} [TopologicalSpace C]
    {p q : C} (A : CircleArcCharts p q) (ε : Bool) :
    Set.InjOn (A.param ε) (Icc (0 : ℝ) 1) := by
  first
    | (revert C p q A ε; exact @_root_.P2M_Sol_a95da368167b4cda80ac15b6680dc8d5.solution)
    | (revert C p q A ε; exact no_implicit_lambda% _root_.P2M_Sol_a95da368167b4cda80ac15b6680dc8d5.solution)
    | (revert C p q A ε; exact _root_.P2M_Sol_a95da368167b4cda80ac15b6680dc8d5.solution)
    | (apply _root_.P2M_Sol_a95da368167b4cda80ac15b6680dc8d5.solution <;> assumption)
    | exact _root_.P2M_Sol_a95da368167b4cda80ac15b6680dc8d5.solution
    | (intros; apply _root_.P2M_Sol_a95da368167b4cda80ac15b6680dc8d5.solution <;> assumption)
