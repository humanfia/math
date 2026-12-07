import Submission.P2M.Sol_54198bcb627b4bdb885ddac98737d644
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic
open Geometry.Equichordal Set Topology Filter Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.rawBoundaryTrajectory_nonexistence (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D) : False := by
  first
    | (revert cfg D T; exact @_root_.P2M_Sol_54198bcb627b4bdb885ddac98737d644.solution)
    | (revert cfg D T; exact no_implicit_lambda% _root_.P2M_Sol_54198bcb627b4bdb885ddac98737d644.solution)
    | (revert cfg D T; exact _root_.P2M_Sol_54198bcb627b4bdb885ddac98737d644.solution)
    | (apply _root_.P2M_Sol_54198bcb627b4bdb885ddac98737d644.solution <;> assumption)
    | exact _root_.P2M_Sol_54198bcb627b4bdb885ddac98737d644.solution
    | (intros; apply _root_.P2M_Sol_54198bcb627b4bdb885ddac98737d644.solution <;> assumption)
