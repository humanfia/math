import Submission.P2M.Sol_926cc154b3094ec09b84c2d5cf16fa0c
import Submission.Definitions.Def_Geometry_Equichordal_CircleDynamics
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

open Geometry.Equichordal
open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.circle_two_fixed_global_dynamics (D : CircleTwoFixedData) :
    (∀ x, x ≠ D.q → Tendsto (fun n : ℕ => (D.T^[n]) x) atTop (𝓝 D.p)) ∧
    (∀ x, x ≠ D.p → Tendsto (fun n : ℕ => (D.T.symm^[n]) x) atTop (𝓝 D.q)) := by
  first
    | (revert D; exact @_root_.P2M_Sol_926cc154b3094ec09b84c2d5cf16fa0c.solution)
    | (revert D; exact no_implicit_lambda% _root_.P2M_Sol_926cc154b3094ec09b84c2d5cf16fa0c.solution)
    | (revert D; exact _root_.P2M_Sol_926cc154b3094ec09b84c2d5cf16fa0c.solution)
    | (apply _root_.P2M_Sol_926cc154b3094ec09b84c2d5cf16fa0c.solution <;> assumption)
    | exact _root_.P2M_Sol_926cc154b3094ec09b84c2d5cf16fa0c.solution
    | (intros; apply _root_.P2M_Sol_926cc154b3094ec09b84c2d5cf16fa0c.solution <;> assumption)
