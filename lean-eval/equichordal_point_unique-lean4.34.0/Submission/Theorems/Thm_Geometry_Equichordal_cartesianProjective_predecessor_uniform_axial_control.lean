import Submission.P2M.Sol_2476393734f7487c9334f8e43beda0d2
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Mathlib.Analysis.Normed.Group.Continuity

open Geometry.Equichordal Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesianProjective_predecessor_uniform_axial_control (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (b a : ℂ) (q : ℂ × ℂ) (p : CP2),
      d ≤ ‖a - b‖ → d ≤ ‖a + b‖ → ‖q - (a, 0)‖ < δ →
      CartesianProjectiveRelation b p (affineToCP2 q) →
      ∃ (s : Bool) (v : ℂ × ℂ), p = affineToCP2 v ∧
        ‖v - ((if s then 1 else -1) - a, 0)‖ < ε := by
  first
    | (revert d ε hd hε; exact @_root_.P2M_Sol_2476393734f7487c9334f8e43beda0d2.solution)
    | (revert d ε hd hε; exact no_implicit_lambda% _root_.P2M_Sol_2476393734f7487c9334f8e43beda0d2.solution)
    | (revert d ε hd hε; exact _root_.P2M_Sol_2476393734f7487c9334f8e43beda0d2.solution)
    | (apply _root_.P2M_Sol_2476393734f7487c9334f8e43beda0d2.solution <;> assumption)
    | exact _root_.P2M_Sol_2476393734f7487c9334f8e43beda0d2.solution
    | (intros; apply _root_.P2M_Sol_2476393734f7487c9334f8e43beda0d2.solution <;> assumption)
