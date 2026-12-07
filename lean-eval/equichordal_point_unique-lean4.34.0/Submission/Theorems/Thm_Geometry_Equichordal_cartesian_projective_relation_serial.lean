import Submission.P2M.Sol_585a133106d3448f8bb2cbd8e0732c4f
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.cartesian_projective_relation_serial (b : ℂ) :
    (∀ p : CP2, ∃ q : CP2, CartesianProjectiveRelation b p q) ∧
    (∀ q : CP2, ∃ p : CP2, CartesianProjectiveRelation b p q) := by
  first
    | (revert b; exact @_root_.P2M_Sol_585a133106d3448f8bb2cbd8e0732c4f.solution)
    | (revert b; exact no_implicit_lambda% _root_.P2M_Sol_585a133106d3448f8bb2cbd8e0732c4f.solution)
    | (revert b; exact _root_.P2M_Sol_585a133106d3448f8bb2cbd8e0732c4f.solution)
    | (apply _root_.P2M_Sol_585a133106d3448f8bb2cbd8e0732c4f.solution <;> assumption)
    | exact _root_.P2M_Sol_585a133106d3448f8bb2cbd8e0732c4f.solution
    | (intros; apply _root_.P2M_Sol_585a133106d3448f8bb2cbd8e0732c4f.solution <;> assumption)
