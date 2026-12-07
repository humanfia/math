import Submission.P2M.Sol_b23383b9bc9040fd90a29fad58e6eff5
import Submission.Definitions.Def_Geometry_Equichordal_ComplexProjective

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complexProjective_homogeneous_coordinates (n : ℕ) :
    Continuous (fun v : {v : Fin (n + 1) → ℂ // v ≠ 0} =>
      projectivizeVector n v.val v.property) ∧
    Function.Surjective (fun v : {v : Fin (n + 1) → ℂ // v ≠ 0} =>
      projectivizeVector n v.val v.property) ∧
    (∀ (v w : Fin (n + 1) → ℂ) (hv : v ≠ 0) (hw : w ≠ 0),
      projectivizeVector n v hv = projectivizeVector n w hw ↔
        ∃ c : ℂ, c ≠ 0 ∧ w = c • v) := by
  first
    | (revert n; exact @_root_.P2M_Sol_b23383b9bc9040fd90a29fad58e6eff5.solution)
    | (revert n; exact no_implicit_lambda% _root_.P2M_Sol_b23383b9bc9040fd90a29fad58e6eff5.solution)
    | (revert n; exact _root_.P2M_Sol_b23383b9bc9040fd90a29fad58e6eff5.solution)
    | (apply _root_.P2M_Sol_b23383b9bc9040fd90a29fad58e6eff5.solution <;> assumption)
    | exact _root_.P2M_Sol_b23383b9bc9040fd90a29fad58e6eff5.solution
    | (intros; apply _root_.P2M_Sol_b23383b9bc9040fd90a29fad58e6eff5.solution <;> assumption)
