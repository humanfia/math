import Submission.P2M.Sol_ed05c9df7e094e7782cd1fffc281a43d
import Submission.Definitions.Def_Geometry_Equichordal_FanCharacteristics
import Submission.Definitions.Def_Geometry_Equichordal_FanEndpointProducts

open Geometry.Equichordal Set Metric Filter Topology Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.boundaryFanData_countable_reciprocal_incidence_exceptions (cfg : GeneralizedConfig) (D : BoundaryFanData cfg) :
    ∃ (r : ℝ) (E : Set ℂ), 0 < r ∧ r < D.r ∧ E.Countable ∧ 0 ∈ E ∧
      ∀ (N : ℕ) (a : ℝ) (U V : List Bool) (c : ℂ),
        a ∈ fanCharacteristicSet cfg.b → a ≠ 0 → c ≠ 0 →
        (¬ {z : ℂ | ‖z‖ < r ∧ ‖(D.B.μ : ℂ)^N * (a : ℂ) * c / z‖ < r ∧
          ∃ H : CartesianProjectiveHistory (cfg.b : ℂ) N,
            H.val 0 = affineToCP2 (-boundaryFanPhase D U z) ∧
            H.val (Fin.last N) = affineToCP2
              (boundaryFanPhase D V ((D.B.μ : ℂ)^N * (a : ℂ) * c / z))}.Countable) → c ∈ E := by
  first
    | (revert cfg D; exact @_root_.P2M_Sol_ed05c9df7e094e7782cd1fffc281a43d.solution)
    | (revert cfg D; exact no_implicit_lambda% _root_.P2M_Sol_ed05c9df7e094e7782cd1fffc281a43d.solution)
    | (revert cfg D; exact _root_.P2M_Sol_ed05c9df7e094e7782cd1fffc281a43d.solution)
    | (apply _root_.P2M_Sol_ed05c9df7e094e7782cd1fffc281a43d.solution <;> assumption)
    | exact _root_.P2M_Sol_ed05c9df7e094e7782cd1fffc281a43d.solution
    | (intros; apply _root_.P2M_Sol_ed05c9df7e094e7782cd1fffc281a43d.solution <;> assumption)
