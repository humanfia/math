import Submission.P2M.Sol_69c7a817d00c4a4593757d390f8a71a0
import Submission.Definitions.Def_Geometry_Equichordal_FanCoordinates

open Geometry.Equichordal Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanDirectionFunction_quadratic_bound : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
    ∀ w : ℂ, ‖w‖ < r → ‖fanDirectionFunction w - 1‖ ≤ 4 * ‖w‖ ^ 2 := by
  first
    | (exact @_root_.P2M_Sol_69c7a817d00c4a4593757d390f8a71a0.solution)
    | (exact no_implicit_lambda% _root_.P2M_Sol_69c7a817d00c4a4593757d390f8a71a0.solution)
    | (exact _root_.P2M_Sol_69c7a817d00c4a4593757d390f8a71a0.solution)
    | (apply _root_.P2M_Sol_69c7a817d00c4a4593757d390f8a71a0.solution <;> assumption)
    | exact _root_.P2M_Sol_69c7a817d00c4a4593757d390f8a71a0.solution
    | (intros; apply _root_.P2M_Sol_69c7a817d00c4a4593757d390f8a71a0.solution <;> assumption)
