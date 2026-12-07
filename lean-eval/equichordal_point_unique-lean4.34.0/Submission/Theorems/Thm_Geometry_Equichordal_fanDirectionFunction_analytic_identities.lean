import Submission.P2M.Sol_b3d53e60042e4559899fde4aba4ee319
import Submission.Definitions.Def_Geometry_Equichordal_FanCoordinates
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Basic

open Geometry.Equichordal Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanDirectionFunction_analytic_identities :
    AnalyticOnNhd ℂ fanDirectionFunction (ball 0 1) ∧
    fanDirectionFunction 0 = 1 ∧
    HasDerivAt fanDirectionFunction 0 0 ∧
    (∀ w : ℂ, fanDirectionFunction (-w) = fanDirectionFunction w) ∧
    ∀ w : ℂ, ‖w‖ < 1 →
      fanDirectionFunction w ^ 2 * (1 + w ^ 2) = 1 := by
  first
    | (exact @_root_.P2M_Sol_b3d53e60042e4559899fde4aba4ee319.solution)
    | (exact no_implicit_lambda% _root_.P2M_Sol_b3d53e60042e4559899fde4aba4ee319.solution)
    | (exact _root_.P2M_Sol_b3d53e60042e4559899fde4aba4ee319.solution)
    | (apply _root_.P2M_Sol_b3d53e60042e4559899fde4aba4ee319.solution <;> assumption)
    | exact _root_.P2M_Sol_b3d53e60042e4559899fde4aba4ee319.solution
    | (intros; apply _root_.P2M_Sol_b3d53e60042e4559899fde4aba4ee319.solution <;> assumption)
