import Submission.P2M.Sol_245afacc80334433a6e5ab5ce4ea103a
import Submission.Definitions.Def_Geometry_Equichordal_FanHistoryCharts
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

open Geometry.Equichordal Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanHistory_analytic (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ) (r : ℝ)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (ha : ∀ w : List Bool,
      AnalyticOnNhd ℂ (fanWordCurve b μ φ w) (ball (0 : ℂ) r))
    (n : ℕ) (w : Fin n → Bool) :
    AnalyticOnNhd ℂ (fanHistory b μ φ w) (ball (0 : ℂ) r) := by
  first
    | (revert b μ φ r hμ hμ1 ha n w; exact @_root_.P2M_Sol_245afacc80334433a6e5ab5ce4ea103a.solution)
    | (revert b μ φ r hμ hμ1 ha n w; exact no_implicit_lambda% _root_.P2M_Sol_245afacc80334433a6e5ab5ce4ea103a.solution)
    | (revert b μ φ r hμ hμ1 ha n w; exact _root_.P2M_Sol_245afacc80334433a6e5ab5ce4ea103a.solution)
    | (apply _root_.P2M_Sol_245afacc80334433a6e5ab5ce4ea103a.solution <;> assumption)
    | exact _root_.P2M_Sol_245afacc80334433a6e5ab5ce4ea103a.solution
    | (intros; apply _root_.P2M_Sol_245afacc80334433a6e5ab5ce4ea103a.solution <;> assumption)
