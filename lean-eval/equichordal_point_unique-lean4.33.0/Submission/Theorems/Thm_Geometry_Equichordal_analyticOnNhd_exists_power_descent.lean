import Submission.P2M.Sol_b777a098ba35406294638f9dbf3f1fe7
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticOnNhd_exists_power_descent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (g : ℂ → E) (r : ℝ) (hr : 0 < r) (d : ℕ) (hd : 0 < d)
    (hg : AnalyticOnNhd ℂ g (ball 0 r))
    (hconstant : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      z ^ d = w ^ d → g z = g w) :
    ∃ G : ℂ → E,
      AnalyticOnNhd ℂ G (ball 0 (r ^ d)) ∧ G 0 = g 0 ∧
      (∀ z ∈ ball (0 : ℂ) r, G (z ^ d) = g z) ∧
      G '' ball 0 (r ^ d) = g '' ball 0 r ∧
      Filter.map G (𝓝 0) = Filter.map g (𝓝 0) ∧
      (∀ G' : ℂ → E, (∀ z ∈ ball (0 : ℂ) r, G' (z ^ d) = g z) →
        EqOn G' G (ball 0 (r ^ d))) := by
  first
    | (revert E g r hr d hd hg hconstant; exact @_root_.P2M_Sol_b777a098ba35406294638f9dbf3f1fe7.solution)
    | (revert E g r hr d hd hg hconstant; exact no_implicit_lambda% _root_.P2M_Sol_b777a098ba35406294638f9dbf3f1fe7.solution)
    | (revert E g r hr d hd hg hconstant; exact _root_.P2M_Sol_b777a098ba35406294638f9dbf3f1fe7.solution)
    | (apply _root_.P2M_Sol_b777a098ba35406294638f9dbf3f1fe7.solution <;> assumption)
    | exact _root_.P2M_Sol_b777a098ba35406294638f9dbf3f1fe7.solution
    | (intros; apply _root_.P2M_Sol_b777a098ba35406294638f9dbf3f1fe7.solution <;> assumption)
