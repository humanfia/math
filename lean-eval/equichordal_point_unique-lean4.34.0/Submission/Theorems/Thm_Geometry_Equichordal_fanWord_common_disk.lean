import Submission.P2M.Sol_3108ece88907458d840ddc148ed23873
import Submission.Definitions.Def_Geometry_Equichordal_FanWords
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Mathlib.Analysis.Analytic.Basic

open Geometry.Equichordal Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWord_common_disk (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (P Q A r ρ : ℝ) (k : ℤ) (φ : ℂ → ℂ × ℂ)
    (hP : 0 < P) (hQ : 0 < Q) (hA : 0 < A) (hr : 0 < r)
    (hsmall : A * r ^ 2 ≤ 1 / 2) (hsep : 8 * P * r ^ 2 ≤ 1 / 2 - b)
    (hbudget : 4 * Q ^ 2 ≤ P * (1 - ((1 - 2*b) / (1 + 2*b)) ^ 2))
    (habsorb : 16 * P * ((1 - 2*b) / (1 + 2*b)) ^ 2 ≤
      A * (1 / 2 - b) * (1 - ((1 - 2*b) / (1 + 2*b)) ^ 2))
    (hρ : ρ ≤ 1) (hradius : 2 * Q * r < ρ)
    (hquad : ∀ w : ℂ, ‖w‖ < ρ → ‖fanDirectionFunction w - 1‖ ≤ 4 * ‖w‖ ^ 2)
    (hφ : AnalyticOnNhd ℂ φ (ball 0 r)) (hseed : FanMajorantBound P Q A r k φ) :
    let μ := (1 - 2*b) / (1 + 2*b)
    ∀ w : List Bool,
      AnalyticOnNhd ℂ (fanWordCurve (b : ℂ) μ φ w) (ball 0 r) ∧
      FanMajorantBound P Q A r (fanWordIndex k w) (fanWordCurve (b : ℂ) μ φ w) ∧
      ∀ s : Bool, ∀ z : ℂ, ‖z‖ < r →
        fanWordCurve (b : ℂ) μ φ w ((μ : ℂ) * z) ∈ fanPredecessorDomain (b : ℂ) ∧
        CartesianAffineRelation (b : ℂ)
          (semiProjectivePoint (b : ℂ) (fanWordCurve (b : ℂ) μ φ (s::w) z).1
            (fanWordCurve (b : ℂ) μ φ (s::w) z).2)
          (semiProjectivePoint (b : ℂ) (fanWordCurve (b : ℂ) μ φ w ((μ : ℂ) * z)).1
            (fanWordCurve (b : ℂ) μ φ w ((μ : ℂ) * z)).2) ∧
        (1 / 2 - b) / 2 ≤ ‖(fanWordCurve (b : ℂ) μ φ (s::w) z).1 - (b : ℂ)‖ := by
  first
    | (revert b hb hb1 P Q A r ρ k φ hP hQ hA hr hsmall hsep hbudget habsorb hρ hradius hquad hφ hseed; exact @_root_.P2M_Sol_3108ece88907458d840ddc148ed23873.solution)
    | (revert b hb hb1 P Q A r ρ k φ hP hQ hA hr hsmall hsep hbudget habsorb hρ hradius hquad hφ hseed; exact no_implicit_lambda% _root_.P2M_Sol_3108ece88907458d840ddc148ed23873.solution)
    | (revert b hb hb1 P Q A r ρ k φ hP hQ hA hr hsmall hsep hbudget habsorb hρ hradius hquad hφ hseed; exact _root_.P2M_Sol_3108ece88907458d840ddc148ed23873.solution)
    | (apply _root_.P2M_Sol_3108ece88907458d840ddc148ed23873.solution <;> assumption)
    | exact _root_.P2M_Sol_3108ece88907458d840ddc148ed23873.solution
    | (intros; apply _root_.P2M_Sol_3108ece88907458d840ddc148ed23873.solution <;> assumption)
