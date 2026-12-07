import Submission.P2M.Sol_ebd0569aa3d14e49aafba8f2812d0905
import Submission.Definitions.Def_Geometry_Equichordal_FanWords
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Basic

open Geometry.Equichordal Filter Topology Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWord_exists_common_disk (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (k : ℤ) (φ : ℂ → ℂ × ℂ) (R : ℝ) (hR : 0 < R)
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = (fanHalfCenter k, 0))
    (hx : (deriv φ 0).1 = 0) :
    let μ := (1 - 2*b) / (1 + 2*b)
    ∃ P Q A r : ℝ, 0 < P ∧ 0 < Q ∧ 0 < A ∧ 0 < r ∧ r < R ∧ A * r ^ 2 ≤ 1 / 2 ∧
      ∀ w : List Bool,
        AnalyticOnNhd ℂ (fanWordCurve (b : ℂ) μ φ w) (ball 0 r) ∧
        FanMajorantBound P Q A r (fanWordIndex k w) (fanWordCurve (b : ℂ) μ φ w) ∧
        fanWordCurve (b : ℂ) μ φ w 0 = (fanHalfCenter (fanWordIndex k w), 0) ∧
        ∀ s : Bool, ∀ z : ℂ, ‖z‖ < r →
          fanWordCurve (b : ℂ) μ φ w ((μ : ℂ) * z) ∈ fanPredecessorDomain (b : ℂ) ∧
          CartesianAffineRelation (b : ℂ)
            (semiProjectivePoint (b : ℂ) (fanWordCurve (b : ℂ) μ φ (s::w) z).1
              (fanWordCurve (b : ℂ) μ φ (s::w) z).2)
            (semiProjectivePoint (b : ℂ) (fanWordCurve (b : ℂ) μ φ w ((μ : ℂ) * z)).1
              (fanWordCurve (b : ℂ) μ φ w ((μ : ℂ) * z)).2) ∧
          (1 / 2 - b) / 2 ≤ ‖(fanWordCurve (b : ℂ) μ φ (s::w) z).1 - (b : ℂ)‖ := by
  first
    | (revert b hb hb1 k φ R hR hφ hφ0 hx; exact @_root_.P2M_Sol_ebd0569aa3d14e49aafba8f2812d0905.solution)
    | (revert b hb hb1 k φ R hR hφ hφ0 hx; exact no_implicit_lambda% _root_.P2M_Sol_ebd0569aa3d14e49aafba8f2812d0905.solution)
    | (revert b hb hb1 k φ R hR hφ hφ0 hx; exact _root_.P2M_Sol_ebd0569aa3d14e49aafba8f2812d0905.solution)
    | (apply _root_.P2M_Sol_ebd0569aa3d14e49aafba8f2812d0905.solution <;> assumption)
    | exact _root_.P2M_Sol_ebd0569aa3d14e49aafba8f2812d0905.solution
    | (intros; apply _root_.P2M_Sol_ebd0569aa3d14e49aafba8f2812d0905.solution <;> assumption)
