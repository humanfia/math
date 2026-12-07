import Submission.P2M.Sol_142c473c8148431892cde4aea357eade
import Submission.Definitions.Def_Geometry_Equichordal_FanCoordinates
import Submission.Definitions.Def_Geometry_Equichordal_CartesianAffine
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

open Geometry.Equichordal ContinuousLinearMap Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanPredecessor_local_analytic_curve (b μ x : ℂ) (s : Bool) (φ : ℂ → ℂ × ℂ)
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = (x, 0))
    (hx : x + b ≠ 0) (hsx : (if s then 1 else -1) - x - b ≠ 0) :
    let ψ := fun z : ℂ => fanPredecessor b s (φ (μ * z))
    ψ 0 = ((if s then 1 else -1) - x, 0) ∧
    HasDerivAt ψ
      (-μ * (deriv φ 0).1, fanTransverseFactor b μ x * (deriv φ 0).2) 0 ∧
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℂ ψ (ball 0 r) ∧
      ∀ z ∈ ball 0 r,
        φ (μ * z) ∈ fanPredecessorDomain b ∧
        (ψ z).1 - b ≠ 0 ∧
        CartesianAffineRelation b (semiProjectivePoint b (ψ z).1 (ψ z).2)
          (semiProjectivePoint b (φ (μ * z)).1 (φ (μ * z)).2) := by
  first
    | (revert b μ x s φ hφ hφ0 hx hsx; exact @_root_.P2M_Sol_142c473c8148431892cde4aea357eade.solution)
    | (revert b μ x s φ hφ hφ0 hx hsx; exact no_implicit_lambda% _root_.P2M_Sol_142c473c8148431892cde4aea357eade.solution)
    | (revert b μ x s φ hφ hφ0 hx hsx; exact _root_.P2M_Sol_142c473c8148431892cde4aea357eade.solution)
    | (apply _root_.P2M_Sol_142c473c8148431892cde4aea357eade.solution <;> assumption)
    | exact _root_.P2M_Sol_142c473c8148431892cde4aea357eade.solution
    | (intros; apply _root_.P2M_Sol_142c473c8148431892cde4aea357eade.solution <;> assumption)
