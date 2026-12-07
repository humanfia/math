import Submission.P2M.Sol_48822da7ca7544afa6d94dbf1d944b84
import Submission.Definitions.Def_Geometry_Equichordal_FanComposition

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWordCurve_composition (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ) (u v : List Bool) :
    (∀ p, fanWordMap b (u ++ v) p = fanWordMap b u (fanWordMap b v p)) ∧
    (∀ z, fanWordCurve b μ φ u z =
      fanWordMap b u (φ ((μ : ℂ) ^ u.length * z))) ∧
    (∀ z, fanWordCurve b μ φ (u ++ v) z =
      fanWordMap b u (fanWordCurve b μ φ v ((μ : ℂ) ^ u.length * z))) ∧
    (∀ c z : ℂ, fanWordCurve b μ (fun t => φ (c * t)) u z =
      fanWordCurve b μ φ u (c * z)) := by
  first
    | (revert b μ φ u v; exact @_root_.P2M_Sol_48822da7ca7544afa6d94dbf1d944b84.solution)
    | (revert b μ φ u v; exact no_implicit_lambda% _root_.P2M_Sol_48822da7ca7544afa6d94dbf1d944b84.solution)
    | (revert b μ φ u v; exact _root_.P2M_Sol_48822da7ca7544afa6d94dbf1d944b84.solution)
    | (apply _root_.P2M_Sol_48822da7ca7544afa6d94dbf1d944b84.solution <;> assumption)
    | exact _root_.P2M_Sol_48822da7ca7544afa6d94dbf1d944b84.solution
    | (intros; apply _root_.P2M_Sol_48822da7ca7544afa6d94dbf1d944b84.solution <;> assumption)
