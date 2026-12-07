import Submission.P2M.Sol_252d130ca8694b5f945f9c0c5fb5c6c5
import Submission.Definitions.Def_Geometry_Equichordal_FanTrajectories

open Geometry.Equichordal

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanWordTrajectory_exhaustion (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ) (r : ℝ)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hdom : ∀ w : List Bool, ∀ z : ℂ, ‖z‖ < r →
      fanWordCurve b μ φ w ((μ : ℂ) * z) ∈ fanPredecessorDomain b)
    (n : ℕ) (z : ℂ) (hz : ‖z‖ < r) :
    (∀ w : List Bool, w.length = n →
      (fanWordTrajectory b μ φ w z).length = n + 1 ∧
      IsFiniteAffineTrajectory b
        (semiProjectivePoint b (φ ((μ : ℂ) ^ n * z)).1 (φ ((μ : ℂ) ^ n * z)).2)
        (fanWordTrajectory b μ φ w z)) ∧
    ∀ L : List (ℂ × ℂ),
      (L.length = n + 1 ∧ IsFiniteAffineTrajectory b
        (semiProjectivePoint b (φ ((μ : ℂ) ^ n * z)).1 (φ ((μ : ℂ) ^ n * z)).2) L) ↔
        ∃! w : List Bool, w.length = n ∧ fanWordTrajectory b μ φ w z = L := by
  first
    | (revert b μ φ r hμ hμ1 hdom n z hz; exact @_root_.P2M_Sol_252d130ca8694b5f945f9c0c5fb5c6c5.solution)
    | (revert b μ φ r hμ hμ1 hdom n z hz; exact no_implicit_lambda% _root_.P2M_Sol_252d130ca8694b5f945f9c0c5fb5c6c5.solution)
    | (revert b μ φ r hμ hμ1 hdom n z hz; exact _root_.P2M_Sol_252d130ca8694b5f945f9c0c5fb5c6c5.solution)
    | (apply _root_.P2M_Sol_252d130ca8694b5f945f9c0c5fb5c6c5.solution <;> assumption)
    | exact _root_.P2M_Sol_252d130ca8694b5f945f9c0c5fb5c6c5.solution
    | (intros; apply _root_.P2M_Sol_252d130ca8694b5f945f9c0c5fb5c6c5.solution <;> assumption)
