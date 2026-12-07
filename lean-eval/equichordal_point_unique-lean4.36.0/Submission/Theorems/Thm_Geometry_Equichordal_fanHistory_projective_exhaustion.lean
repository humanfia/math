import Submission.P2M.Sol_f3edde29c6ba400fb65d36e795bc0da2
import Submission.Definitions.Def_Geometry_Equichordal_FanHistoryCharts
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian

open Geometry.Equichordal Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanHistory_projective_exhaustion (b : ℂ) (μ : ℝ) (φ : ℂ → ℂ × ℂ) (r : ℝ)
    (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hdom : ∀ w : List Bool, ∀ z : ℂ, ‖z‖ < r →
      fanWordCurve b μ φ w ((μ : ℂ) * z) ∈ fanPredecessorDomain b)
    (n : ℕ) (z : ℂ) (hz : ‖z‖ < r) (p : CartesianProjectiveHistory b n)
    (hp : p.val (Fin.last n) = affineToCP2 (semiProjectivePoint b
      (φ ((μ : ℂ) ^ n * z)).1 (φ ((μ : ℂ) ^ n * z)).2)) :
    ∃! w : Fin n → Bool, ∀ i : Fin (n + 1),
      p.val i = affineToCP2 (fanHistory b μ φ w z i) := by
  first
    | (revert b μ φ r hμ hμ1 hdom n z hz p hp; exact @_root_.P2M_Sol_f3edde29c6ba400fb65d36e795bc0da2.solution)
    | (revert b μ φ r hμ hμ1 hdom n z hz p hp; exact no_implicit_lambda% _root_.P2M_Sol_f3edde29c6ba400fb65d36e795bc0da2.solution)
    | (revert b μ φ r hμ hμ1 hdom n z hz p hp; exact _root_.P2M_Sol_f3edde29c6ba400fb65d36e795bc0da2.solution)
    | (apply _root_.P2M_Sol_f3edde29c6ba400fb65d36e795bc0da2.solution <;> assumption)
    | exact _root_.P2M_Sol_f3edde29c6ba400fb65d36e795bc0da2.solution
    | (intros; apply _root_.P2M_Sol_f3edde29c6ba400fb65d36e795bc0da2.solution <;> assumption)
