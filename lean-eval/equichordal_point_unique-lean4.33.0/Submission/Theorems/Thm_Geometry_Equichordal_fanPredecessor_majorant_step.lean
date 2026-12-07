import Submission.P2M.Sol_514b15770cc943aba05916b6bf818d4f
import Submission.Definitions.Def_Geometry_Equichordal_FanCoordinates

open Geometry.Equichordal
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.fanPredecessor_majorant_step (b c : ℂ) (μ P Q A d t ρ : ℝ) (s : Bool) (q : ℂ × ℂ)
    (hμ : 0 < μ) (hμ1 : μ < 1) (hP : 0 < P) (hQ : 0 < Q)
    (hA : 0 < A) (hd : 0 < d) (ht : 0 ≤ t)
    (hsmall : A * t ^ 2 ≤ 1 / 2) (hsep : 8 * P * t ^ 2 ≤ d)
    (hbudget : 4 * Q ^ 2 ≤ P * (1 - μ ^ 2))
    (habsorb : 16 * P * μ ^ 2 ≤ A * d * (1 - μ ^ 2))
    (hcm : d ≤ ‖c - b‖) (hcp : d ≤ ‖c + b‖)
    (hnext : d ≤ ‖(if s then 1 else -1) - c - b‖)
    (hfactor : μ * ‖fanSlopeTransfer b c‖ ≤ 1)
    (hρ : ρ ≤ 1) (hradius : 2 * Q * t < ρ)
    (hquad : ∀ w : ℂ, ‖w‖ < ρ → ‖fanDirectionFunction w - 1‖ ≤ 4 * ‖w‖ ^ 2)
    (hx : ‖q.1 - c‖ ≤ P * (μ * t) ^ 2 / (1 - A * (μ * t) ^ 2) ^ 2)
    (hw : ‖q.2‖ ≤ Q * (μ * t) / (1 - A * (μ * t) ^ 2)) :
    q ∈ fanPredecessorDomain b ∧
      ‖(fanPredecessor b s q).1 - ((if s then 1 else -1) - c)‖ ≤
        P * t ^ 2 / (1 - A * t ^ 2) ^ 2 ∧
      ‖(fanPredecessor b s q).2‖ ≤ Q * t / (1 - A * t ^ 2) ∧
      d / 2 ≤ ‖(fanPredecessor b s q).1 - b‖ := by
  first
    | (revert b c μ P Q A d t ρ s q hμ hμ1 hP hQ hA hd ht hsmall hsep hbudget habsorb hcm hcp hnext hfactor hρ hradius hquad hx hw; exact @_root_.P2M_Sol_514b15770cc943aba05916b6bf818d4f.solution)
    | (revert b c μ P Q A d t ρ s q hμ hμ1 hP hQ hA hd ht hsmall hsep hbudget habsorb hcm hcp hnext hfactor hρ hradius hquad hx hw; exact no_implicit_lambda% _root_.P2M_Sol_514b15770cc943aba05916b6bf818d4f.solution)
    | (revert b c μ P Q A d t ρ s q hμ hμ1 hP hQ hA hd ht hsmall hsep hbudget habsorb hcm hcp hnext hfactor hρ hradius hquad hx hw; exact _root_.P2M_Sol_514b15770cc943aba05916b6bf818d4f.solution)
    | (apply _root_.P2M_Sol_514b15770cc943aba05916b6bf818d4f.solution <;> assumption)
    | exact _root_.P2M_Sol_514b15770cc943aba05916b6bf818d4f.solution
    | (intros; apply _root_.P2M_Sol_514b15770cc943aba05916b6bf818d4f.solution <;> assumption)
