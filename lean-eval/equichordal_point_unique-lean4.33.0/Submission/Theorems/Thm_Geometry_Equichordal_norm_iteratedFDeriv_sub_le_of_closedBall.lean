import Submission.P2M.Sol_34d33c70ee034fb3968b6c5b90d4d0c8
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Topology Filter Metric Set

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.norm_iteratedFDeriv_sub_le_of_closedBall
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f g : E → F} {x : E} {R δ C : ℝ}
    (hδ : 0 < δ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall x R))
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall x R))
    (hC : ∀ w ∈ Metric.closedBall x R, ‖f w - g w‖ ≤ C)
    (hCnonneg : 0 ≤ C) (k : ℕ) (hk : (k : ℝ) * δ ≤ R) :
    ∀ y ∈ Metric.closedBall x (R - (k : ℝ) * δ),
      ‖iteratedFDeriv ℂ k f y - iteratedFDeriv ℂ k g y‖ ≤
        C / δ ^ k := by
  first
    | (revert E F f g x R δ C hδ hf hg hC hCnonneg k hk; exact @_root_.P2M_Sol_34d33c70ee034fb3968b6c5b90d4d0c8.solution)
    | (revert E F f g x R δ C hδ hf hg hC hCnonneg k hk; exact no_implicit_lambda% _root_.P2M_Sol_34d33c70ee034fb3968b6c5b90d4d0c8.solution)
    | (revert E F f g x R δ C hδ hf hg hC hCnonneg k hk; exact _root_.P2M_Sol_34d33c70ee034fb3968b6c5b90d4d0c8.solution)
    | (apply _root_.P2M_Sol_34d33c70ee034fb3968b6c5b90d4d0c8.solution <;> assumption)
    | exact _root_.P2M_Sol_34d33c70ee034fb3968b6c5b90d4d0c8.solution
    | (intros; apply _root_.P2M_Sol_34d33c70ee034fb3968b6c5b90d4d0c8.solution <;> assumption)
