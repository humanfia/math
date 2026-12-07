import Submission.P2M.Sol_c473f9f1d59e41b885ad02719dddd73b
import Mathlib.Analysis.SpecificLimits.Basic

open Topology Filter Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.reciprocal_scaling_separation_bound (μ δ a b : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsep : ∀ n : ℤ, δ ≤ max (μ ^ n * a) (μ ^ (-n) * b)) :
    0 < a ∧ 0 < b ∧ μ * δ ^ 2 ≤ a * b := by
  first
    | (revert μ δ a b hμ0 hμ1 hδ ha hb hsep; exact @_root_.P2M_Sol_c473f9f1d59e41b885ad02719dddd73b.solution)
    | (revert μ δ a b hμ0 hμ1 hδ ha hb hsep; exact no_implicit_lambda% _root_.P2M_Sol_c473f9f1d59e41b885ad02719dddd73b.solution)
    | (revert μ δ a b hμ0 hμ1 hδ ha hb hsep; exact _root_.P2M_Sol_c473f9f1d59e41b885ad02719dddd73b.solution)
    | (apply _root_.P2M_Sol_c473f9f1d59e41b885ad02719dddd73b.solution <;> assumption)
    | exact _root_.P2M_Sol_c473f9f1d59e41b885ad02719dddd73b.solution
    | (intros; apply _root_.P2M_Sol_c473f9f1d59e41b885ad02719dddd73b.solution <;> assumption)
