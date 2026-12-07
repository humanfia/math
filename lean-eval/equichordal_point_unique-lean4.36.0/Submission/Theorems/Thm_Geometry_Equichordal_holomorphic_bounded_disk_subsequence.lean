import Submission.P2M.Sol_c7fa657a838a4c95b1349569c717a2fa
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.MetricSpace.ProperSpace

open Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_bounded_disk_subsequence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] (f : ℕ → ℂ → E) (R r M : ℝ)
    (_hr : 0 < r) (hrR : r < R)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 R))
    (hM : ∀ n, ∀ z ∈ ball (0 : ℂ) R, ‖f n z‖ ≤ M) :
    ∃ (σ : ℕ → ℕ) (g : ℂ → E), StrictMono σ ∧
      AnalyticOnNhd ℂ g (ball 0 r) ∧
      TendstoUniformlyOn (fun n => f (σ n)) g atTop (closedBall 0 r) := by
  first
    | (revert E f R r M _hr hrR hf hM; exact @_root_.P2M_Sol_c7fa657a838a4c95b1349569c717a2fa.solution)
    | (revert E f R r M _hr hrR hf hM; exact no_implicit_lambda% _root_.P2M_Sol_c7fa657a838a4c95b1349569c717a2fa.solution)
    | (revert E f R r M _hr hrR hf hM; exact _root_.P2M_Sol_c7fa657a838a4c95b1349569c717a2fa.solution)
    | (apply _root_.P2M_Sol_c7fa657a838a4c95b1349569c717a2fa.solution <;> assumption)
    | exact _root_.P2M_Sol_c7fa657a838a4c95b1349569c717a2fa.solution
    | (intros; apply _root_.P2M_Sol_c7fa657a838a4c95b1349569c717a2fa.solution <;> assumption)
