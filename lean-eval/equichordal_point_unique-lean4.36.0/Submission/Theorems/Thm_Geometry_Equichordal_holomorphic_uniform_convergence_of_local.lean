import Submission.P2M.Sol_2ecf42edb9764549a232040194d9ad11
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.MetricSpace.ProperSpace

open Metric Set Filter Topology
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_uniform_convergence_of_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] (f : ℕ → ℂ → E) (g : ℂ → E) (R r s M : ℝ)
    (hr : 0 < r) (hrR : r < R) (hs : 0 < s)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 R))
    (hg : AnalyticOnNhd ℂ g (ball 0 R))
    (hM : ∀ n, ∀ z ∈ ball (0 : ℂ) R, ‖f n z‖ ≤ M)
    (hlocal : TendstoUniformlyOn f g atTop (ball 0 s)) :
    TendstoUniformlyOn f g atTop (closedBall 0 r) := by
  first
    | (revert E f g R r s M hr hrR hs hf hg hM hlocal; exact @_root_.P2M_Sol_2ecf42edb9764549a232040194d9ad11.solution)
    | (revert E f g R r s M hr hrR hs hf hg hM hlocal; exact no_implicit_lambda% _root_.P2M_Sol_2ecf42edb9764549a232040194d9ad11.solution)
    | (revert E f g R r s M hr hrR hs hf hg hM hlocal; exact _root_.P2M_Sol_2ecf42edb9764549a232040194d9ad11.solution)
    | (apply _root_.P2M_Sol_2ecf42edb9764549a232040194d9ad11.solution <;> assumption)
    | exact _root_.P2M_Sol_2ecf42edb9764549a232040194d9ad11.solution
    | (intros; apply _root_.P2M_Sol_2ecf42edb9764549a232040194d9ad11.solution <;> assumption)
