import Submission.P2M.Sol_d7b82b787b7d46f4aa576ba2dac0671b
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_exists_open_primitive_factorization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : ℂ → E) (a : ℂ) (hf : AnalyticAt ℂ f a)
    (hnon : ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    ∃ r > 0, ∃ ψ : ℂ → E, ∃ h : ℂ → ℂ, ∃ U : Set ℂ,
      IsOpen U ∧ a ∈ U ∧
      AnalyticOnNhd ℂ ψ (closedBall 0 r) ∧ InjOn ψ (closedBall 0 r) ∧
      ψ 0 = f a ∧ h a = 0 ∧ AnalyticOnNhd ℂ h U ∧ MapsTo h U (ball 0 r) ∧
      (∀ z ∈ U, f z = ψ (h z)) ∧
      (∀ z ∈ U, Filter.map h (𝓝 z) = 𝓝 (h z)) ∧
      (∀ z ∈ U, Filter.map f (𝓝 z) = Filter.map ψ (𝓝 (h z))) := by
  first
    | (revert E f a hf hnon; exact @_root_.P2M_Sol_d7b82b787b7d46f4aa576ba2dac0671b.solution)
    | (revert E f a hf hnon; exact no_implicit_lambda% _root_.P2M_Sol_d7b82b787b7d46f4aa576ba2dac0671b.solution)
    | (revert E f a hf hnon; exact _root_.P2M_Sol_d7b82b787b7d46f4aa576ba2dac0671b.solution)
    | (apply _root_.P2M_Sol_d7b82b787b7d46f4aa576ba2dac0671b.solution <;> assumption)
    | exact _root_.P2M_Sol_d7b82b787b7d46f4aa576ba2dac0671b.solution
    | (intros; apply _root_.P2M_Sol_d7b82b787b7d46f4aa576ba2dac0671b.solution <;> assumption)
