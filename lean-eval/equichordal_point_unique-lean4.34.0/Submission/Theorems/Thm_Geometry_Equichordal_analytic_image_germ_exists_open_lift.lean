import Submission.P2M.Sol_f2c007ed9e27452da59effb0c9a2bdb9
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analytic_image_germ_exists_open_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f g : ℂ → E) (a b : ℂ)
    (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g b)
    (hnon : ¬ ∀ᶠ z in 𝓝 a, f z = f a)
    (U V : Set ℂ) (hU : U ∈ 𝓝 a) (hV : V ∈ 𝓝 b)
    (hginj : InjOn g V) (hcenter : f a = g b)
    (himage : Filter.map f (𝓝 a) ≤ Filter.map g (𝓝 b)) :
    ∃ r > 0, ∃ h : ℂ → ℂ,
      ball a r ⊆ U ∧ h a = b ∧ AnalyticOnNhd ℂ h (ball a r) ∧
      MapsTo h (ball a r) V ∧
      (∀ z ∈ ball a r, g (h z) = f z) ∧
      (∀ z ∈ ball a r, Filter.map h (𝓝 z) = 𝓝 (h z)) ∧
      (∀ z ∈ ball a r, Filter.map f (𝓝 z) = Filter.map g (𝓝 (h z))) ∧
      ∀ k : ℂ → ℂ, k a = b → ContinuousAt k a →
        (g ∘ k =ᶠ[𝓝 a] f) → k =ᶠ[𝓝 a] h := by
  first
    | (revert E f g a b hf hg hnon U V hU hV hginj hcenter himage; exact @_root_.P2M_Sol_f2c007ed9e27452da59effb0c9a2bdb9.solution)
    | (revert E f g a b hf hg hnon U V hU hV hginj hcenter himage; exact no_implicit_lambda% _root_.P2M_Sol_f2c007ed9e27452da59effb0c9a2bdb9.solution)
    | (revert E f g a b hf hg hnon U V hU hV hginj hcenter himage; exact _root_.P2M_Sol_f2c007ed9e27452da59effb0c9a2bdb9.solution)
    | (apply _root_.P2M_Sol_f2c007ed9e27452da59effb0c9a2bdb9.solution <;> assumption)
    | exact _root_.P2M_Sol_f2c007ed9e27452da59effb0c9a2bdb9.solution
    | (intros; apply _root_.P2M_Sol_f2c007ed9e27452da59effb0c9a2bdb9.solution <;> assumption)
