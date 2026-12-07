import Submission.P2M.Sol_8f5b2307076d474b9f025f8c3a9b9ab1
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

open Topology Filter Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analytic_image_germ_exists_open_lift_in_chart {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f g : ℂ → M) (a b : ℂ) (c : OpenPartialHomeomorph M E)
    (hc : f a ∈ c.source) (hf : ContinuousAt f a) (hg : ContinuousAt g b)
    (hanf : AnalyticAt ℂ (c ∘ f) a) (hang : AnalyticAt ℂ (c ∘ g) b)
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
    | (revert M E f g a b c hc hf hg hanf hang hnon U V hU hV hginj hcenter himage; exact @_root_.P2M_Sol_8f5b2307076d474b9f025f8c3a9b9ab1.solution)
    | (revert M E f g a b c hc hf hg hanf hang hnon U V hU hV hginj hcenter himage; exact no_implicit_lambda% _root_.P2M_Sol_8f5b2307076d474b9f025f8c3a9b9ab1.solution)
    | (revert M E f g a b c hc hf hg hanf hang hnon U V hU hV hginj hcenter himage; exact _root_.P2M_Sol_8f5b2307076d474b9f025f8c3a9b9ab1.solution)
    | (apply _root_.P2M_Sol_8f5b2307076d474b9f025f8c3a9b9ab1.solution <;> assumption)
    | exact _root_.P2M_Sol_8f5b2307076d474b9f025f8c3a9b9ab1.solution
    | (intros; apply _root_.P2M_Sol_8f5b2307076d474b9f025f8c3a9b9ab1.solution <;> assumption)
