import Submission.P2M.Sol_100cbca678a24af5aff021cf579c0b40
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Separation.Hausdorff

open Set Filter Topology Metric
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.analyticAt_common_image_factorization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f g : ℂ → E) (x y : ℂ) (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g y)
    (hfn : ¬ ∀ᶠ z in 𝓝 x, f z = f x) (hgn : ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (hxy : f x = g y) (himage : Filter.map f (𝓝 x) = Filter.map g (𝓝 y))
    (U₀ V₀ : Set ℂ) (hU₀ : U₀ ∈ 𝓝 x) (hV₀ : V₀ ∈ 𝓝 y) :
    ∃ (r : ℝ) (ψ : ℂ → E) (u v : ℂ → ℂ) (U V : Set ℂ),
      0 < r ∧ AnalyticOnNhd ℂ ψ (closedBall 0 r) ∧
      Topology.IsClosedEmbedding (fun z : closedBall (0 : ℂ) r => ψ z) ∧
      ψ 0 = f x ∧ Filter.map ψ (𝓝 0) = Filter.map f (𝓝 x) ∧
      IsOpen U ∧ x ∈ U ∧ U ⊆ U₀ ∧ IsOpen V ∧ y ∈ V ∧ V ⊆ V₀ ∧
      u x = 0 ∧ v y = 0 ∧ AnalyticOnNhd ℂ u U ∧ AnalyticOnNhd ℂ v V ∧
      MapsTo u U (ball 0 r) ∧ MapsTo v V (ball 0 r) ∧
      (∀ z ∈ U, ψ (u z) = f z) ∧ (∀ z ∈ V, ψ (v z) = g z) ∧
      (∀ z ∈ U, ∀ w ∈ V, f z = g w ↔ u z = v w) ∧
      (¬ ∀ᶠ z in 𝓝 x, u z = u x) ∧ (¬ ∀ᶠ z in 𝓝 y, v z = v y) ∧
      (∀ k : ℂ → ℂ, k x = 0 → ContinuousAt k x →
        (ψ ∘ k =ᶠ[𝓝 x] f) → k =ᶠ[𝓝 x] u) ∧
      (∀ k : ℂ → ℂ, k y = 0 → ContinuousAt k y →
        (ψ ∘ k =ᶠ[𝓝 y] g) → k =ᶠ[𝓝 y] v) := by
  first
    | (revert E f g x y hf hg hfn hgn hxy himage U₀ V₀ hU₀ hV₀; exact @_root_.P2M_Sol_100cbca678a24af5aff021cf579c0b40.solution)
    | (revert E f g x y hf hg hfn hgn hxy himage U₀ V₀ hU₀ hV₀; exact no_implicit_lambda% _root_.P2M_Sol_100cbca678a24af5aff021cf579c0b40.solution)
    | (revert E f g x y hf hg hfn hgn hxy himage U₀ V₀ hU₀ hV₀; exact _root_.P2M_Sol_100cbca678a24af5aff021cf579c0b40.solution)
    | (apply _root_.P2M_Sol_100cbca678a24af5aff021cf579c0b40.solution <;> assumption)
    | exact _root_.P2M_Sol_100cbca678a24af5aff021cf579c0b40.solution
    | (intros; apply _root_.P2M_Sol_100cbca678a24af5aff021cf579c0b40.solution <;> assumption)
