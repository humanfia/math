import Submission.P2M.Sol_c331a6a9f1cd4389a833199bdd34f2e4
import Submission.Definitions.Def_Geometry_Equichordal_ComplexScaling
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.ProperSpace

open Geometry.Equichordal Filter Topology Set Function Metric
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.scaling_quotient_uncountable_cluster_sequences {X Q : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace Q]
    (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (q : X → Q) (s u : X → ℂ) (hs0 : ∀ x, s x ≠ 0)
    (τ : Q → ComplexScalingQuotient μ hμ0.ne') (hτ : Continuous τ)
    (e : X ≃ₜ {v : Q × ℂˣ // τ v.1 = complexScalingProjection μ hμ0.ne' v.2})
    (he : ∀ x, (e x).val = (q x, Units.mk0 (s x) (hs0 x)))
    (g : Q → ℂ) (hprod : ∀ x, g (q x) = s x * u x)
    (F : ℝ → Q) (c : ℂ) (hc : Tendsto (g ∘ F) atTop (𝓝 c))
    (huncountable : ¬ {z | ClusterPt z (Filter.map (τ ∘ F) atTop)}.Countable)
    (R : ℝ) (hR : 0 < R) :
    ∃ K : Set ℂ, ¬ K.Countable ∧ IsCompact (closure K) ∧
      (∀ z ∈ closure K, μ * (R / 2) ≤ ‖z‖ ∧ ‖z‖ ≤ R / 2) ∧
      ∀ z ∈ K, ∃ (t : ℕ → ℝ) (L : ℕ → X),
        Tendsto t atTop atTop ∧
        (∀ᶠ n in atTop, q (L n) = F (t n)) ∧
        Tendsto (s ∘ L) atTop (𝓝 z) ∧
        Tendsto (u ∘ L) atTop (𝓝 (c / z)) := by
  first
    | (revert X Q μ hμ0 hμ1 q s u hs0 τ hτ e he g hprod F c hc huncountable R hR; exact @_root_.P2M_Sol_c331a6a9f1cd4389a833199bdd34f2e4.solution)
    | (revert X Q μ hμ0 hμ1 q s u hs0 τ hτ e he g hprod F c hc huncountable R hR; exact no_implicit_lambda% _root_.P2M_Sol_c331a6a9f1cd4389a833199bdd34f2e4.solution)
    | (revert X Q μ hμ0 hμ1 q s u hs0 τ hτ e he g hprod F c hc huncountable R hR; exact _root_.P2M_Sol_c331a6a9f1cd4389a833199bdd34f2e4.solution)
    | (apply _root_.P2M_Sol_c331a6a9f1cd4389a833199bdd34f2e4.solution <;> assumption)
    | exact _root_.P2M_Sol_c331a6a9f1cd4389a833199bdd34f2e4.solution
    | (intros; apply _root_.P2M_Sol_c331a6a9f1cd4389a833199bdd34f2e4.solution <;> assumption)
