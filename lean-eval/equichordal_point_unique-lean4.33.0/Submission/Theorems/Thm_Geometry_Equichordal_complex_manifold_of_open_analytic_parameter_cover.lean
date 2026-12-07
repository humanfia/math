import Submission.P2M.Sol_db1ca60d12cd4ca8807e300968ed125f
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

open Topology TopologicalSpace Filter Set
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complex_manifold_of_open_analytic_parameter_cover {I M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (U : I → Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : I → ℂ → M)
    (hopen : ∀ i z, z ∈ U i → Filter.map (f i) (𝓝 z) = 𝓝 (f i z))
    (hcover : ∀ p : M, ∃ i z, z ∈ U i ∧ f i z = p)
    (k : M → M → E)
    (hkinj : ∀ p : M, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ InjOn (k p) W)
    (han : ∀ i z, z ∈ U i → AnalyticAt ℂ ((k (f i z)) ∘ f i) z)
    (hnon : ∀ i z, z ∈ U i → ¬ ∀ᶠ w in 𝓝 z, k (f i z) (f i w) = k (f i z) (f i z)) :
    ∃ a : ChartedSpace ℂ M,
      (letI := a; IsManifold 𝓘(ℂ, ℂ) ω M ∧
        (∀ p : M, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (k p) p) ∧
        ∀ i, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f i) (U i)) := by
  first
    | (revert I M E U hU f hopen hcover k hkinj han hnon; exact @_root_.P2M_Sol_db1ca60d12cd4ca8807e300968ed125f.solution)
    | (revert I M E U hU f hopen hcover k hkinj han hnon; exact no_implicit_lambda% _root_.P2M_Sol_db1ca60d12cd4ca8807e300968ed125f.solution)
    | (revert I M E U hU f hopen hcover k hkinj han hnon; exact _root_.P2M_Sol_db1ca60d12cd4ca8807e300968ed125f.solution)
    | (apply _root_.P2M_Sol_db1ca60d12cd4ca8807e300968ed125f.solution <;> assumption)
    | exact _root_.P2M_Sol_db1ca60d12cd4ca8807e300968ed125f.solution
    | (intros; apply _root_.P2M_Sol_db1ca60d12cd4ca8807e300968ed125f.solution <;> assumption)
