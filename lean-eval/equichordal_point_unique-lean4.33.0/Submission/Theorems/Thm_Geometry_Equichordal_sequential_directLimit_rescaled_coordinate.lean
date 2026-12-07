import Submission.P2M.Sol_94236edba8e54da79064ae84bdea27b2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.DirectedInverseSystem
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

open Set Topology Filter Metric
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.sequential_directLimit_rescaled_coordinate (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    [∀ n, ChartedSpace ℂ (X n)] [∀ n, IsManifold 𝓘(ℂ, ℂ) ω (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    [ChartedSpace ℂ (DirectLimit X f)] [IsManifold 𝓘(ℂ, ℂ) ω (DirectLimit X f)]
    (hj : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun x : X n => (⟦⟨n, x⟩⟧ : DirectLimit X f)))
    (μ : ℂ) (hμ : μ ≠ 0) (hμlt : ‖μ‖ < 1)
    (p : ∀ n, X n → ℂ)
    (hp : ∀ n, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (p n))
    (hstep : ∀ n x, p (n + 1) (f n (n + 1) (by omega) x) = μ * p n x)
    (hnonconst : ∀ n x, ¬ ∀ᶠ y in 𝓝 x, p n y = p n x)
    (r : ℝ) (hr : 0 < r) (hcover : ∀ n, ball (0 : ℂ) r ⊆ range (p n)) :
    ∃! Ψ : DirectLimit X f → ℂ,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Ψ ∧
      (∀ n (x : X n), Ψ ⟦⟨n, x⟩⟧ = (μ ^ n)⁻¹ * p n x) ∧
      Function.Surjective Ψ ∧ IsOpenMap Ψ ∧
      (∀ z : ℂ, IsDiscrete (Ψ ⁻¹' {z})) ∧
      (∀ x, ¬ ∀ᶠ y in 𝓝 x, Ψ y = Ψ x) := by
  first
    | (revert X f hf hj μ hμ hμlt p hp hstep hnonconst r hr hcover; exact @_root_.P2M_Sol_94236edba8e54da79064ae84bdea27b2.solution)
    | (revert X f hf hj μ hμ hμlt p hp hstep hnonconst r hr hcover; exact no_implicit_lambda% _root_.P2M_Sol_94236edba8e54da79064ae84bdea27b2.solution)
    | (revert X f hf hj μ hμ hμlt p hp hstep hnonconst r hr hcover; exact _root_.P2M_Sol_94236edba8e54da79064ae84bdea27b2.solution)
    | (apply _root_.P2M_Sol_94236edba8e54da79064ae84bdea27b2.solution <;> assumption)
    | exact _root_.P2M_Sol_94236edba8e54da79064ae84bdea27b2.solution
    | (intros; apply _root_.P2M_Sol_94236edba8e54da79064ae84bdea27b2.solution <;> assumption)
