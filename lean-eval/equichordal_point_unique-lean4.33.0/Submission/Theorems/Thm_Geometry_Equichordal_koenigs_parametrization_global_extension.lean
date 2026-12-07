import Submission.P2M.Sol_e056c8be7489413190a50ac496e8f3a0
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.ContinuousOn
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Tactic

open Topology Filter Metric Set Function
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.koenigs_parametrization_global_extension
    {X 𝕜 : Type*} [TopologicalSpace X] [NormedField 𝕜]
    (f : X ≃ₜ X) (φ : 𝕜 → X) (r : ℝ) (hr : 0 < r)
    (hφ : ContinuousOn φ (ball 0 r)) (hφinj : InjOn φ (ball 0 r))
    (μ : 𝕜) (hμ : μ ≠ 0) (hμnorm : ‖μ‖ < 1)
    (hscale : ∀ z ∈ ball (0 : 𝕜) r, φ (μ * z) = f (φ z)) :
    ∃ Φ : 𝕜 → X,
      Continuous Φ ∧ Injective Φ ∧ EqOn Φ φ (ball 0 r) ∧
      (∀ z, Φ (μ * z) = f (Φ z)) ∧
      (∀ z n, μ ^ n * z ∈ ball (0 : 𝕜) r →
        Φ z = (f.symm^[n]) (φ (μ ^ n * z))) ∧
      range Φ = {x | ∃ n : ℕ, (f^[n]) x ∈ φ '' ball (0 : 𝕜) r} ∧
      (∀ Ψ : 𝕜 → X, EqOn Ψ φ (ball 0 r) →
        (∀ z, Ψ (μ * z) = f (Ψ z)) → Ψ = Φ) := by
  first
    | (revert X 𝕜 f φ r hr hφ hφinj μ hμ hμnorm hscale; exact @_root_.P2M_Sol_e056c8be7489413190a50ac496e8f3a0.solution)
    | (revert X 𝕜 f φ r hr hφ hφinj μ hμ hμnorm hscale; exact no_implicit_lambda% _root_.P2M_Sol_e056c8be7489413190a50ac496e8f3a0.solution)
    | (revert X 𝕜 f φ r hr hφ hφinj μ hμ hμnorm hscale; exact _root_.P2M_Sol_e056c8be7489413190a50ac496e8f3a0.solution)
    | (apply _root_.P2M_Sol_e056c8be7489413190a50ac496e8f3a0.solution <;> assumption)
    | exact _root_.P2M_Sol_e056c8be7489413190a50ac496e8f3a0.solution
    | (intros; apply _root_.P2M_Sol_e056c8be7489413190a50ac496e8f3a0.solution <;> assumption)
