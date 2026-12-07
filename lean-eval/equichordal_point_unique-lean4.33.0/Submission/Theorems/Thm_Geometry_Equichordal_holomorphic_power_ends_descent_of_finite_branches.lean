import Submission.P2M.Sol_32cfd771161e448b999baf550c417334
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Topology Filter Set Function
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_power_ends_descent_of_finite_branches {I J Y E : Type*} [Finite I] [Finite J]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y]
    (f : ℂ → Y)
    (hf : ∀ z ≠ 0, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f z)
    (g₀ : I → ℂ → Y) (g₁ : J → ℂ → Y)
    (hg₀ : ∀ i, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (g₀ i) 0)
    (hg₁ : ∀ j, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (g₁ j) 0)
    (d : ℕ) (hd : 0 < d) (A : ℂ)
    (h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ i, f z = g₀ i (z ^ d))
    (h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ j, f z⁻¹ = g₁ j (A * z ^ d)) :
    ∃ (G₀ G₁ : ℂ → Y) (i : I) (j : J),
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω G₀ ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω G₁ ∧
      (∀ z ≠ 0, G₀ (z ^ d) = f z) ∧
      (∀ z ≠ 0, G₁ (z ^ d) = f z⁻¹) ∧
      G₀ =ᶠ[𝓝 0] g₀ i ∧ G₁ =ᶠ[𝓝 0] (fun z => g₁ j (A * z)) ∧
      (∀ z ≠ 0, G₀ z = G₁ z⁻¹) ∧
      IsCompact (range G₀ ∪ range G₁) ∧
      closure (f '' ({0}ᶜ : Set ℂ)) = range G₀ ∪ range G₁ ∧
      range G₀ ∪ range G₁ = f '' ({0}ᶜ : Set ℂ) ∪ {G₀ 0, G₁ 0} := by
  first
    | (revert I J Y E f hf g₀ g₁ hg₀ hg₁ d hd A h₀ h₁; exact @_root_.P2M_Sol_32cfd771161e448b999baf550c417334.solution)
    | (revert I J Y E f hf g₀ g₁ hg₀ hg₁ d hd A h₀ h₁; exact no_implicit_lambda% _root_.P2M_Sol_32cfd771161e448b999baf550c417334.solution)
    | (revert I J Y E f hf g₀ g₁ hg₀ hg₁ d hd A h₀ h₁; exact _root_.P2M_Sol_32cfd771161e448b999baf550c417334.solution)
    | (apply _root_.P2M_Sol_32cfd771161e448b999baf550c417334.solution <;> assumption)
    | exact _root_.P2M_Sol_32cfd771161e448b999baf550c417334.solution
    | (intros; apply _root_.P2M_Sol_32cfd771161e448b999baf550c417334.solution <;> assumption)
