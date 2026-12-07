import Submission.P2M.Sol_90ba9a72be34417ba98b80ea7ffe3573
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Order.Filter.Finite
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Topology Filter Set Function Metric
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_power_ends_compact_image_of_finite_branches {I J Y E : Type*} [Finite I] [Finite J]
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
    ∃ (F₀ F₁ : ℂ → Y) (i : I) (j : J),
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F₀ ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F₁ ∧
      EqOn F₀ f {0}ᶜ ∧ EqOn F₁ (fun z => f z⁻¹) {0}ᶜ ∧
      F₀ =ᶠ[𝓝 0] (fun z => g₀ i (z ^ d)) ∧
      F₁ =ᶠ[𝓝 0] (fun z => g₁ j (A * z ^ d)) ∧
      (∀ z ≠ 0, F₀ z = F₁ z⁻¹) ∧
      IsCompact (range F₀ ∪ range F₁) ∧
      closure (f '' ({0}ᶜ : Set ℂ)) = range F₀ ∪ range F₁ ∧
      range F₀ ∪ range F₁ = f '' ({0}ᶜ : Set ℂ) ∪ {F₀ 0, F₁ 0} := by
  first
    | (revert I J Y E f hf g₀ g₁ hg₀ hg₁ d hd A h₀ h₁; exact @_root_.P2M_Sol_90ba9a72be34417ba98b80ea7ffe3573.solution)
    | (revert I J Y E f hf g₀ g₁ hg₀ hg₁ d hd A h₀ h₁; exact no_implicit_lambda% _root_.P2M_Sol_90ba9a72be34417ba98b80ea7ffe3573.solution)
    | (revert I J Y E f hf g₀ g₁ hg₀ hg₁ d hd A h₀ h₁; exact _root_.P2M_Sol_90ba9a72be34417ba98b80ea7ffe3573.solution)
    | (apply _root_.P2M_Sol_90ba9a72be34417ba98b80ea7ffe3573.solution <;> assumption)
    | exact _root_.P2M_Sol_90ba9a72be34417ba98b80ea7ffe3573.solution
    | (intros; apply _root_.P2M_Sol_90ba9a72be34417ba98b80ea7ffe3573.solution <;> assumption)
