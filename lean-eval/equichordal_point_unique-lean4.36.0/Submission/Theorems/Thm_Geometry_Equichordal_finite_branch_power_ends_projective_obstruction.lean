import Submission.P2M.Sol_f034b34b92524b2bb4ef440000320a06
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Topology Filter Set Function
open scoped Manifold ContDiff

set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.finite_branch_power_ends_projective_obstruction {I J : Type*} [Finite I] [Finite J]
    (f : ℂ → CP2)
    (hf : ∀ a ≠ 0, ∃ V : ℂ → Fin 3 → ℂ, AnalyticAt ℂ V a ∧ V a ≠ 0 ∧
      ∀ᶠ z in 𝓝 a, ∃ hz : V z ≠ 0, f z = projectivizeVector 2 (V z) hz)
    (g₀ : I → ℂ → CP2) (g₁ : J → ℂ → CP2)
    (hg₀ : ∀ i, ∃ V : ℂ → Fin 3 → ℂ, AnalyticAt ℂ V 0 ∧ V 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, ∃ hz : V z ≠ 0, g₀ i z = projectivizeVector 2 (V z) hz)
    (hg₁ : ∀ j, ∃ V : ℂ → Fin 3 → ℂ, AnalyticAt ℂ V 0 ∧ V 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, ∃ hz : V z ≠ 0, g₁ j z = projectivizeVector 2 (V z) hz)
    (d : ℕ) (hd : 0 < d) (A c : ℂ) (μ b : ℝ)
    (hb : b ∈ Ioo 0 (1 / 2)) (hμeq : μ = (1 - 2 * b) / (1 + 2 * b))
    (hc : c ^ d = (μ : ℂ))
    (h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ i, f z = g₀ i (z ^ d))
    (h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ j, f z⁻¹ = g₁ j (A * z ^ d))
    (haff : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ∈ range affineToCP2)
    (hxne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), projectiveCoordinateRatio 2 0 2 (f z) ≠ (b : ℂ))
    (hyne : ∃ᶠ z in 𝓝[≠] (0 : ℂ), projectiveCoordinateRatio 2 1 2 (f z) ≠ 0)
    (hrel : ∀ᶠ z in 𝓝[≠] (0 : ℂ), CartesianProjectiveRelation (b : ℂ)
      (f z) (f (c * z))) : False := by
  first
    | (revert I J f hf g₀ g₁ hg₀ hg₁ d hd A c μ b hb hμeq hc h₀ h₁ haff hxne hyne hrel; exact @_root_.P2M_Sol_f034b34b92524b2bb4ef440000320a06.solution)
    | (revert I J f hf g₀ g₁ hg₀ hg₁ d hd A c μ b hb hμeq hc h₀ h₁ haff hxne hyne hrel; exact no_implicit_lambda% _root_.P2M_Sol_f034b34b92524b2bb4ef440000320a06.solution)
    | (revert I J f hf g₀ g₁ hg₀ hg₁ d hd A c μ b hb hμeq hc h₀ h₁ haff hxne hyne hrel; exact _root_.P2M_Sol_f034b34b92524b2bb4ef440000320a06.solution)
    | (apply _root_.P2M_Sol_f034b34b92524b2bb4ef440000320a06.solution <;> assumption)
    | exact _root_.P2M_Sol_f034b34b92524b2bb4ef440000320a06.solution
    | (intros; apply _root_.P2M_Sol_f034b34b92524b2bb4ef440000320a06.solution <;> assumption)
