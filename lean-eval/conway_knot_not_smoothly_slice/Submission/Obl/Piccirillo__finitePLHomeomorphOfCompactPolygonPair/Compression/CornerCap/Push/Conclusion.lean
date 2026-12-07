-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/Conclusion.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.Construction

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section



-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.hs_corner_boundary_disk_relative_neat_pushin, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin.lean:14-17, lib 73afa41051ce.
theorem conclusion : ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] (q : Y → EuclideanSpace ℝ (Fin 3)) (ρ : (EuclideanSpace ℝ (Fin 3)) → ℝ) (ε : ℝ) (ψ : Y → ℝ) (g : ContinuousMap ↥(Metric.closedBall (0 : ℂ) 1) Y), IsLocalHomeomorph q → ContDiff ℝ (↑(⊤ : ENat)) ρ → (∀ x : EuclideanSpace ℝ (Fin 3), ρ x = 0 → fderiv ℝ ρ x ≠ 0) → (ε = 1 ∨ ε = -1) → (∀ e : OpenPartialHomeomorph (Y) (EuclideanSpace ℝ (Fin 3)), (∀ y : Y, e y = q y) → ContDiffOn ℝ (↑(⊤ : ENat)) (ψ ∘ e.symm) e.target) → (∀ e : OpenPartialHomeomorph (Y) (EuclideanSpace ℝ (Fin 3)), (∀ y : Y, e y = q y) → ∀ x ∈ e.target, ψ (e.symm x) = 0 → fderiv ℝ (ψ ∘ e.symm) x ≠ 0 ∧ (ρ x = 0 → ∀ c : ℝ, fderiv ℝ (ψ ∘ e.symm) x ≠ c • fderiv ℝ ρ x)) → IsCompact {y : Y | ψ y ≤ 0 ∧ ε * ρ (q y) ≤ 0} → Function.Injective g → (∀ z : ↥(Metric.closedBall (0 : ℂ) 1), g z ∈ {y : Y | ψ y ≤ 0 ∧ ε * ρ (q y) ≤ 0 ∧ (ψ y = 0 ∨ ρ (q y) = 0)}) → (∀ z : ↥(Metric.closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → ψ (g z) = 0 ∧ ρ (q (g z)) = 0) → ∃ d : ContinuousMap ↥(Metric.closedBall (0 : ℂ) 1) Y, Function.Injective d ∧ (∀ z : ↥(Metric.closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → d z = g z) ∧ (∀ z : ↥(Metric.closedBall (0 : ℂ) 1), ρ (q (d z)) = 0 ↔ ‖(z : ℂ)‖ = 1) ∧ (∀ z : ↥(Metric.closedBall (0 : ℂ) 1), ∃ (O : Set Y) (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ)), IsOpen O ∧ d z ∈ O ∧ Set.InjOn q O ∧ q '' O = φ.source ∧ ContDiffOn ℝ (↑(⊤ : ENat)) φ φ.source ∧ ContDiffOn ℝ (↑(⊤ : ENat)) φ.symm φ.target ∧ (‖(z : ℂ)‖ < 1 → ∀ x ∈ O, (x ∈ Set.range d ↔ (φ (q x)).2 = 0)) ∧ (‖(z : ℂ)‖ = 1 → ∀ x ∈ O, (x ∈ Set.range d ↔ (φ (q x)).2 = 0 ∧ (φ (q x)).1.re ≤ 0) ∧ (ρ (q x) = 0 ↔ (φ (q x)).1.re = 0))) := by
  intro Y _ _ q ρ ε ψ g hq hρ hρreg hε hψ hreg hV hg hB hK
  exact Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.exists_sheet_neat_disk
    q ρ ε ψ g hq hρ hρreg hε hψ hreg hV hg hB hK

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
