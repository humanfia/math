import Mathlib
import ChallengeDeps
import Submission.Obl.br3_weighted_graph_separation.Separation
set_option linter.unusedVariables false

/-!
# `Submission.br3_weighted_graph_separation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_weighted_graph_separation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_weighted_graph_separation/`
belong to this obligation.
-/

theorem Submission.br3_weighted_graph_separation : ∀ d s ε : ℝ, 0 < d → d ≤ 2 → 0 < s → s ≤ 1 → 0 < ε → ∃ η ρ₀ : ℝ, 0 < η ∧ 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (B : Finset ℕ) (ν a : ℕ → ℝ) (G : Finset (EuclideanSpace ℝ (Fin 2) × ℕ)), (∀ x ∈ X, 0 ≤ μ x ∧ |x 0| ≤ 1 ∧ |x 1| ≤ 1) → ∑ x ∈ X, μ x = 1 → (∀ b ∈ B, 0 ≤ ν b ∧ |a b| ≤ 1) → ∑ b ∈ B, ν b = 1 → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ∑ x ∈ X.filter (fun x => dist x z ≤ r), μ x ≤ ρ ^ (-η) * r ^ d) → (∀ t r : ℝ, ρ ≤ r → r ≤ 1 → ∑ b ∈ B.filter (fun b => |a b - t| ≤ r), ν b ≤ ρ ^ (-η) * r ^ s) → ρ ^ η ≤ ∑ p ∈ G.filter (fun p => p.1 ∈ X ∧ p.2 ∈ B), μ p.1 * ν p.2 → ∃ (P : Finset (EuclideanSpace ℝ (Fin 2))) (C : Finset ℕ), P ⊆ X ∧ C ⊆ B ∧ P.Nonempty ∧ C.Nonempty ∧ (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧ (∀ b ∈ C, ∀ b' ∈ C, b ≠ b' → ρ ≤ |a b - a b'|) ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-ε) * r ^ d * P.card) ∧ (∀ t r : ℝ, ρ ≤ r → r ≤ 1 → ((C.filter (fun b => |a b - t| ≤ r)).card : ℝ) ≤ ρ ^ (-ε) * r ^ s * C.card) ∧ ρ ^ ε * (P.card : ℝ) * C.card ≤ ((G.filter (fun p => p.1 ∈ P ∧ p.2 ∈ C)).card : ℝ) := by
  exact Submission.Obl.br3_weighted_graph_separation.weighted_graph_separation
