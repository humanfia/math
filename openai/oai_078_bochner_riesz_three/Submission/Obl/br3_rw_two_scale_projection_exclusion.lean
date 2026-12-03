import Mathlib
import ChallengeDeps
import Submission.Obl.br3_rw_two_scale_projection_exclusion.Main
set_option linter.unusedVariables false

/-!
# `Submission.br3_rw_two_scale_projection_exclusion`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_rw_two_scale_projection_exclusion`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_rw_two_scale_projection_exclusion/`
belong to this obligation.
-/

theorem Submission.br3_rw_two_scale_projection_exclusion : (∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 → ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ (A : Finset ℝ) (B C : Finset ℕ) (v w ν ω : ℕ → ℝ), A.Nonempty → (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|) → (A.card : ℝ) ≤ δ ^ (-a) → (∀ j ∈ B, 0 ≤ ν j ∧ v j ∈ Set.Icc (0 : ℝ) 1) → (∀ k ∈ C, 0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1) → (∑ j ∈ B, ν j) = 1 → (∑ k ∈ C, ω k) = 1 → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ∑ j ∈ B.filter (fun j => |v j-z| ≤ r), ν j ≤ δ ^ (-h) * r ^ b) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ∑ k ∈ C.filter (fun k => |w k-z| ≤ r), ω k ≤ δ ^ (-h) * r ^ g) → ∃ k ∈ C, 0 < ω k ∧ ∀ H : Finset (ℝ × ℕ), H ⊆ A.product B → δ ^ e * A.card ≤ ∑ p ∈ H, ν p.2 → δ ^ (-e) * A.card ≤ ((H.image (fun p => ⌊(p.1 + w k*v p.2)/δ⌋)).card : ℝ)) → (∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a-b < g → g ≤ 1 → ∃ h : ℝ, 0 < h ∧ ∀ ζ : ℝ, 0 < ζ → ∃ ε D : ℝ, 0 < ε ∧ 1000*ε ≤ ζ ∧ ε ≤ h ∧ 0 < D ∧ ∀ r : ℝ, 0 < r → r < D → r < 1 → ∀ δ : ℝ, δ = r*r → ∀ (X : Finset (EuclideanSpace ℝ (Fin 2))) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (C : Finset ℕ) (w ω : ℕ → ℝ) (F : ℕ → Finset (EuclideanSpace ℝ (Fin 2))), (∀ x ∈ X, 0 ≤ μ x ∧ x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1) → (∑ x ∈ X, μ x) = 1 → (∀ k ∈ C, 0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1 ∧ F k ⊆ X) → (∑ k ∈ C, ω k) = 1 → δ ^ ε ≤ ∑ k ∈ C, ω k * (∑ x ∈ F k, μ x) → (∀ k ∈ C, 0 < ω k → ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q ⊆ F k → δ ^ ζ ≤ ∑ x ∈ Q, μ x → r ^ (-a+h) ≤ ((Q.image (fun x => ⌊(x 1-w k*x 0)/r⌋)).card : ℝ)) → (∀ k ∈ C, 0 < ω k → ∀ i : Fin 2 → ℤ, 0 < ∑ x ∈ X.filter (fun x => (fun j : Fin 2 => ⌊x j/r⌋) = i), μ x → ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), Q ⊆ (F k).filter (fun x => (fun j : Fin 2 => ⌊x j/r⌋) = i) → δ ^ ζ * (∑ x ∈ X.filter (fun x => (fun j : Fin 2 => ⌊x j/r⌋) = i), μ x) ≤ ∑ x ∈ Q, μ x → r ^ (-a+h) ≤ ((Q.image (fun x => ⌊(x 1-w k*x 0)/δ⌋)).card : ℝ)) → (∀ k ∈ C, 0 < ω k → (((F k).image (fun x => ⌊(x 1-w k*x 0)/δ⌋)).card : ℝ) ≤ δ ^ (-a-ε)) → (∀ k ∈ C, 0 < ω k → ∀ (i : ℤ) (z R : ℝ), r ≤ R → R ≤ 1 → ∑ x ∈ (F k).filter (fun x => ⌊(x 1-w k*x 0)/r⌋ = i ∧ |x 0-z| ≤ R), μ x ≤ δ ^ (-h) * R ^ b * (∑ x ∈ (F k).filter (fun x => ⌊(x 1-w k*x 0)/r⌋ = i), μ x)) → (∀ (i : ℤ) (z R : ℝ), δ ≤ R → R ≤ r → ∑ k ∈ C.filter (fun k => ⌊w k/r⌋ = i ∧ |w k-z| ≤ R), ω k ≤ δ ^ (-h) * (R/r) ^ g * (∑ k ∈ C.filter (fun k => ⌊w k/r⌋ = i), ω k)) → False) :=
  fun hWABC => Submission.Obl.br3_rw_two_scale_projection_exclusion.two_scale_exclusion hWABC
