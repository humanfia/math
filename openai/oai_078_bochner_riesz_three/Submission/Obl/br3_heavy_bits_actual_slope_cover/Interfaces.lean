import Mathlib
import ChallengeDeps

namespace Submission.Obl.br3_heavy_bits_actual_slope_cover

/-- The closed statement of the B-only physical prefix preparation. -/
def HeavyPrefixes : Prop :=
  ∀ b β e : ℝ, 0 < b → b ≤ 1 → 0 < β → 0 < e → ∃ h : ℝ, 0 < h ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ r : ℕ, 0 < r → ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < min D 1 → ∀ n : ℕ, 1 ≤ δ*(2 : ℝ)^n → δ*(2 : ℝ)^n ≤ Q → ∀ B : Finset ℝ, B.Nonempty → (∀ x ∈ B, x ∈ Set.Icc (0 : ℝ) 1) → (∀ z t : ℝ, δ ≤ t → t ≤ 1 → ((B.filter (fun y => |y-z| ≤ t)).card : ℝ) ≤ δ^(-h)*t^b*B.card) → ∃ H : Finset ℕ, H ⊆ Finset.range (n/r) ∧ (∀ k ∈ H.biUnion (fun j => Finset.Ico (r*j) (r*(j+1))), (2 : ℝ)^(β*(r : ℝ))*((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r))*y⌋)).card : ℝ) ≤ ((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r+1))*y⌋)).card : ℝ)) ∧ (∀ k : ℕ, k ≤ n → (b-β)*k-e*n ≤ ((((H.biUnion (fun j => Finset.Ico (r*j) (r*(j+1)))).filter (fun t => 0 < t ∧ t ≤ k)).card) : ℝ))

/-- The closed statement of the C-only actual-partner preparation. -/
def DirectionPrefixes : Prop :=
  ∀ g e : ℝ, 0 < g → g ≤ 1 → 0 < e → ∃ η h : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < h ∧ ∀ Q : ℝ, 1 ≤ Q → ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < min D 1 → ∀ n : ℕ, 1 ≤ δ*(2 : ℝ)^n → δ*(2 : ℝ)^n ≤ Q → ∀ C : Finset ℝ, C.Nonempty → (∀ x ∈ C, x ∈ Set.Icc (0 : ℝ) 1) → (∀ z t : ℝ, δ ≤ t → t ≤ 1 → ((C.filter (fun y => |y-z| ≤ t)).card : ℝ) ≤ δ^(-h)*t^g*C.card) → ∃ c₀ ∈ C, ∃ P : Finset ℕ, P.Nonempty ∧ P ⊆ Finset.range n ∧ (∀ k : ℕ, k ≤ n → g*k-e*n ≤ ((P.filter (fun t => 0 < t ∧ t ≤ k)).card : ℝ)) ∧ (∀ p ∈ P, ∃ y ∈ C, η*(δ*(2 : ℝ)^n)/(2 : ℝ)^(p+1) ≤ |y-c₀| ∧ |y-c₀| ≤ (δ*(2 : ℝ)^n)/(2 : ℝ)^p)

end Submission.Obl.br3_heavy_bits_actual_slope_cover
