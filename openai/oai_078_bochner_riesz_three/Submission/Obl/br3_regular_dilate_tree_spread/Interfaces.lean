import Mathlib
import ChallengeDeps

namespace Submission.Obl.br3_regular_dilate_tree_spread

/-- The independent scale-covering input, spelled out for the child provers. -/
def ScaleCoverInput : Prop :=
  ∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a-b < g → g ≤ 1 → ∃ β ε η h : ℝ, 0 < β ∧ 0 < ε ∧ 0 < η ∧ η ≤ 1 ∧ 0 < h ∧ ∃ K R : ℕ, 0 < K ∧ 0 < R ∧ ∀ r : ℕ, R ≤ r → ∀ m : ℕ, 0 < m → ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < min D 1 → ∀ B C : Finset ℝ, B.Nonempty → C.Nonempty → (∀ U ∈ ({B, C} : Finset (Finset ℝ)), (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|)) → (∀ z t : ℝ, δ ≤ t → t ≤ 1 → ((B.filter (fun y => |y-z| ≤ t)).card : ℝ) ≤ δ^(-h)*t^b*B.card) → (∀ z t : ℝ, δ ≤ t → t ≤ 1 → ((C.filter (fun y => |y-z| ≤ t)).card : ℝ) ≤ δ^(-h)*t^g*C.card) → ∃ c₀ ∈ C, ∃ c : Fin K → ℝ, (∀ i, c i ∈ C) ∧ ∀ l : ℕ, 10*((K : ℝ)+1) ≤ δ*(2 : ℝ)^(m*l) → δ*(2 : ℝ)^(m*(l-1)) < 10*((K : ℝ)+1) → ∃ (W : Finset ℕ) (p : Fin K → ℕ), W ⊆ Finset.range (m*l) ∧ (∀ k ∈ W, (2 : ℝ)^(β*(r : ℝ)) * ((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r))*y⌋)).card : ℝ) ≤ ((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r+1))*y⌋)).card : ℝ)) ∧ (∀ i, η*(δ*(2 : ℝ)^(m*l))/(2 : ℝ)^(p i+1) ≤ |c i-c₀| ∧ |c i-c₀| ≤ (δ*(2 : ℝ)^(m*l))/(2 : ℝ)^(p i)) ∧ (a+ε)*(m*l) < ((Finset.univ.biUnion (fun i : Fin K => (W.image (fun k => k+p i)) ∩ Finset.range (m*l))).card : ℝ)

/-- The independent spatial-capture input, including its depth threshold. -/
def AffineCaptureInput : Prop :=
  ∀ β η e : ℝ, 0 < β → 0 < η → η ≤ 1 → 0 < e → ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ r : ℕ, 0 < r → ∃ m₀ : ℕ, ∀ m : ℕ, 0 < m → m₀ ≤ m → ∃ l₀ : ℕ, 0 < l₀ ∧ ∀ σ : ℝ, 0 < σ → σ ≤ τ → ∀ l : ℕ, l₀ ≤ l → ∀ δ : ℝ, 0 < δ → ∀ B : Finset ℝ, B.Nonempty → (∀ x ∈ B, x ∈ Set.Icc (0 : ℝ) 1) → (∀ k : ℕ, ∀ x ∈ B, ∀ y ∈ B, (B.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*x⌋)).card = (B.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*y⌋)).card) → ∀ W : Finset ℕ, W ⊆ Finset.range (m*l) → (∀ k ∈ W, (2 : ℝ)^(β*(r : ℝ)) * ((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r))*y⌋)).card : ℝ) ≤ ((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r+1))*y⌋)).card : ℝ)) → ∀ (p : ℕ) (μ : ℝ), η*(δ*(2 : ℝ)^(m*l))/(2 : ℝ)^(p+1) ≤ |μ| → |μ| ≤ (δ*(2 : ℝ)^(m*l))/(2 : ℝ)^p → ∀ (T : Finset ℤ) (s : ℤ) (J : Finset ℕ), J ⊆ Finset.range l → (∀ j ∈ Finset.range l, j ∉ J → ∀ z : ℤ, (((T.filter (fun y => (y+s) / (2 : ℤ) ^ (m*(l-j)) = z)).image (fun y => (y+s) / (2 : ℤ) ^ (m*(l-(j+1))))).card : ℝ) ≤ (2 : ℝ) ^ (σ*m)) → ∀ t : ℤ, (2 : ℝ)^(-σ*(m*l))*B.card ≤ ((B.filter (fun y => ⌊μ*y/δ⌋+t ∈ T)).card : ℝ) → ((((W.image (fun k => k+p)) ∩ Finset.range (m*l)) \ (J.biUnion (fun j => Finset.Ico (m*j) (m*(j+1))))).card : ℝ) ≤ e*(m*l)

end Submission.Obl.br3_regular_dilate_tree_spread
