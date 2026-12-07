import Submission.Lib.BR3RateModel
import Submission.Lib.BR3RateClosure

/-!
The finite grouped block-law interface of o211. This is a direct packaging
of the frozen hypotheses, with no strengthened assumptions.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

/-- One finite witness to the block-law hypothesis. -/
structure GroupedBlockLaw {n : ℕ} (r : Fin 4 → Fin n) (A : Fin n → ℝ)
    (s σ ρ κ : ℝ) where
  N : ℕ
  M : ℕ
  π : Fin N → Fin M → ℝ
  y : Fin N → Fin 4 → ℝ
  g : Fin M → ℝ
  e : Fin M → ℝ
  ν : Fin M → ℝ
  o : Fin N → Fin M → Fin 4 → ℝ
  pair : ∀ a k, 0 ≤ π a k ∧ π a k ≤ ρ ^ (-κ) * (∑ k', π a k') * ν k
  total : ∑ a, ∑ k, π a k = 1
  marginal : ∀ k, ν k = ∑ a, π a k
  data_bound : ∀ a j, |y a j| ≤ 1 / 4
  parameter_bound : ∀ k, |g k| ≤ 1 / 4 ∧ |e k| ≤ 1 / 4
  shear : ∀ a k, o a k =
    ![y a 0, y a 1 + g k * y a 0, y a 2 + e k * y a 0,
      y a 3 + g k * y a 2 + e k * y a 1 + g k * e k * y a 0]
  coordinate : ∀ k, 0 < ν k →
    (∀ t : Fin 4 → ℤ,
      (∑ a ∈ univ.filter (fun a => ∀ j, ⌊o a k j / ρ⌋ = t j), π a k) *
        ν k ^ (n - 1) ≤ ρ ^ (-κ) *
          ∏ i, ∑ a ∈ univ.filter (fun a => ∀ j, r j = i → ⌊o a k j / ρ⌋ = t j), π a k) ∧
    ∀ i ℓ, ρ ≤ ℓ →
      (∀ t : Fin 4 → ℝ,
        ∑ a ∈ univ.filter (fun a => ∀ j, r j = i → |o a k j - t j| ≤ ℓ), π a k ≤
          ρ ^ (-κ) * ℓ ^ A i * ν k) ∧
      (ℓ ≤ 1 →
        (((univ.filter (fun a => 0 < π a k)).image
          (fun a j => if r j = i then ⌊o a k j / ℓ⌋ else 0)).card : ℝ) ≤
          ρ ^ (-κ) * ℓ ^ (-A i))
  parameter_caps : ∀ t ℓ, ρ ≤ ℓ →
    (∑ k ∈ univ.filter (fun k => |g k - t| ≤ ℓ), ν k ≤ ρ ^ (-κ) * ℓ ^ s) ∧
    (∑ k ∈ univ.filter (fun k => |e k - t| ≤ ℓ), ν k ≤ ρ ^ (-κ) * ℓ ^ σ)
  joint_child : r 1 = r 2 → ∀ k (b₀ b₁ : ℕ), b₀ ≤ b₁ → ρ * 2 ^ b₁ ≤ 1 →
    ∑ k' ∈ univ.filter (fun k' =>
      ⌊g k' * 2 ^ b₁⌋ = ⌊g k * 2 ^ b₁⌋ ∧ ⌊e k' * 2 ^ b₁⌋ = ⌊e k * 2 ^ b₁⌋), ν k' ≤
      ρ ^ (-κ) * 2 ^ (s * (b₀ - b₁ : ℝ)) *
        ∑ k' ∈ univ.filter (fun k' =>
          ⌊g k' * 2 ^ b₀⌋ = ⌊g k * 2 ^ b₀⌋ ∧ ⌊e k' * 2 ^ b₀⌋ = ⌊e k * 2 ^ b₀⌋), ν k'

/-- The witnesses exist with every positive loss at arbitrarily small scales. -/
def BlockLawFamily {n : ℕ} (r : Fin 4 → Fin n) (A : Fin n → ℝ) (s σ : ℝ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ ρ₁ : ℝ, 0 < ρ₁ →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₁ ∧ Nonempty (GroupedBlockLaw r A s σ ρ κ)

/-- The conjunction in the frozen conclusion, with the clock length substituted. -/
def FrozenRules (m s x z B F : ℝ) : Prop :=
  (0 < x → z < 1 → 1 + s ≤ F - (1 + m) / 2 * B) ∧
  (0 < x → 1 + s ≤ F + (1 + m) * (1 - z)) ∧
  (z < 1 → 1 + s ≤ F - (1 + m) * B + (1 + m) * x) ∧
  (0 < x → z < 1 → ∀ t : ℝ, 0 ≤ t → t ≤ (1 + m) / 2 →
    1 + s ≤ F - t * B + ((1 + m) - t) * (1 - z))

end Submission.Obl.br3_affine_block_law_closure_rules
