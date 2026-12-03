import Mathlib
import ChallengeDeps
import Submission.Obl.br3_weighted_abc_projection.Assembly
import Submission.Obl.br3_weighted_abc_projection.CumulativeSelect
set_option linter.unusedVariables false

/-!
# `Submission.br3_weighted_abc_projection`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.br3_weighted_abc_projection`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/br3_weighted_abc_projection/`
belong to this obligation.
-/

theorem Submission.br3_weighted_abc_projection : (∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 → ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ A B C : Finset ℝ, A.Nonempty → B.Nonempty → C.Nonempty → (∀ U ∈ ({A, B, C} : Finset (Finset ℝ)), (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|)) → (A.card : ℝ) ≤ δ ^ (-a) → δ ^ (-b) ≤ (B.card : ℝ) → (B.card : ℝ) ≤ δ ^ (-b-h) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ((B.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ b * B.card) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ((C.filter (fun y => |y-z| ≤ r)).card : ℝ) ≤ δ ^ (-h) * r ^ g * C.card) → ∃ c ∈ C, ∀ H : Finset (ℝ × ℝ), H ⊆ A.product B → δ ^ e * A.card * B.card ≤ (H.card : ℝ) → δ ^ (-e) * A.card ≤ ((H.image (fun p => ⌊(p.1 + c*p.2)/δ⌋)).card : ℝ)) → (∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 → ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ (A : Finset ℝ) (B C : Finset ℕ) (v w ν ω : ℕ → ℝ), A.Nonempty → (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|) → (A.card : ℝ) ≤ δ ^ (-a) → (∀ j ∈ B, 0 ≤ ν j ∧ v j ∈ Set.Icc (0 : ℝ) 1) → (∀ k ∈ C, 0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1) → (∑ j ∈ B, ν j) = 1 → (∑ k ∈ C, ω k) = 1 → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ∑ j ∈ B.filter (fun j => |v j-z| ≤ r), ν j ≤ δ ^ (-h) * r ^ b) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ∑ k ∈ C.filter (fun k => |w k-z| ≤ r), ω k ≤ δ ^ (-h) * r ^ g) → ∃ k ∈ C, 0 < ω k ∧ ∀ H : Finset (ℝ × ℕ), H ⊆ A.product B → δ ^ e * A.card ≤ ∑ p ∈ H, ν p.2 → δ ^ (-e) * A.card ≤ ((H.image (fun p => ⌊(p.1 + w k*v p.2)/δ⌋)).card : ℝ)) := by
  exact Submission.Obl.br3_weighted_abc_projection.weighted_of_select
    Submission.Obl.br3_weighted_abc_projection.cumulative_select
