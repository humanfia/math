import Mathlib
import ChallengeDeps
import Submission.Obl.RankRibbonSmoothingEuler.Restriction
set_option linter.unusedVariables false

/-!
# `Submission.RankRibbonSmoothingEuler`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.RankRibbonSmoothingEuler`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/RankRibbonSmoothingEuler/`
belong to this obligation.
-/

theorem Submission.RankRibbonSmoothingEuler : ∀ (D d K : ℕ) (β τ : Equiv.Perm (Fin D)) (e : Fin d ↪ Fin D) (q : Fin d → Option (Fin K)) (p : Option (Fin K) → List (Fin d)) (ρ α : Equiv.Perm (Fin d)), (∀ x, β (β x) = x) → (∀ x, β x ≠ x) → (∀ i j : Fin D, ¬ (i < j ∧ j < β i ∧ β i < β j)) → (∀ x, τ (τ x) = x) → (∀ x : Fin D, τ x = x ↔ ∃ i : Fin d, e i = x) → (∀ i j : Fin D, ¬ (i < j ∧ j < τ i ∧ τ i < τ j)) → (∀ v, (p v).Nodup ∧ 0 < (p v).length ∧ (p v).rotate 1 = (p v).map ρ ∧ ∀ i, i ∈ p v ↔ q i = v) → (∀ i, α (α i) = i) → (∀ i, α i ≠ i) → (∀ i : Fin d, Relation.EqvGen (fun x y : Fin D => y = β x ∨ y = τ x) (e i) (e (α i))) → (∀ i : Fin d, ∃ m : ℕ, 0 < m ∧ ((τ * finRotate D) ^ m) (e i) = e (ρ i) ∧ ∀ t : ℕ, 0 < t → t < m → ¬ ∃ j : Fin d, e j = ((τ * finRotate D) ^ t) (e i)) → ∃ E : ℕ, d = 2 * E ∧ K + 1 + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (α * ρ))) = E + 2 * Nat.card (Quotient (Relation.EqvGen.setoid (fun i j : Fin d => j = α i ∨ j = ρ i))) := by
  exact Submission.Obl.RankRibbonSmoothingEuler.conclusion_of_return_principle
    Submission.Obl.RankRibbonSmoothingEuler.spherical_firstReturn
