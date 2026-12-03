import Mathlib
import ChallengeDeps
import Submission.Obl.Quartic__addressed_comparisons.Assemble
import Submission.Obl.Quartic__addressed_comparisons.Product
import Submission.Obl.Quartic__addressed_comparisons.Lift
import Submission.Obl.Quartic__addressed_comparisons.Continuation
set_option linter.unusedVariables false

/-!
# `Submission.Quartic.addressed_comparisons`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Quartic__addressed_comparisons`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Quartic__addressed_comparisons/`
belong to this obligation.
-/

theorem Submission.Quartic.addressed_comparisons : ∀ c : ℕ, 1 ≤ c → ∃ C b : ℕ, 1 ≤ C ∧ ∀ (t N S : ℕ) (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool) (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t)), 1 ≤ N → (∀ d : ℕ, ∃ (w q : ℕ) (A : QueryComplexity.QuantumAlgorithm N w q), q ≤ c * (d + 1) ∧ ∀ (a : Fin N → Bool) (b : Bool), P a = some b → (if b then 1 - A.acceptProb a else A.acceptProb a) ≤ (1 / 4 : ℝ) ^ d) → ((fun (read : (Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) → ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) → Bool) => ((fun (Win : (Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) → Fin (4 ^ t) → Prop) => ((fun (rounds : ℕ) => ∃ (w q : ℕ) (comp : Fin (4 ^ t) → Fin (4 ^ t) → QueryComplexity.QuantumAlgorithm (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) w q), 1 ≤ q ∧ (q : ℝ) ≤ (C : ℝ) * (t + 1 : ℝ) ^ b ∧ (∀ (x : Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) (i : Fin (4 ^ t)), (comp i i).acceptProb x = 0) ∧ (∀ (x : Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) (i j : Fin (4 ^ t)), i ≠ j → (comp i j).acceptProb x + (comp j i).acceptProb x = 1) ∧ (∀ (x : Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) (i : Fin (4 ^ t)), Win x i → ∀ j : Fin (4 ^ t), j ≠ i → 1 - 1 / (1000 * (rounds : ℝ)) ≤ (comp i j).acceptProb x)) (Nat.ceil (Real.log (1000 * ((4 ^ t : ℕ) : ℝ)) / Real.log 2)))) (fun x i => ∃ s : Fin (40 * (t + 1)) → Bool, (∀ j, read x (Sum.inl (i, j)) = true) ∧ (∀ h, P (fun j => read x (Sum.inr (Sum.inl (i, h, j)))) = some (s h) ∧ (fun g => read x (Sum.inr (Sum.inr (i, s, Sum.inr (h, g))))) = E (fun j => read x (Sum.inr (Sum.inl (i, h, j))))) ∧ (∀ j, j ≠ i → read x (Sum.inl (j, decode (fun b => read x (Sum.inr (Sum.inr (i, s, Sum.inl (j, b))))))) = false)))) (fun x j => x (Fintype.equivFin ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) j))) := by
  exact Submission.Obl.Quartic__addressed_comparisons.assemble
    Submission.Obl.Quartic__addressed_comparisons.subinput_lift_from_library
    Submission.Obl.Quartic__addressed_comparisons.retained_product_from_library
    Submission.Obl.Quartic__addressed_comparisons.tree_continuation_from_library
