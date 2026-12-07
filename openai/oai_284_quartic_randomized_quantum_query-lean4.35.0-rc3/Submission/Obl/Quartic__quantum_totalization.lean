import Mathlib
import ChallengeDeps
import Submission.Obl.Quartic__tournament
import Submission.Obl.Quartic__addressed_comparisons
import Submission.Obl.Quartic__bounded_conjunction_search
import Submission.Obl.Quartic__addressed_candidate_verification
import Submission.Obl.Quartic__quantum_list_verification
import Submission.Obl.Quartic__quantum_totalization.Proof
set_option linter.unusedVariables false

/-!
# `Submission.Quartic.quantum_totalization`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Quartic__quantum_totalization`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Quartic__quantum_totalization/`
belong to this obligation.
-/

theorem Submission.Quartic.quantum_totalization : (∃ K : ℕ, 1 ≤ K ∧ ∀ (n m w c : ℕ), 1 ≤ n → 2 ≤ m → 1 ≤ c → ∀ comp : Fin m → Fin m → QueryComplexity.QuantumAlgorithm n w c, ((fun (rounds : ℕ) => (∀ (x : Fin n → Bool) (i : Fin m), (comp i i).acceptProb x = 0) → (∀ (x : Fin n → Bool) (i j : Fin m), i ≠ j → (comp i j).acceptProb x + (comp j i).acceptProb x = 1) → ∃ (W q : ℕ) (B : QueryComplexity.QuantumAlgorithm n W q) (output : QueryComplexity.QBasis n W → Finset (Fin m)), (q : ℝ) ≤ (K : ℝ) * (c : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (m : ℝ)) ^ 3 ∧ (∀ s, (output s).card ≤ rounds) ∧ ∀ (x : Fin n → Bool) (i : Fin m), (∀ j : Fin m, j ≠ i → 1 - 1 / (1000 * (rounds : ℝ)) ≤ (comp i j).acceptProb x) → (99 : ℝ) / 100 ≤ ∑ s, if i ∈ output s then Complex.normSq (B.finalState x s) else 0) (Nat.ceil (Real.log (1000 * (m : ℝ)) / Real.log 2)))) → ∀ c : ℕ, 1 ≤ c → ∃ K b : ℕ, 1 ≤ K ∧ ∀ (t N S : ℕ) (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool) (V : Fin (S + 2) → QueryComplexity.DecisionTree (N + S + 1)) (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t)), 1 ≤ N → S ≤ c * (4 ^ t) * (t + 1) ^ 2 → (∀ j, (V j).depth ≤ 3) → (∀ (a : Fin N → Bool) (y : Fin S → Bool) (b : Bool), (P a = some b ∧ y = E a) ↔ ∀ j, (V j).eval (Fin.append (Fin.append a y) (fun _ : Fin 1 => b)) = true) → (∀ d : ℕ, ∃ (w q : ℕ) (A : QueryComplexity.QuantumAlgorithm N w q), q ≤ c * (d + 1) ∧ ∀ (a : Fin N → Bool) (b : Bool), P a = some b → (if b then 1 - A.acceptProb a else A.acceptProb a) ≤ (1 / 4 : ℝ) ^ d) → ((fun (read : (Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) → ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) → Bool) => ((fun (F : QueryComplexity.BoolFun (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))))) => (QueryComplexity.Q F : ℝ) ≤ (K : ℝ) * (2 : ℝ) ^ t * (t + 1 : ℝ) ^ b) (fun x => (fun (p : Prop) => @decide p (Classical.propDecidable p)) (∃ (i : Fin (4 ^ t)) (s : Fin (40 * (t + 1)) → Bool), (∀ j, read x (Sum.inl (i, j)) = true) ∧ (∀ h, P (fun j => read x (Sum.inr (Sum.inl (i, h, j)))) = some (s h) ∧ (fun g => read x (Sum.inr (Sum.inr (i, s, Sum.inr (h, g))))) = E (fun j => read x (Sum.inr (Sum.inl (i, h, j))))) ∧ (∀ j, j ≠ i → read x (Sum.inl (j, decode (fun b => read x (Sum.inr (Sum.inr (i, s, Sum.inl (j, b))))))) = false))))) (fun x j => x (Fintype.equivFin ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) j))) := by
  exact Submission.Obl.Quartic__quantum_totalization.assemble
    Submission.Quartic.addressed_comparisons
    Submission.Quartic.bounded_conjunction_search
    Submission.Quartic.addressed_candidate_verification
    Submission.Quartic.quantum_list_verification
