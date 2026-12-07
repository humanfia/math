import Mathlib
import ChallengeDeps
import Submission.Obl.Quartic__randomized_totalization.Proof
set_option linter.unusedVariables false

/-!
# `Submission.Quartic.randomized_totalization`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Quartic__randomized_totalization`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Quartic__randomized_totalization/`
belong to this obligation.
-/

theorem Submission.Quartic.randomized_totalization : (∀ (n r L : ℕ) (P : (Fin n → Bool) → Option Bool) (mu : (Fin n → Bool) → ℝ) (beta : ℝ), (∀ a, 0 ≤ mu a) → (∑ a, mu a) = 1 → 0 ≤ beta → beta ≤ 1 → (∀ T : QueryComplexity.DecisionTree n, T.depth ≤ L → (∑ a, if P a = some (T.eval a) then mu a else 0) ≤ beta) → ∀ (next : List Bool → Option (Fin r × Fin n)) (guess : List Bool → Fin r → Bool), ((fun (step : (Fin r → Fin n → Bool) → List Bool → List Bool) => (∀ (U : Fin r → Fin n → Bool) (h : Fin r), (∑ q ∈ Finset.range (r * L), if (next ((step U)^[q] [])).map Prod.fst = some h then 1 else 0) ≤ L) → (∑ U : Fin r → Fin n → Bool, (∏ h : Fin r, mu (U h)) * (if ∀ h : Fin r, P (U h) = some (guess ((step U)^[r * L] []) h) then (1 : ℝ) else 0)) ≤ beta ^ r) (fun U hist => match next hist with | none => hist | some (h, j) => hist ++ [U h j]))) → ∀ (t N S L : ℕ) (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool) (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t)) (mu : (Fin N → Bool) → ℝ), 1 ≤ t → 1 ≤ L → L ≤ 4 ^ t → (∀ a, 0 ≤ mu a) → (∑ a, mu a) = 1 → (∀ a, P a = none → mu a = 0) → (∀ T : QueryComplexity.DecisionTree N, T.depth ≤ L → (∑ a, if P a = some (T.eval a) then mu a else 0) ≤ (2 / 3 : ℝ)) → ((fun (read : (Fin (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S)))))) → Bool) → ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) → Bool) => ((fun (F : QueryComplexity.BoolFun (Fintype.card ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))))) => (4 ^ t) * L / 100 < QueryComplexity.R F) (fun x => (fun (p : Prop) => @decide p (Classical.propDecidable p)) (∃ (i : Fin (4 ^ t)) (s : Fin (40 * (t + 1)) → Bool), (∀ j, read x (Sum.inl (i, j)) = true) ∧ (∀ h, P (fun j => read x (Sum.inr (Sum.inl (i, h, j)))) = some (s h) ∧ (fun g => read x (Sum.inr (Sum.inr (i, s, Sum.inr (h, g))))) = E (fun j => read x (Sum.inr (Sum.inl (i, h, j))))) ∧ (∀ j, j ≠ i → read x (Sum.inl (j, decode (fun b => read x (Sum.inr (Sum.inr (i, s, Sum.inl (j, b))))))) = false))))) (fun x j => x (Fintype.equivFin ((Fin (4 ^ t) × Fin (4 ^ t)) ⊕ ((Fin (4 ^ t) × Fin (40 * (t + 1)) × Fin N) ⊕ (Fin (4 ^ t) × (Fin (40 * (t + 1)) → Bool) × ((Fin (4 ^ t) × Fin (2 * t)) ⊕ (Fin (40 * (t + 1)) × Fin S))))) j))) := by
  intro hc t N S L P E decode mu ht hL hLm hmu hsum hsupp hhard
  exact Submission.Obl.Quartic__randomized_totalization.quartic_lower_bound
    hc t N S L P E decode mu ht hL hLm hmu hsum hsupp hhard
