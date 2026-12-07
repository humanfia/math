import Mathlib
import ChallengeDeps
import Submission.Obl.RankGraphShortening.Glue
import Submission.Obl.RankGraphSubdivision
import Submission.Obl.RankGraphFoldReduction
import Submission.Obl.RankGraphPrivateSegment
import Submission.Obl.RankGraphPrivateSurgery

set_option linter.unusedVariables false

/-!
# `Submission.RankGraphShortening`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.RankGraphShortening`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/RankGraphShortening/`
belong to this obligation.
-/

theorem Submission.RankGraphShortening : ∀ (n : ℕ) (G : Type) (_ : Group G) (x : Fin n → G) (k v m : ℕ) (s t : Fin m → Fin v) (w : Fin m → List (Fin n × Bool)) (p : Fin v) (A : Finset (Fin n)), (∀ e : Fin m, w e ≠ []) → ((∀ a b : Fin v, Relation.EqvGen (fun u z : Fin v => ∃ e : Fin m, s e = u ∧ t e = z) a b) ∧ m + 1 ≤ v + k ∧ (∀ g : G, ∃ P : List (Fin m × Bool), List.IsChain (fun u z : Fin v × Fin v => u.2 = z.1) ([(p, p)] ++ (P).map (fun d : Fin m × Bool => if d.2 then (s d.1, t d.1) else (t d.1, s d.1)) ++ [(p, p)]) ∧ (((((P).map (fun d : Fin m × Bool => if d.2 then w d.1 else ((w d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten)).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod = g)) → (∀ (v₂ m₂ : ℕ) (s₂ t₂ : Fin m₂ → Fin v₂) (w₂ : Fin m₂ → List (Fin n × Bool)) (p₂ : Fin v₂), ((∀ a b : Fin v₂, Relation.EqvGen (fun u z : Fin v₂ => ∃ e : Fin m₂, s₂ e = u ∧ t₂ e = z) a b) ∧ m₂ + 1 ≤ v₂ + k ∧ (∀ g : G, ∃ P : List (Fin m₂ × Bool), List.IsChain (fun u z : Fin v₂ × Fin v₂ => u.2 = z.1) ([(p₂, p₂)] ++ (P).map (fun d : Fin m₂ × Bool => if d.2 then (s₂ d.1, t₂ d.1) else (t₂ d.1, s₂ d.1)) ++ [(p₂, p₂)]) ∧ (((((P).map (fun d : Fin m₂ × Bool => if d.2 then w₂ d.1 else ((w₂ d.1).reverse.map (fun d : Fin n × Bool => (d.1, !d.2))))).flatten)).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod = g)) → (List.ofFn (fun e : Fin m => (w e).length)).sum ≤ (List.ofFn (fun e : Fin m₂ => (w₂ e).length)).sum) → A.card < n → (∀ e : Fin m, (((w e).map (fun d : Fin n × Bool => d.1)).toFinset \ A).card ≤ 30 → ((w e).map (fun d : Fin n × Bool => d.1)).toFinset ⊆ A) → (∀ j : Fin n, j ∉ A → ∀ W : List (Fin n × Bool), ((W).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod = x j → (∀ (before inside after : List (Fin n × Bool)) (u : Fin n) (b : Bool), (W) = before ++ [(u, b)] ++ inside ++ [(u, !b)] ++ after → u ∉ A → (∀ d ∈ inside, d.1 ∈ A) → ((inside).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod ≠ 1) → (((W).filter (fun d : Fin n × Bool => decide (d.1 ∉ A)))).length ≠ 1 → (∃ pre Q post z : List (Fin n × Bool), W = pre ++ Q ++ post ∧ 88 ≤ (((Q).filter (fun d : Fin n × Bool => decide (d.1 ∉ A)))).length ∧ ((((Q).filter (fun d : Fin n × Bool => decide (d.1 ∉ A)))).map (fun d : Fin n × Bool => d.1)).Nodup ∧ (∀ d : Fin n × Bool, Q.head? = some d → d.1 ∉ A) ∧ (∀ d : Fin n × Bool, Q.getLast? = some d → d.1 ∉ A) ∧ 1 ≤ z.length ∧ z.length ≤ 12 ∧ ((z).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod = ((Q).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod)) → False := by
  exact Submission.Obl.RankGraphShortening.from_contracts
    Submission.RankGraphSubdivision Submission.RankGraphFoldReduction
    Submission.RankGraphPrivateSegment Submission.RankGraphPrivateSurgery
