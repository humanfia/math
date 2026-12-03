import Mathlib
import ChallengeDeps
import Submission.Obl.RankLinearSegment.Conversion
set_option linter.unusedVariables false

/-!
# `Submission.RankLinearSegment`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.RankLinearSegment`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/RankLinearSegment/`
belong to this obligation.
-/

theorem Submission.RankLinearSegment : ∀ (n : ℕ) (G : Type) (_ : Group G) (x : Fin n → G) (A : Finset (Fin n)), (∀ P tail : List (Fin n × Bool), ((P ++ tail).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod = 1 → (∀ pre post : List (Fin n × Bool), P ++ tail = pre ++ post → (∀ (before inside after : List (Fin n × Bool)) (u : Fin n) (b : Bool), (post ++ pre) = before ++ [(u, b)] ++ inside ++ [(u, !b)] ++ after → u ∉ A → (∀ d ∈ inside, d.1 ∈ A) → ((inside).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod ≠ 1)) → 0 < (((P ++ tail).filter (fun d : Fin n × Bool => decide (d.1 ∉ A)))).length → (((tail).filter (fun d : Fin n × Bool => decide (d.1 ∉ A)))).length ≤ 1 → (∃ pre Q post z : List (Fin n × Bool), P = pre ++ Q ++ post ∧ 88 ≤ (((Q).filter (fun d : Fin n × Bool => decide (d.1 ∉ A)))).length ∧ ((((Q).filter (fun d : Fin n × Bool => decide (d.1 ∉ A)))).map (fun d : Fin n × Bool => d.1)).Nodup ∧ (∀ d : Fin n × Bool, Q.head? = some d → d.1 ∉ A) ∧ (∀ d : Fin n × Bool, Q.getLast? = some d → d.1 ∉ A) ∧ 1 ≤ z.length ∧ z.length ≤ 12 ∧ ((z).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod = ((Q).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod)) → (∀ j : Fin n, j ∉ A → ∀ W : List (Fin n × Bool), ((W).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod = x j → (∀ (before inside after : List (Fin n × Bool)) (u : Fin n) (b : Bool), (W) = before ++ [(u, b)] ++ inside ++ [(u, !b)] ++ after → u ∉ A → (∀ d ∈ inside, d.1 ∈ A) → ((inside).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod ≠ 1) → (((W).filter (fun d : Fin n × Bool => decide (d.1 ∉ A)))).length ≠ 1 → (∃ pre Q post z : List (Fin n × Bool), W = pre ++ Q ++ post ∧ 88 ≤ (((Q).filter (fun d : Fin n × Bool => decide (d.1 ∉ A)))).length ∧ ((((Q).filter (fun d : Fin n × Bool => decide (d.1 ∉ A)))).map (fun d : Fin n × Bool => d.1)).Nodup ∧ (∀ d : Fin n × Bool, Q.head? = some d → d.1 ∉ A) ∧ (∀ d : Fin n × Bool, Q.getLast? = some d → d.1 ∉ A) ∧ 1 ≤ z.length ∧ z.length ≤ 12 ∧ ((z).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod = ((Q).map (fun d : Fin n × Bool => if d.2 then x d.1 else (x d.1)⁻¹)).prod)) := by
  intro n G inst x A hyp j hj W hw hr hc
  exact Submission.Obl.RankLinearSegment.cyclic_to_linear hyp j hj W hw hr hc
