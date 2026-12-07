/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import ChallengeDeps
import Mathlib.Tactic

namespace Submission.Lib.ForrelationSupport

/-- Prune queries whose answers are already fixed by a partial input. -/
def restrictTree {n : ℕ} (ρ : Fin n → Option Bool) :
    QueryComplexity.DecisionTree n → QueryComplexity.DecisionTree n
  | .leaf b => .leaf b
  | .node i T₀ T₁ => match ρ i with
    | none => .node i (restrictTree ρ T₀) (restrictTree ρ T₁)
    | some false => restrictTree ρ T₀
    | some true => restrictTree ρ T₁

/-- Restricting an input function is realized by a decision tree. -/
theorem eval_restrictTree {n : ℕ} (ρ : Fin n → Option Bool)
    (T : QueryComplexity.DecisionTree n) (a : Fin n → Bool) :
    (restrictTree ρ T).eval a = T.eval (fun i => (ρ i).getD (a i)) := by
  induction T with
  | leaf b => rfl
  | node i T₀ T₁ ih₀ ih₁ =>
    cases hρ : ρ i with
    | none => simp [restrictTree, QueryComplexity.DecisionTree.eval, hρ, ih₀, ih₁]
    | some b =>
      cases b <;> simp [restrictTree, QueryComplexity.DecisionTree.eval, hρ, ih₀, ih₁]

/-- Pruning a partial input never increases the worst-case query budget. -/
theorem depth_restrictTree {n : ℕ} (ρ : Fin n → Option Bool)
    (T : QueryComplexity.DecisionTree n) : (restrictTree ρ T).depth ≤ T.depth := by
  induction T with
  | leaf b => exact le_rfl
  | node i T₀ T₁ ih₀ ih₁ =>
    cases hρ : ρ i with
    | none =>
      simpa only [restrictTree, hρ, QueryComplexity.DecisionTree.depth] using
        Nat.add_le_add_right (max_le_max ih₀ ih₁) 1
    | some b =>
      cases b <;> simp only [restrictTree, hρ, QueryComplexity.DecisionTree.depth] <;> omega

end Submission.Lib.ForrelationSupport
