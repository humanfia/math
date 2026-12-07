import Submission.Obl.Quartic__forrelation_easy.Proof
import Submission.Obl.Quartic__forrelation_easy.QuantumProjection
import Submission.Obl.Quartic__coherent_gap_amplification
import Submission.Obl.Quartic__forrelation_integer_program
import Submission.Obl.Quartic__forrelation_easy.CircuitCompiler
set_option linter.unusedVariables false

/-!
# `Submission.Quartic.forrelation_easy`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Quartic__forrelation_easy`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Quartic__forrelation_easy/`
belong to this obligation.
-/

theorem Submission.Quartic.forrelation_easy : ∀ k : ℕ, ∃ c : ℕ, 1 ≤ c ∧ ∀ t : ℕ, ((fun (phi : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) => ((fun (P : (Fin ((k + 2) * (4 ^ t)) → Bool) → Option Bool) => ∃ (S : ℕ) (E : (Fin ((k + 2) * (4 ^ t)) → Bool) → Fin S → Bool) (V : Fin (S + 2) → QueryComplexity.DecisionTree (((k + 2) * (4 ^ t)) + S + 1)), S ≤ c * (4 ^ t) * (t + 1) ^ 2 ∧ (∀ j, (V j).depth ≤ 3) ∧ (∀ (a : Fin ((k + 2) * (4 ^ t)) → Bool) (y : Fin S → Bool) (b : Bool), (P a = some b ∧ y = E a) ↔ ∀ j, (V j).eval (Fin.append (Fin.append a y) (fun _ : Fin 1 => b)) = true) ∧ ∀ d : ℕ, ∃ (w q : ℕ) (A : QueryComplexity.QuantumAlgorithm ((k + 2) * (4 ^ t)) w q), q ≤ c * (d + 1) ∧ ∀ (a : Fin ((k + 2) * (4 ^ t)) → Bool) (b : Bool), P a = some b → (if b then 1 - A.acceptProb a else A.acceptProb a) ≤ (1 / 4 : ℝ) ^ d) (fun a => if 1 / (2 : ℝ) ^ (5 * (k + 2)) ≤ phi a then some true else if |phi a| ≤ 1 / (2 : ℝ) ^ (5 * (k + 2) + 1) then some false else none))) ((fun a => (∑ p : Fin (k + 2) → Fin (4 ^ t), (∏ h : Fin (k + 2), if a (finProdFinEquiv (h, p h)) then (-1 : ℝ) else 1) * (∏ h : Fin (k + 1), ∏ b : Fin (2 * t), if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1)) / ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))))) := by
  exact Submission.Obl.Quartic__forrelation_easy.assemble
    Submission.Obl.Quartic__forrelation_easy.forrelation_projection
    Submission.Quartic.coherent_gap_amplification
    Submission.Quartic.forrelation_integer_program
    Submission.Obl.Quartic__forrelation_easy.bounded_integer_boolean_compiler
