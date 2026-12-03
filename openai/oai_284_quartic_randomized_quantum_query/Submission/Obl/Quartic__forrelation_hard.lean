import Submission.Obl.Quartic__forrelation_hard.Proof
import Submission.Obl.Forrelation__gaussian_promise
import Submission.Obl.Forrelation__gaussian_comparison
import Submission.Obl.Forrelation__tree_fourier_decay
set_option linter.unusedVariables false

/-!
# `Submission.Quartic.forrelation_hard`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Quartic__forrelation_hard`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Quartic__forrelation_hard/`
belong to this obligation.
-/

theorem Submission.Quartic.forrelation_hard : ∀ k : ℕ, ∃ t0 : ℕ, ∀ t : ℕ, t0 ≤ t → ((fun (phi : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) => ((fun (P : (Fin ((k + 2) * (4 ^ t)) → Bool) → Option Bool) => ((fun (L : ℕ) => ∃ mu : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ, (∀ a, 0 ≤ mu a) ∧ (∑ a, mu a) = 1 ∧ (∀ a, P a = none → mu a = 0) ∧ ∀ T : QueryComplexity.DecisionTree ((k + 2) * (4 ^ t)), T.depth ≤ L → (∑ a, if P a = some (T.eval a) then mu a else 0) ≤ (2 / 3 : ℝ)) (Nat.floor (((4 : ℝ) ^ t) ^ (1 - 1 / (k + 2 : ℝ)) / (t + 1 : ℝ) ^ 2)))) (fun a => if 1 / (2 : ℝ) ^ (5 * (k + 2)) ≤ phi a then some true else if |phi a| ≤ 1 / (2 : ℝ) ^ (5 * (k + 2) + 1) then some false else none))) ((fun a => (∑ p : Fin (k + 2) → Fin (4 ^ t), (∏ h : Fin (k + 2), if a (finProdFinEquiv (h, p h)) then (-1 : ℝ) else 1) * (∏ h : Fin (k + 1), ∏ b : Fin (2 * t), if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1)) / ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))))) := by
  exact Submission.Obl.Quartic__forrelation_hard.of_components
    Submission.Forrelation.gaussian_promise
    Submission.Forrelation.gaussian_comparison
    Submission.Forrelation.tree_fourier_decay
