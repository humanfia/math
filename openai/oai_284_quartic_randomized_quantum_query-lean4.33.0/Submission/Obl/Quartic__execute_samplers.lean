import Mathlib
import ChallengeDeps
import Submission.Obl.Quartic__execute_samplers.Bind
import Submission.Obl.Quartic__execute_samplers.Padding
set_option linter.unusedVariables false

/-!
# `Submission.Quartic.execute_samplers`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Quartic__execute_samplers`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Quartic__execute_samplers/`
belong to this obligation.
-/

theorem Submission.Quartic.execute_samplers : ∃ K : ℕ, 1 ≤ K ∧ ∀ (n m T C : ℕ), 1 ≤ n → 1 ≤ m → ∀ (w q : List (Fin m) → ℕ) (A : ∀ h : List (Fin m), QueryComplexity.QuantumAlgorithm n (w h) (q h)) (read : ∀ h : List (Fin m), QueryComplexity.QBasis n (w h) → Option (Fin m)), (∀ h : List (Fin m), h.length < T → q h ≤ C) → ∃ (W Q : ℕ) (B : QueryComplexity.QuantumAlgorithm n W Q) (output : QueryComplexity.QBasis n W → List (Fin m)), Q ≤ K * T * (C + 1) ∧ (∀ s, (output s).length ≤ T) ∧ ∀ (x : Fin n → Bool) (i : Fin m) (miss : ℕ → List (Fin m) → ℝ), (∀ h : List (Fin m), miss 0 h = if i ∈ h then 0 else 1) → (∀ (t : ℕ) (h : List (Fin m)), miss (t + 1) h = if i ∈ h then 0 else (∑ s, if read h s = none then Complex.normSq ((A h).finalState x s) else 0) + ∑ p : Fin m, (∑ s, if read h s = some p then Complex.normSq ((A h).finalState x s) else 0) * miss t (p :: h)) → (∑ s, if i ∈ output s then Complex.normSq (B.finalState x s) else 0) = 1 - miss T [] := by
  exact Submission.Obl.Quartic__execute_samplers.execute_of_primitives
    Submission.Obl.Quartic__execute_samplers.normalized
    Submission.Obl.Quartic__execute_samplers.padding
    Submission.Obl.Quartic__execute_samplers.dependent_bind
