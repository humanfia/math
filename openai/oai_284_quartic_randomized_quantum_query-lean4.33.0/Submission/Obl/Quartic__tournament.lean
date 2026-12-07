import Submission.Obl.Quartic__tournament.Proof
import Submission.Obl.Quartic__amplify_subsampling
import Submission.Obl.Quartic__prepare_history
import Submission.Obl.Quartic__execute_samplers
import Submission.Lib.TournamentSampling

set_option autoImplicit false

theorem Submission.Quartic.tournament : ∃ K : ℕ, 1 ≤ K ∧ ∀ (n m w c : ℕ), 1 ≤ n → 2 ≤ m → 1 ≤ c → ∀ comp : Fin m → Fin m → QueryComplexity.QuantumAlgorithm n w c, ((fun (rounds : ℕ) => (∀ (x : Fin n → Bool) (i : Fin m), (comp i i).acceptProb x = 0) → (∀ (x : Fin n → Bool) (i j : Fin m), i ≠ j → (comp i j).acceptProb x + (comp j i).acceptProb x = 1) → ∃ (W q : ℕ) (B : QueryComplexity.QuantumAlgorithm n W q) (output : QueryComplexity.QBasis n W → Finset (Fin m)), (q : ℝ) ≤ (K : ℝ) * (c : ℝ) * Real.sqrt (m : ℝ) * (1 + Real.log (m : ℝ)) ^ 3 ∧ (∀ s, (output s).card ≤ rounds) ∧ ∀ (x : Fin n → Bool) (i : Fin m), (∀ j : Fin m, j ≠ i → 1 - 1 / (1000 * (rounds : ℝ)) ≤ (comp i j).acceptProb x) → (99 : ℝ) / 100 ≤ ∑ s, if i ∈ output s then Complex.normSq (B.finalState x s) else 0) (Nat.ceil (Real.log (1000 * (m : ℝ)) / Real.log 2))) := by
  exact Submission.Obl.Quartic__tournament.prove_from_components
    Submission.Quartic.amplify_subsampling
    Submission.Quartic.prepare_history
    Submission.Quartic.execute_samplers
    Submission.Lib.TournamentSampling.finite_tournament_miss_bound
