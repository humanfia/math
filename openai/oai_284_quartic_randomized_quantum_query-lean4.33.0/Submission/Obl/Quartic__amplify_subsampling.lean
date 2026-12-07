import Mathlib
import ChallengeDeps
import Submission.Obl.Quartic__amplify_subsampling.Trial
import Submission.Obl.Quartic__amplify_subsampling.FromTrial
set_option linter.unusedVariables false

/-!
# `Submission.Quartic.amplify_subsampling`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Quartic__amplify_subsampling`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Quartic__amplify_subsampling/`
belong to this obligation.
-/

theorem Submission.Quartic.amplify_subsampling : ∃ K : ℕ, 1 ≤ K ∧ ∀ (n w c m T : ℕ), 1 ≤ n → 2 ≤ m → 1 ≤ T → ∀ (A : QueryComplexity.QuantumAlgorithm n w c) (label : QueryComplexity.QBasis n w → Fin m), ∃ (W q : ℕ) (B : QueryComplexity.QuantumAlgorithm n W q) (sample : QueryComplexity.QBasis n W → Option (Fin m)), q ≤ K * (c + 1) * Nat.ceil (Real.sqrt (m : ℝ)) * (T + 1) ∧ ∀ x : Fin n → Bool, (∀ i : Fin m, (∑ s, if sample s = some i then Complex.normSq (B.finalState x s) else 0) ≤ (∑ s, if A.accept s = true ∧ label s = i then Complex.normSq (A.finalState x s) else 0) / A.acceptProb x) ∧ (1 / (2 * (m : ℝ)) ≤ A.acceptProb x → (∑ s, if sample s = none then Complex.normSq (B.finalState x s) else 0) ≤ 1 / (1000 * (T : ℝ))) := by
  classical
  obtain ⟨K, hK, htrial⟩ :=
    Submission.Obl.Quartic__amplify_subsampling.constant_trial
  refine ⟨10000 * K, by omega, ?_⟩
  intro n w c m T hn hm hT A label
  obtain ⟨v, r, C, read, k, hr, hC⟩ := htrial n w c m hn hm A label
  have hsuccess (x : Fin n → Bool) (hx : 1 / (2 * (m : ℝ)) ≤ A.acceptProb x) :
      1 / 8 ≤ ∑ i : Fin m, ∑ s,
        if read s = some i then Complex.normSq (C.finalState x s) else 0 := by
    have hsum : (∑ i : Fin m, ∑ s,
        if read s = some i then Complex.normSq (C.finalState x s) else 0) =
          k x * A.acceptProb x := by
      simp_rw [(hC x).2.1]
      rw [← Finset.mul_sum,
        Submission.Obl.Quartic__amplify_subsampling.sum_joint_mass]
      rfl
    rw [hsum]
    exact (hC x).2.2.2 hx
  obtain ⟨W, B, sample, hB⟩ :=
    Submission.Obl.Quartic__amplify_subsampling.amplify_from_trial A label C read k
      (fun x => (hC x).2.1) hsuccess hT
  refine ⟨W, (10000 * T) * r, B, sample, ?_, hB⟩
  calc
    (10000 * T) * r ≤ (10000 * T) *
        (K * (c + 1) * Nat.ceil (Real.sqrt (m : ℝ))) := Nat.mul_le_mul_left _ hr
    _ = 10000 * K * (c + 1) * Nat.ceil (Real.sqrt (m : ℝ)) * T := by ring
    _ ≤ 10000 * K * (c + 1) * Nat.ceil (Real.sqrt (m : ℝ)) * (T + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ T)
