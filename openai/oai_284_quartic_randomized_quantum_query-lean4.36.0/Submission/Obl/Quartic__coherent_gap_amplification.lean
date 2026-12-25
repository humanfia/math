import Mathlib
import ChallengeDeps
import Submission.Obl.Quartic__coherent_gap_amplification.Repetition
import Submission.Obl.Quartic__coherent_gap_amplification.Majority
set_option linter.unusedVariables false

/-!
# `Submission.Quartic.coherent_gap_amplification`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Quartic__coherent_gap_amplification`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Quartic__coherent_gap_amplification/`
belong to this obligation.
-/

open QueryComplexity
open Submission.Obl.Quartic__randomized_totalization
open Submission.Obl.Quartic__quantum_list_verification
open Submission.Obl.Quartic__coherent_gap_amplification

theorem Submission.Quartic.coherent_gap_amplification : ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 → ∃ R : ℕ, 1 ≤ R ∧ ∀ (n w q : ℕ) (P : (Fin n → Bool) → Option Bool) (A : QueryComplexity.QuantumAlgorithm n w q), 1 ≤ n → (∀ (a : Fin n → Bool) (b : Bool), P a = some b → (if b then epsilon ≤ A.acceptProb a else A.acceptProb a ≤ epsilon / 4)) → ∀ d : ℕ, ∃ (W Q : ℕ) (B : QueryComplexity.QuantumAlgorithm n W Q), Q ≤ R * q * (d + 1) ∧ ∀ (a : Fin n → Bool) (b : Bool), P a = some b → (if b then 1 - B.acceptProb a else B.acceptProb a) ≤ (1 / 4 : ℝ) ^ d := by
  classical
  intro ε hε hε1
  have hs : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨m, hm⟩ := exists_nat_gt (256 / ε ^ 2)
  have hmpos : 0 < m := by
    have hp : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact Nat.cast_pos.mp hp
  have hlarge : 256 ≤ (m : ℝ) * ε ^ 2 :=
    le_of_lt ((div_lt_iff₀ hs).mp hm)
  refine ⟨2 * m, by omega, ?_⟩
  intro n w q P A hn hgap d
  obtain ⟨W₀, C, hC⟩ := realize_repetitions A m (blockTest A.accept ε m)
  have hCerr (a : Fin n → Bool) (b : Bool) (hPa : P a = some b) :
      (if b then 1 - C.acceptProb a else C.acceptProb a) ≤ 1 / 16 := by
    have hg : if b then ε ≤ (measurement A a).expect (fun s => indicator (A.accept s = true))
        else (measurement A a).expect (fun s => indicator (A.accept s = true)) ≤ ε / 4 := by
      simpa only [measurement_accept] using hgap a b hPa
    have h := block_error_le (measurement A a) A.accept ε hε m hmpos hlarge b hg
    rw [error_identity, ← hC a] at h
    exact h
  obtain ⟨W, B, hB⟩ := realize_repetitions C (2 * (d + 1))
    (majorityTest C.accept (d + 1))
  refine ⟨W, 2 * (d + 1) * (m * q), B, le_of_eq (by ring), ?_⟩
  intro a b hPa
  have he : (measurement C a).expect (fun s => indicator (C.accept s ≠ b)) ≤ 1 / 16 := by
    rw [error_identity, measurement_accept]
    exact hCerr a b hPa
  have h := majority_error_le (measurement C a) C.accept (d + 1) b he
  rw [error_identity, ← hB a] at h
  refine h.trans ?_
  rw [pow_succ]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) d]
