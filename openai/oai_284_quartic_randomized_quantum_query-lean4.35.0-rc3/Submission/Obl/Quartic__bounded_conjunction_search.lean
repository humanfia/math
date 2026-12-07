import Mathlib
import ChallengeDeps
import Submission.Obl.Quartic__coherent_uniform_tests
import Submission.Obl.Quartic__amplify_subsampling
import Submission.Obl.Quartic__bounded_conjunction_search.Probability
import Submission.Obl.Quartic__bounded_conjunction_search.Repeat
import Submission.Obl.Quartic__bounded_conjunction_search.Bounds

set_option linter.unusedVariables false

open QueryComplexity
open Submission.Obl.Quartic__bounded_conjunction_search

theorem Submission.Quartic.bounded_conjunction_search : ∃ C : ℕ, 1 ≤ C ∧ ∀ (n k d a : ℕ) (tests : Fin k → QueryComplexity.DecisionTree n), 1 ≤ n → 1 ≤ k → (∀ j, (tests j).depth ≤ d) → ∃ (w q : ℕ) (A : QueryComplexity.QuantumAlgorithm n w q), (q : ℝ) ≤ (C : ℝ) * (d + 1 : ℝ) * Real.sqrt (k : ℝ) * (a + 1 : ℝ) ∧ (∀ x : Fin n → Bool, (∀ j, (tests j).eval x = true) → A.acceptProb x = 1) ∧ (∀ x : Fin n → Bool, (∃ j, (tests j).eval x = false) → A.acceptProb x ≤ (1 / 4 : ℝ) ^ a) := by
  classical
  obtain ⟨K, hK, amplify⟩ := Submission.Quartic.amplify_subsampling
  obtain ⟨L, hL, repeatTrials⟩ := independent_repetition
  refine ⟨L * (12 * K + 1) + 1, by omega, ?_⟩
  intro n k d a tests hn hk hdepth
  obtain ⟨w, A, hA⟩ := Submission.Quartic.coherent_uniform_tests n k d tests hn hk hdepth
  obtain ⟨W, q, B, sample, hq, law⟩ :=
    amplify n w (2 * d) (k + 1) 1 hn (by omega) (by decide) A (fun _ => 0)
  let V := retag B (fun s => decide (sample s = none))
  have hV : ∀ x, V.acceptProb x = ∑ s, if sample s = none then
      Complex.normSq (B.finalState x s) else 0 := by
    intro x
    simp [V, QuantumAlgorithm.acceptProb]
  have hpass : ∀ x, (∀ j, (tests j).eval x = true) → V.acceptProb x = 1 := by
    intro x hx
    have hp : A.acceptProb x = 0 := by simp [hA, hx]
    rw [hV]
    apply option_none_mass _ sample (fun s => Complex.normSq_nonneg _) (finalState_normalized B x)
    intro i
    simpa [hp] using (law x).1 i
  have hfail : ∀ x, (∃ j, (tests j).eval x = false) → V.acceptProb x ≤ 1 / 1000 := by
    intro x hx
    obtain ⟨j, hj⟩ := hx
    have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hsum : (1 : ℝ) ≤ ∑ j : Fin k, if (tests j).eval x = false then (1 : ℝ) else 0 := by
      have hh := Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin k => if (tests j).eval x = false then (1 : ℝ) else 0)
        (fun j _ => by split <;> norm_num) (Finset.mem_univ j)
      simpa [hj] using hh
    have hprob : 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ A.acceptProb x := by
      rw [hA]
      calc
        1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤ 1 / (k : ℝ) := by
          apply one_div_le_one_div_of_le hkR
          push_cast
          linarith
        _ ≤ _ := div_le_div_of_nonneg_right hsum (le_of_lt hkR)
    simpa only [hV, Nat.cast_one, mul_one] using (law x).2 hprob
  obtain ⟨W', Q, C, hQ, hC⟩ := repeatTrials n W q a V hn
  refine ⟨W', Q, C, total_cost K L k d a q Q hk (by simpa using hq) hQ, ?_, ?_⟩
  · intro x hx
    simp [hC, hpass x hx]
  · intro x hx
    rw [hC]
    calc
      V.acceptProb x ^ a ≤ (1 / 1000 : ℝ) ^ a :=
        pow_le_pow_left₀ (acceptProb_nonneg V x) (hfail x hx) a
      _ ≤ (1 / 4 : ℝ) ^ a := pow_le_pow_left₀ (by norm_num) (by norm_num) a
