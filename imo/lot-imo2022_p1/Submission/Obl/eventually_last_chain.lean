import Mathlib
import ChallengeDeps
import Submission.Obl.eventually_last_chain.Basic
set_option linter.unusedVariables false

/-!
# `Submission.eventually_last_chain`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.eventually_last_chain`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/eventually_last_chain/`
belong to this obligation.
-/

namespace Submission

open Imo2022P1

theorem eventually_last_chain :
    ∀ (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ 2 * n) (c : Imo2022P1.Row n), n ≤ k →
      Imo2022P1.Row.valid c →
      (∀ i : ℕ, ¬ (((Imo2022P1.Row.operationOneBased hk1 hkn)^[i]) c).leftmostNSame) →
      ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        ((Imo2022P1.Row.chainRight (((Imo2022P1.Row.operationOneBased hk1 hkn)^[t]) c)
          ⟨k - 1, by omega⟩ : ℕ) = 2 * n - 1) := by
  intro n k hk1 hkn c hnk hvalid hnever
  have hn : 0 < n := by omega
  let f : ℕ → Row n := fun t => ((Row.operationOneBased hk1 hkn)^[t]) c
  have hfsucc : ∀ t, f (t + 1) = Row.operationOneBased hk1 hkn (f t) := by
    intro t
    exact Function.iterate_succ_apply' _ _ _
  let m : ℕ → ℕ := fun t => Submission.Obl.eventually_last_chain.numRuns (List.ofFn (f t))
  have hstep : ∀ t, m (t + 1) ≤ m t := by
    intro t
    have hpos : 0 < ((f t).chainLeft ⟨k - 1, by omega⟩).val :=
      Submission.Obl.eventually_last_chain.chainLeft_pos_of (f t) hn hk1 hkn hnk (hnever t)
    have h := Submission.Obl.eventually_last_chain.operation_numRuns_le (f t) hn
      ⟨k - 1, by omega⟩ hpos
    show Submission.Obl.eventually_last_chain.numRuns (List.ofFn (f (t + 1))) ≤
      Submission.Obl.eventually_last_chain.numRuns (List.ofFn (f t))
    rw [hfsucc t]
    exact h
  have hanti : Antitone m := antitone_nat_of_succ_le hstep
  obtain ⟨T, hT⟩ := WellFoundedLT.antitone_chain_condition hanti
  refine ⟨T, fun t ht => ?_⟩
  by_contra hcon
  have hval : ((Row.chainRight (f t) ⟨k - 1, by omega⟩).val) ≠ 2 * n - 1 := hcon
  have hlast : ((Row.chainRight (f t) ⟨k - 1, by omega⟩).val) + 1 < 2 * n := by
    have his := (Row.chainRight (f t) ⟨k - 1, by omega⟩).isLt
    omega
  have hpos : 0 < ((f t).chainLeft ⟨k - 1, by omega⟩).val :=
    Submission.Obl.eventually_last_chain.chainLeft_pos_of (f t) hn hk1 hkn hnk (hnever t)
  have hlt : m (t + 1) < m t := by
    have h := Submission.Obl.eventually_last_chain.operation_numRuns_lt (f t) hn
      ⟨k - 1, by omega⟩ hpos hlast
    show Submission.Obl.eventually_last_chain.numRuns (List.ofFn (f (t + 1))) <
      Submission.Obl.eventually_last_chain.numRuns (List.ofFn (f t))
    rw [hfsucc t]
    exact h
  have heq : m (t + 1) = m t := by
    rw [← hT (t + 1) (by omega), hT t ht]
  omega

