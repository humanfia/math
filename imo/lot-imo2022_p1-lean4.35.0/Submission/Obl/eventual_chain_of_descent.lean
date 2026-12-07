import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.eventual_chain_of_descent`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.eventual_chain_of_descent`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/eventual_chain_of_descent/`
belong to this obligation.
-/

theorem Submission.eventual_chain_of_descent : ∀ (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ 2 * n) (g : ℕ → Imo2022P1.Row n), (∀ t : ℕ, (Imo2022P1.Row.chainRight (g t) ⟨k - 1, by omega⟩).val = 2 * n - 1 → ((List.ofFn (g (t + 1))).destutter (fun x y => x ≠ y)).length ≤ ((List.ofFn (g t)).destutter (fun x y => x ≠ y)).length) → (∀ t : ℕ, (Imo2022P1.Row.chainRight (g t) ⟨k - 1, by omega⟩).val ≠ 2 * n - 1 → ((List.ofFn (g (t + 1))).destutter (fun x y => x ≠ y)).length < ((List.ofFn (g t)).destutter (fun x y => x ≠ y)).length) → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ((Imo2022P1.Row.chainRight (g t) ⟨k - 1, by omega⟩ : ℕ) = 2 * n - 1) := by
  intro n k hk1 hkn g hnoninc hstrict
  classical
  -- The block count of the `t`-th row.
  let f : ℕ → ℕ := fun t => ((List.ofFn (g t)).destutter (fun x y => x ≠ y)).length
  -- It is nonincreasing: it does not increase when the chain is the last one, and
  -- strictly decreases otherwise.
  have hanti : Antitone f := by
    refine antitone_nat_of_succ_le (fun t => ?_)
    by_cases h : (Imo2022P1.Row.chainRight (g t) ⟨k - 1, by omega⟩).val = 2 * n - 1
    · exact hnoninc t h
    · exact le_of_lt (hstrict t h)
  -- A nonincreasing sequence of naturals is eventually constant.
  obtain ⟨T, hT⟩ := WellFoundedLT.antitone_chain_condition hanti
  refine ⟨T, fun t ht => ?_⟩
  by_contra hne
  -- At a time when the chain is not the last one, the block count strictly decreases,
  -- contradicting the constancy past `T`.
  have hlt : f (t + 1) < f t := hstrict t hne
  have heq : f (t + 1) = f t := by
    rw [← hT (t + 1) (by omega), ← hT t ht]
  omega
