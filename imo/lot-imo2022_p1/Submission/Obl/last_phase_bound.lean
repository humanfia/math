import Mathlib
import ChallengeDeps
import Submission.Obl.last_block_window
import Submission.Obl.eventually_even_block_count
import Submission.Obl.rotation_period_sum
set_option linter.unusedVariables false

/-!
# `Submission.last_phase_bound`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.last_phase_bound`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/last_phase_bound/`
belong to this obligation.

The proof is a three-stage decomposition of the final phase:

* `Submission.last_block_window`: at every time `t ≥ T` the last chain has length
  between `2n-k+1` and `n`.
* `Submission.eventually_even_block_count`: from some time on the number of chains is a
  constant even `m ≥ 4` and the first and last coins of the row differ.
* `Submission.rotation_period_sum`: in that phase the `m` last-chain lengths over `m`
  consecutive steps sum to `2n`, hence `m * (2n-k+1) ≤ 2n`.

With `m ≥ 4` this gives `4 * (2n-k+1) ≤ 2n`, i.e. `3n ≤ 2(k-1)`, and the ceiling
division adjunction turns this into `3 * n ⌈/⌉ 2 < k`.
-/

theorem Submission.last_phase_bound : ∀ (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ 2 * n) (c : ℕ → Imo2022P1.Row n) (T : ℕ), n ≤ k → (∀ t : ℕ, c (t + 1) = Imo2022P1.Row.operationOneBased hk1 hkn (c t)) → (∀ t : ℕ, T ≤ t → ((Imo2022P1.Row.chainRight (c t) ⟨k - 1, by omega⟩ : ℕ) = 2 * n - 1)) → (∀ t : ℕ, T ≤ t → ¬ (c t).leftmostNSame) → 3 * n ⌈/⌉ 2 < k := by
  intro n k hk1 hkn c T hnk hstep hlast hns
  -- Every last chain at a time `t ≥ T` has length in `(2n-k, n)`.
  have hwin := Submission.last_block_window n k hk1 hkn c T hnk hstep hlast hns
  -- From some time on the number of chains is a constant even `m ≥ 4`, with the
  -- first and last coins different.
  obtain ⟨T', m, hTT', hm4, _hmeven, hbc, hends⟩ :=
    Submission.eventually_even_block_count n k hk1 hkn c T hnk hstep hlast hns
      (fun t ht => (hwin t ht).2)
  -- Over a full period the `m` last-chain lengths sum to `2n`.
  have hmul := Submission.rotation_period_sum n k hk1 hkn c T T' m hstep hlast hTT' hm4 hbc
    hends (fun t ht => (hwin t (le_trans hTT' ht)).1)
  have h4 : 4 * (2 * n - k + 1) ≤ 2 * n :=
    le_trans (Nat.mul_le_mul_right _ hm4) hmul
  -- `4 * (2n-k+1) ≤ 2n` gives `3n ≤ 2(k-1)`.
  have key : 3 * n ≤ 2 * (k - 1) := by omega
  have hceil : 3 * n ⌈/⌉ 2 ≤ k - 1 := by
    rw [ceilDiv_le_iff_le_mul (by norm_num : (0 : ℕ) < 2)]
    omega
  omega
