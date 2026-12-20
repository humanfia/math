import Mathlib
import ChallengeDeps
import Submission.Obl.last_block_window.Chain
set_option linter.unusedVariables false

/-!
# `Submission.last_block_window`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.last_block_window`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/last_block_window/`
belong to this obligation.
-/

open Submission.Obl.last_block_window

theorem Submission.last_block_window : ∀ (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ 2 * n) (c : ℕ → Imo2022P1.Row n) (T : ℕ), n ≤ k → (∀ t : ℕ, c (t + 1) = Imo2022P1.Row.operationOneBased hk1 hkn (c t)) → (∀ t : ℕ, T ≤ t → ((Imo2022P1.Row.chainRight (c t) ⟨k - 1, by omega⟩ : ℕ) = 2 * n - 1)) → (∀ t : ℕ, T ≤ t → ¬ (c t).leftmostNSame) → ∀ t : ℕ, T ≤ t → 2 * n - k + 1 ≤ 2 * n - ((Imo2022P1.Row.chainLeft (c t) ⟨k - 1, by omega⟩ : ℕ)) ∧ 2 * n - ((Imo2022P1.Row.chainLeft (c t) ⟨k - 1, by omega⟩ : ℕ)) < n := by
  intro n k hk1 hkn c T hnk hstep hlast hns t ht
  have hp : k - 1 < 2 * n := by omega
  change 2 * n - k + 1 ≤ 2 * n - ((c t).chainLeft (⟨k - 1, hp⟩ : Fin (2 * n)) : ℕ) ∧
    2 * n - ((c t).chainLeft (⟨k - 1, hp⟩ : Fin (2 * n)) : ℕ) < n
  -- The chain containing position `k - 1` starts at `chainLeft`, which is `≤ k - 1`.
  have hcl_le : ((c t).chainLeft (⟨k - 1, hp⟩ : Fin (2 * n)) : ℕ) ≤ k - 1 := by
    have h := chainLeft_le (c t) (⟨k - 1, hp⟩ : Fin (2 * n))
    rwa [Fin.le_def] at h
  constructor
  · -- Lower bound: `2n - chainLeft ≥ 2n - (k-1) = 2n - k + 1`.
    omega
  · by_contra hcon
    push Not at hcon
    -- From the hypothesis, the chain containing `k - 1` is the last chain.
    have hb : ((c t).chainRight (⟨k - 1, hp⟩ : Fin (2 * n)) : ℕ) = 2 * n - 1 := by
      simpa using hlast t ht
    -- Hence the first `2n - chainLeft` coins of `c (t+1)` all equal `c t (k-1)`.
    have hkey : ∀ j : Fin (2 * n), (j : ℕ) < n →
        c (t + 1) j = c t (⟨k - 1, hp⟩ : Fin (2 * n)) := by
      intro j hj
      have hjc : (j : ℕ) + ((c t).chainLeft (⟨k - 1, hp⟩ : Fin (2 * n)) : ℕ) < 2 * n := by
        omega
      have hstep' : c (t + 1)
          = (c t).move ((c t).chainLeft (⟨k - 1, hp⟩ : Fin (2 * n)))
              ((c t).chainRight (⟨k - 1, hp⟩ : Fin (2 * n))) := by
        rw [hstep t]
        rfl
      rw [hstep', move_apply_of_chainRight_eq_top hb hjc]
      apply eq_of_chainLeft_le_le_chainRight
      · exact fin_le_mk hjc (by omega)
      · exact fin_mk_le hjc (by omega)
    -- So `c (t+1)` has its leftmost `n` coins equal, contradicting `hns`.
    apply hns (t + 1) (by omega)
    intro j₁ j₂ hj₁ hj₂
    rw [hkey j₁ hj₁, hkey j₂ hj₂]
