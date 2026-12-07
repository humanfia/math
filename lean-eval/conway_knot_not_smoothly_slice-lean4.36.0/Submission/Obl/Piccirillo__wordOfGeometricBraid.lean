import Mathlib
import ChallengeDeps
import Submission.Lib.BraidBands
import Submission.Lib.DiskMeridians
import Submission.Obl.Piccirillo__wordOfGeometricBraid.Generation
import Submission.Obl.Piccirillo__wordOfGeometricBraid.WordSubgroup
set_option linter.unusedVariables false

open Submission.Obl.Piccirillo__distinguishedMeridiansOfPuncturedDisk.Meridians
  (comparePaths reverse_trans reverse_reverse)
open Submission.Obl.Piccirillo__wordOfGeometricBraid
open Submission.Lib.DiskMeridians

theorem Submission.Piccirillo.wordOfGeometricBraid : ∀ (n : ℕ), 0 < n → ∀ (A : Submission.Lib.DiskMeridians.PositiveLoops n) (b : Submission.Lib.DiskMeridians.GeometricBraid n), ∃ w : List ℤ, Submission.Lib.BraidBands.WordValid n w ∧ Submission.Lib.DiskMeridians.PositiveLoops.wordClass A w = b := by
  intro n hn A b
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    apply generate_of_adjacent_changes (wordSubgroup A) _ b
    intro u hu k diff
    rcases lt_or_gt_of_ne diff with below | above
    · let v := u ∘ adjacent k
      have hv : Admissible v := hu.swap k diff
      have up : (v k.succ).im < (v k.castSucc).im := by
        simpa [v, adjacent] using below
      have positive := loop_mem_wordSubgroup A (k.val+1) ⟨Nat.succ_pos _, Nat.succ_lt_succ k.isLt⟩
      rw [← reference_exchange A k, ← exchange_to_model v hv k up] at positive
      let K := confOf u hu.injective
      have pv : Set.range v = (K.val : Set ℂ) := (adjacent k).surjective.range_comp u
      rw [← exchange_at v hv pv k up.ne'] at positive
      have unswap : v ∘ adjacent k = u := by funext i; simp [v, adjacent]
      have same_route {w : Fin (n+1) → ℂ} (hw : w = u) (adm : Admissible w)
          (pts : Set.range w = (K.val : Set ℂ)) : access w adm pts = access u hu (K := K) rfl := by
        subst w
        rfl
      rw [same_route unswap] at positive
      rw [← exchange_at u hu (K := K) rfl k diff]
      have inverse := (wordSubgroup A).inv_mem positive
      simpa [FundamentalGroup.inv_def, comparePaths, reverse_trans, reverse_reverse] using inverse
    · rw [exchange_to_model u hu k above, reference_exchange A k]
      exact loop_mem_wordSubgroup A _ _
