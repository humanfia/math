/-
Adapted from: here:o007
Original signed-word and marked-cut helpers written in this workspace by x0029/x0088.
-/

import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-! Finite cyclic coordinates for the block necklaces in Section 6. -/

namespace Submission.Lib.RankWordMatching

open Fin.NatCast

theorem finRotate_pow_apply {m : ℕ} (a : Fin m) (j : ℕ) :
    haveI := a.neZero
    (finRotate m ^ j) a = a + (j : Fin m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, ih]
    rw [add_assoc]
    congr 1
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_natCast, Fin.val_one']
    exact (Nat.add_mod j 1 m).symm

theorem finRotate_pow_val {m : ℕ} (a : Fin m) (j : ℕ) :
    ((finRotate m ^ j) a).val = (a.val + j) % m := by
  have := a.neZero
  rw [finRotate_pow_apply]
  simp only [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]

theorem rev_finRotate {m : ℕ} (a : Fin m) :
    (finRotate m a).rev = (finRotate m)⁻¹ a.rev := by
  cases m with
  | zero => exact Fin.elim0 a
  | succ m =>
    change (finRotate (m + 1) a).rev = (finRotate (m + 1)).symm a.rev
    rw [finRotate_apply, finRotate_symm_apply, ← Fin.last_sub, ← Fin.last_sub]
    abel

theorem rev_finRotate_pow {m : ℕ} (a : Fin m) (j : ℕ) :
    ((finRotate m ^ j) a).rev = ((finRotate m)⁻¹ ^ j) a.rev := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [pow_succ', Equiv.Perm.mul_apply, rev_finRotate, ih]

end Submission.Lib.RankWordMatching
