/-
Adapted from: here:o007
Original signed-word and marked-cut helpers written in this workspace by x0029/x0088.
-/

import Mathlib.Data.List.Rotate
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-! Reading a cyclically ordered list along its port permutation. -/

namespace Submission.Lib.RankWordMatching

variable {D : Type*}

theorem rotate_map_pow (R : List D) (ρ : Equiv.Perm D)
    (hρ : R.rotate 1 = R.map ρ) (j : ℕ) : R.rotate j = R.map (ρ ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_comm j 1, ← List.rotate_rotate, hρ, ← List.map_rotate, ih, List.map_map]
    congr 1
    funext a
    simp only [Nat.add_comm 1 j, pow_succ', Equiv.Perm.mul_apply, Function.comp_apply]

theorem rotate_preserves_port_order (R : List D) (ρ : Equiv.Perm D)
    (hρ : R.rotate 1 = R.map ρ) (start : ℕ) :
    (R.rotate start).rotate 1 = (R.rotate start).map ρ := by
  rw [List.map_rotate, ← hρ]
  simp only [List.rotate_rotate, Nat.add_comm]

theorem getElem_eq_port_pow (R : List D) (ρ : Equiv.Perm D)
    (hρ : R.rotate 1 = R.map ρ) (a : D) (ha : R.head? = some a)
    (j : ℕ) (hj : j < R.length) : R[j] = (ρ ^ j) a := by
  have hh := congrArg List.head? (rotate_map_pow R ρ hρ j)
  rw [List.head?_rotate hj, List.head?_map, ha] at hh
  simpa only [List.getElem?_eq_getElem hj, Option.map_some, Option.some_inj] using hh

theorem reverse_port_order (R : List D) (ρ : Equiv.Perm D)
    (hρ : R.rotate 1 = R.map ρ) : R.reverse.rotate 1 = R.reverse.map (fun a => ρ.symm a) := by
  cases R with
  | nil => simp
  | cons a R =>
    cases R with
    | nil =>
      have hf : ρ a = a := by simpa using hρ.symm
      have hi : ρ.symm a = a := ρ.symm_apply_eq.mpr hf.symm
      simp [hi]
    | cons b R =>
      let S := a :: b :: R
      have hlen : 1 < S.length := by simp [S]
      have hrot : S.reverse.rotate (S.length - 1) = (S.rotate 1).reverse := by
        rw [List.reverse_rotate, Nat.mod_eq_of_lt hlen]
      change S.reverse.rotate 1 = S.reverse.map (fun a => ρ.symm a)
      apply List.rotate_injective (S.length - 1)
      change (S.reverse.rotate 1).rotate (S.length - 1) =
        (S.reverse.map (fun a => ρ.symm a)).rotate (S.length - 1)
      rw [List.rotate_rotate, Nat.add_sub_cancel' (by omega)]
      have hrev : S.reverse.length = S.length := List.length_reverse
      conv_lhs => rw [← hrev, List.rotate_length]
      rw [← List.map_rotate, hrot]
      rw [show S.rotate 1 = S.map ρ from hρ]
      rw [List.map_reverse, List.map_map]
      simp

end Submission.Lib.RankWordMatching
