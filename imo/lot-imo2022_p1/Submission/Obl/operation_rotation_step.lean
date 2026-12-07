import Mathlib
import ChallengeDeps
import Submission.Obl.last_block_window
set_option linter.unusedVariables false

/-!
# `Submission.operation_rotation_step`

If the chain containing `p` ends at the last position and does not start at position `0`,
then moving it to the front is the cyclic rotation by the chain start, the rotated row has
different end coins, and the chain start is a genuine chain start.

The chain API lemmas of `Submission.Obl.last_block_window` (`chainLeft_mem`, `chainLeft_le`,
`chainRight_mem`) are imported from lib; the rotation computation and the two end-coin
statements are proved here.
-/

namespace Submission.Obl.operation_rotation_step

open Imo2022P1
open scoped Finset

variable {n : ℕ}

/-- The left end of the chain containing `p`, when it is not `0`, is a genuine chain start:
the coin before it differs from the coin at it. -/
lemma chainLeft_ne_pred (c : Row n) (p : Fin (2 * n))
    (hne : (c.chainLeft p : ℕ) ≠ 0) (h : (c.chainLeft p : ℕ) - 1 < 2 * n) :
    c ⟨(c.chainLeft p : ℕ) - 1, h⟩ ≠ c (c.chainLeft p) := by
  intro heq
  -- `chainLeft p ≤ p`, and all coins from `chainLeft p` to `p` equal `c p`.
  have ha_le : (c.chainLeft p : ℕ) ≤ (p : ℕ) :=
    Fin.le_def.mp (Submission.Obl.last_block_window.chainLeft_le c p)
  have ha_pos : 1 ≤ (c.chainLeft p : ℕ) := by omega
  have hca : c (c.chainLeft p) = c p :=
    (Submission.Obl.last_block_window.chainLeft_mem c p).2 (c.chainLeft p) le_rfl
      (Submission.Obl.last_block_window.chainLeft_le c p)
  -- `chainLeft p - 1` also satisfies the defining property of `chainLeft p`.
  have hmem : (⟨(c.chainLeft p : ℕ) - 1, h⟩ : Fin (2 * n)) ∈
      (Finset.Iic p).filter (fun j : Fin (2 * n) => ∀ i, j ≤ i → i ≤ p → c i = c p) := by
    rw [Finset.mem_filter, Finset.mem_Iic]
    constructor
    · exact Fin.le_def.mpr (by show (c.chainLeft p : ℕ) - 1 ≤ (p : ℕ); omega)
    · intro i hi1 hi2
      rcases lt_or_eq_of_le hi1 with hlt | heqi
      · -- `i` is strictly after `chainLeft p - 1`, hence at least `chainLeft p`.
        have hge : (c.chainLeft p : ℕ) ≤ (i : ℕ) := by
          have hlt' : (c.chainLeft p : ℕ) - 1 < (i : ℕ) := by
            simpa only [Fin.val_mk] using Fin.lt_def.mp hlt
          omega
        exact (Submission.Obl.last_block_window.chainLeft_mem c p).2 i
          (Fin.le_def.mpr hge) hi2
      · -- `i = chainLeft p - 1`, where the coin equals `c (chainLeft p) = c p`.
        rw [← heqi]
        exact heq.trans hca
  -- Minimality of `chainLeft p` is contradicted by the smaller admissible position.
  have hmin : c.chainLeft p ≤ (⟨(c.chainLeft p : ℕ) - 1, h⟩ : Fin (2 * n)) :=
    Finset.min'_le _ _ hmem
  have hle : (c.chainLeft p : ℕ) ≤ (c.chainLeft p : ℕ) - 1 := by
    simpa using Fin.le_def.mp hmin
  omega

/-- When the chain containing `p` ends at the last position, the operation is the cyclic
rotation by the chain start, at the level of single positions. -/
lemma operation_apply (hn : 0 < n) (c : Row n) (p : Fin (2 * n))
    (hlast : (c.chainRight p : ℕ) = 2 * n - 1) (i : Fin (2 * n)) :
    c.operation p i
      = c ⟨((i : ℕ) + (c.chainLeft p : ℕ)) % (2 * n), Nat.mod_lt _ (by omega)⟩ := by
  have hb : ¬ (c.chainRight p < i) := by
    rw [Fin.lt_def]
    have := i.isLt
    omega
  have hb1 : (c.chainRight p : ℕ) + 1 = 2 * n := by omega
  simp only [Row.operation, Row.move, ite_eq_right hb, hb1]

/-- The first coin of the rotated row is the coin at the chain start. -/
lemma operation_zero_apply (hn : 0 < n) (c : Row n) (p : Fin (2 * n))
    (hlast : (c.chainRight p : ℕ) = 2 * n - 1) :
    c.operation p ⟨0, by omega⟩ = c (c.chainLeft p) := by
  rw [operation_apply hn c p hlast]
  have hval : ((0 : ℕ) + (c.chainLeft p : ℕ)) % (2 * n) = (c.chainLeft p : ℕ) := by
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt (c.chainLeft p).isLt
  exact congrArg c (Fin.ext hval)

/-- The last coin of the rotated row is the coin just before the chain start. -/
lemma operation_top_apply (hn : 0 < n) (c : Row n) (p : Fin (2 * n))
    (hlast : (c.chainRight p : ℕ) = 2 * n - 1) (hne : (c.chainLeft p : ℕ) ≠ 0)
    (h : 2 * n - 1 < 2 * n) :
    c.operation p ⟨2 * n - 1, h⟩
      = c ⟨(c.chainLeft p : ℕ) - 1, by have := (c.chainLeft p).isLt; omega⟩ := by
  rw [operation_apply hn c p hlast]
  have hval : ((2 * n - 1 : ℕ) + (c.chainLeft p : ℕ)) % (2 * n)
      = (c.chainLeft p : ℕ) - 1 := by
    have hkey : 2 * n - 1 + (c.chainLeft p : ℕ)
        = ((c.chainLeft p : ℕ) - 1) + 2 * n := by omega
    rw [hkey, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by have := (c.chainLeft p).isLt; omega)
  exact congrArg c (Fin.ext hval)

end Submission.Obl.operation_rotation_step

theorem Submission.operation_rotation_step : ∀ (n : ℕ) (c : Imo2022P1.Row n) (p : Fin (2 * n)) (hn : 0 < n) (hlast : ((Imo2022P1.Row.chainRight c p : ℕ) = 2 * n - 1)) (hne : (Imo2022P1.Row.chainLeft c p : ℕ) ≠ 0), (Imo2022P1.Row.operation p c = fun i : Fin (2 * n) => c ⟨((i : ℕ) + (Imo2022P1.Row.chainLeft c p : ℕ)) % (2 * n), Nat.mod_lt _ (by omega)⟩) ∧ ((Imo2022P1.Row.operation p c) ⟨0, by omega⟩ ≠ (Imo2022P1.Row.operation p c) ⟨2 * n - 1, by omega⟩) ∧ (c ⟨(Imo2022P1.Row.chainLeft c p : ℕ) - 1, by omega⟩ ≠ c (Imo2022P1.Row.chainLeft c p)) := by
  intro n c p hn hlast hne
  refine ⟨?_, ?_, ?_⟩
  · funext i
    exact Submission.Obl.operation_rotation_step.operation_apply hn c p hlast i
  · intro heq
    have h0 := Submission.Obl.operation_rotation_step.operation_zero_apply hn c p hlast
    have htop := Submission.Obl.operation_rotation_step.operation_top_apply hn c p hlast hne
      (by omega)
    have hpred := Submission.Obl.operation_rotation_step.chainLeft_ne_pred c p hne (by omega)
    exact hpred (h0.symm.trans (heq.trans htop)).symm
  · exact Submission.Obl.operation_rotation_step.chainLeft_ne_pred c p hne (by omega)
