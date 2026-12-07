-- Adapted from: here:o011
import Submission.Lib.BraidBands.BandWords
import Submission.Lib.BraidBands.BandSelection

namespace Submission.Lib.BraidBands

open Equiv Equiv.Perm
open Submission.Lib.RibbonPresentation Submission.Lib.BraidLee

variable {n : ℕ}

def letterEnds (hn : 0 < n) (g : ℤ) : Fin n × Fin n :=
  (⟨(g.natAbs - 1) % n, Nat.mod_lt _ hn⟩, ⟨g.natAbs % n, Nat.mod_lt _ hn⟩)

def letterPerm (hn : 0 < n) (g : ℤ) : Perm (Fin n) :=
  swap (letterEnds hn g).1 (letterEnds hn g).2

/-- Maps bottom positions to top positions, so concatenation is multiplication
in the same order as the letters. -/
def wordPerm (hn : 0 < n) (w : List ℤ) : Perm (Fin n) := (w.map (letterPerm hn)).prod

@[local simp] theorem wordPerm_nil (hn : 0 < n) : wordPerm hn [] = 1 := rfl

@[local simp] theorem wordPerm_cons (hn : 0 < n) (g : ℤ) (w : List ℤ) :
    wordPerm hn (g :: w) = letterPerm hn g * wordPerm hn w := rfl

@[local simp] theorem wordPerm_append (hn : 0 < n) (u v : List ℤ) :
    wordPerm hn (u ++ v) = wordPerm hn u * wordPerm hn v := by simp [wordPerm]

@[local simp] theorem letterPerm_neg (hn : 0 < n) (g : ℤ) :
    letterPerm hn (-g) = letterPerm hn g := by simp [letterPerm, letterEnds]

@[local simp] theorem letterPerm_inv (hn : 0 < n) (g : ℤ) :
    (letterPerm hn g)⁻¹ = letterPerm hn g := swap_inv _ _

@[local simp] theorem wordPerm_inverse (hn : 0 < n) (w : List ℤ) :
    wordPerm hn (inverseWord w) = (wordPerm hn w)⁻¹ := by
  induction w with
  | nil => simp [inverseWord]
  | cons g w ih => simp [inverseWord_cons, ih]

def Band.ends (B : Band) (hn : 0 < n) : Fin n × Fin n :=
  ((wordPerm hn B.path) (letterEnds hn B.crossing).1,
   (wordPerm hn B.path) (letterEnds hn B.crossing).2)

theorem wordPerm_band (hn : 0 < n) (B : Band) :
    wordPerm hn B.word = swap (B.ends hn).1 (B.ends hn).2 := by
  simp [Band.word, Band.ends, swap_apply_apply, letterPerm, mul_assoc]

theorem wordPerm_afterBands (hn : 0 < n) (w : List ℤ) (L : List Band) :
    wordPerm hn (w ++ L.flatMap Band.word) =
      afterBands (wordPerm hn w) (fun B : Band => B.ends hn) L := by
  induction L generalizing w with
  | nil => simp [afterBands]
  | cons B L ih =>
    rw [List.flatMap_cons, ← List.append_assoc, ih, wordPerm_append, wordPerm_band]
    rfl

theorem endPos_single (hn : 0 < n) {g : ℤ} (hg : 0 < g.natAbs ∧ g.natAbs < n) (p : Fin n) :
    endPos [g] (p.val + 1) = (letterPerm hn g p).val + 1 := by
  let i := (letterEnds hn g).1
  let j := (letterEnds hn g).2
  have hi : i.val + 1 = g.natAbs := by
    dsimp [i, letterEnds]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hj : j.val = g.natAbs := Nat.mod_eq_of_lt hg.2
  change (if p.val + 1 = g.natAbs then g.natAbs + 1 else
    if p.val + 1 = g.natAbs + 1 then g.natAbs else p.val + 1) = (swap i j p).val + 1
  by_cases h₁ : p = i
  · subst p
    rw [swap_apply_left, hi, hj, ite_eq_left rfl]
  by_cases h₂ : p = j
  · subst p
    rw [swap_apply_right, hi, hj]
    simp
  have h₁' : p.val + 1 ≠ g.natAbs := fun e => h₁ (Fin.ext (by omega))
  have h₂' : p.val + 1 ≠ g.natAbs + 1 := fun e => h₂ (Fin.ext (by omega))
  rw [ite_eq_right h₁', ite_eq_right h₂', swap_apply_of_ne_of_ne h₁ h₂]

theorem endPos_eq_perm (hn : 0 < n) (w : List ℤ) (hw : WordValid n w) (p : Fin n) :
    endPos w (p.val + 1) = ((wordPerm hn w)⁻¹ p).val + 1 := by
  induction w generalizing p with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := wordValid_cons.mp hw
    change endPos w (endPos [g] (p.val + 1)) = _
    rw [endPos_single hn hg, ih hw, wordPerm_cons, mul_inv_rev, letterPerm_inv, mul_apply]

theorem endPos_iterate (hn : 0 < n) (w : List ℤ) (hw : WordValid n w) (k : ℕ) (p : Fin n) :
    (endPos w)^[k] (p.val + 1) = (((wordPerm hn w)⁻¹ ^ k) p).val + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, endPos_eq_perm hn w hw, pow_succ', mul_apply]

theorem all_sameCycle_iff (hn : 0 < n) (w : List ℤ) (hw : WordValid n w) :
    (∀ x y, (wordPerm hn w).SameCycle x y) ↔
      ∀ p : ℕ, 1 ≤ p → p ≤ n → ∃ k : ℕ, (endPos w)^[k] 1 = p := by
  let first : Fin n := ⟨0, hn⟩
  constructor
  · intro h p hp hpn
    let q : Fin n := ⟨p-1, by omega⟩
    obtain ⟨k, hk⟩ := (sameCycle_inv.mpr (h first q)).exists_nat_pow_eq
    refine ⟨k, ?_⟩
    change (endPos w)^[k] (first.val + 1) = p
    rw [endPos_iterate hn w hw, hk]
    exact Nat.sub_add_cancel hp
  · intro h
    suffices hr : ∀ p : Fin n, (wordPerm hn w).SameCycle first p from
      fun x y => (hr x).symm.trans (hr y)
    intro p
    obtain ⟨k, hk⟩ := h (p.val + 1) (by omega) p.isLt
    change (endPos w)^[k] (first.val + 1) = _ at hk
    rw [endPos_iterate hn w hw] at hk
    exact sameCycle_inv.mp ⟨(k : ℤ), by rw [zpow_natCast]; exact Fin.ext (Nat.add_right_cancel hk)⟩

end Submission.Lib.BraidBands
