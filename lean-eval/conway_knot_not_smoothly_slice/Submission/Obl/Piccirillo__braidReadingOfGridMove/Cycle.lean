import Submission.Obl.Piccirillo__braidReadingOfGridMove.Basic

namespace Submission.Obl.Piccirillo__braidReadingOfGridMove

open Submission.Lib.RectangularDiagrams Submission.Lib.ArtinMarkov

def shift (n : ℕ+) (k : ℕ) : Equiv.Perm (Fin n.val) :=
  Equiv.addRight (⟨k % n.val, Nat.mod_lt _ n.property⟩ : Fin n.val)

theorem shift_val (n : ℕ+) (k : ℕ) (i : Fin n.val) :
    (shift n k i).val = (i.val+k) % n.val := by
  change (i.val + k % n.val) % n.val = _
  simp

def inArc (a b j : ℕ) : Prop :=
  if a < b then a < j ∧ j ≤ b else a < j ∨ j ≤ b

theorem active_iff (G : Grid) (j : ℕ) (r : G.Slot) :
    r ∈ G.active j ↔ inArc (G.xRow.symm r).val (G.oRow.symm r).val j := by
  simp [Grid.active, inArc]

theorem arc_shift (n : ℕ+) (a b c : Fin n.val) (k : ℕ) :
    inArc (shift n k a).val (shift n k b).val (shift n k c).val ↔ inArc a.val b.val c.val := by
  let d := k % n.val
  have hd : d < n.val := Nat.mod_lt _ n.property
  have step (j : Fin n.val) : (shift n k j).val =
      if j.val + d < n.val then j.val + d else j.val + d - n.val := by
    change (j.val+d) % n.val = _
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [step, step, step]
  unfold inArc
  split_ifs <;> omega

def colShift (G : Grid) (k : ℕ) := reindex G (shift G.size k) (Equiv.refl _)

theorem colShift_active (G : Grid) (k : ℕ) (c : G.Slot) :
    (colShift G k).active (shift G.size k c).val = G.active c.val := by
  ext r
  exact (active_iff _ _ _).trans ((arc_shift G.size (G.xRow.symm r) (G.oRow.symm r) c k).trans
    (active_iff G _ r).symm)

theorem colShift_word (G : Grid) (k : ℕ) (c : G.Slot) :
    (colShift G k).columnWord (shift G.size k c) = G.columnWord c := by
  let t := shift G.size k
  have ho : (colShift G k).oRow (t c) = G.oRow c :=
    congrArg G.oRow (t.symm_apply_apply c)
  have hx : (colShift G k).xRow (t c) = G.xRow c :=
    congrArg G.xRow (t.symm_apply_apply c)
  change (colShift G k).columnWord (t c) = _
  simp only [Grid.columnWord, Grid.rank, ho, hx, colShift_active, t]
  rfl

theorem colShift_related (G : Grid) (k : ℕ) : Related G.value (colShift G k).value := by
  let H := colShift G k
  let n : ℕ+ := ⟨G.index,G.index_pos⟩
  let c : G.Slot := ⟨0,G.size.property⟩
  have hi : H.index = n.val := by
    rw [← H.active_card (shift G.size k c).val (Fin.isLt _).le, colShift_active]
    rfl
  rw [grid_value G n rfl, grid_value H n hi]
  apply related_conj
  have he : (factors n.val H).rotate k = factors n.val G := by
    apply List.ext_getElem
    · simp [factors, H, colShift, reindex]
    · intro i hi hj
      have hi' : i < G.size.val := by simpa [factors] using hj
      have hw := colShift_word G k ⟨i,hi'⟩
      simp only [List.getElem_rotate, factors, List.length_ofFn, List.getElem_ofFn]
      apply congrArg (word n.val)
      refine Eq.trans (congrArg H.columnWord (Fin.ext ?_)) hw
      exact (shift_val G.size k ⟨i,hi'⟩).symm
  rw [← he]
  exact (conj_rotate _ k).symm

theorem column_cycle (G H : Grid) (k : ℕ) (hs : H.size = G.size) (hm : ∀ b, H.marks b =
    (fun p : ℕ × ℕ => ((p.1+k)%G.size.val,p.2)) '' G.marks b) : Related G.value H.value := by
  have h : H = colShift G k := marks_ext hs (fun b => (hm b).trans
    (reindex_marks G _ (Equiv.refl _) (fun j => (j+k)%G.size.val) id (shift_val G.size k) (fun _ => rfl) b).symm)
  exact h ▸ colShift_related G k

end Submission.Obl.Piccirillo__braidReadingOfGridMove
