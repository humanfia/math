-- Adapted from: here:o080
import Submission.Lib.GridMoveCalculus.EndExchange

namespace Submission.Lib.GridMoveCalculus

open Equiv Submission.Lib.RectangularDiagrams

/-- Old rank `x` is strictly between the old rank `a` and the point inserted
in the gap immediately before old rank `u`. -/
def betweenGap (a u x : ℕ) : Prop := (a < x ∧ x < u) ∨ (u ≤ x ∧ x < a)

private theorem outside_gap {a u x : ℕ} (h : ¬ betweenGap a u x) (hne : x ≠ a) :
    (skip u x < u ∧ skip u x < skip u a) ∨ (u < skip u x ∧ skip u a < skip u x) := by
  delta skip betweenGap at *
  split_ifs <;> omega

namespace Incidence

variable {C R : Type*} (D : Incidence C R) {n : ℕ+}

private theorem compatible_swap_pair (r : R ≃ Fin n.val) {a b : C}
    (h : D.weakCompatible r a b) : D.weakCompatible r b a := by
  rcases h with h | ⟨s,hs⟩
  · left
    delta compatible noninterleaved at *
    tauto
  · exact .inr ⟨!s, by simpa only [Bool.not_not] using hs.symm⟩

private theorem split_compatible [DecidableEq C] (s : Bool) (a i : C) (hi : i ≠ a)
    (r : R ≃ Fin n.val) (v : Fin (n.val+1))
    (clear : ∀ b, ¬ betweenGap (r (D.markRow s a)).val v.val (r (D.markRow b i)).val) :
    (D.split s a).weakCompatible (n := n+1) (insertRank r v) none (some i) := by
  let DD := D.split s a
  have special : DD.markRow s none = some (D.markRow s a) := by simp [DD,mark_split]
  have opposite : DD.markRow (!s) none = none := by simp [DD,mark_split_other]
  have keep (b : Bool) : DD.markRow b (some i) = some (D.markRow b i) := by
    rcases eq_or_ne b s with rfl | ne
    · simp [DD, mark_split, swap_apply_of_ne_of_ne (Option.some_ne_none _) (mt Option.some.inj hi)]
    · have he : b = !s := by cases b <;> cases s <;> simp_all
      subst b; simp [DD,mark_split_other]
  by_cases shared : D.markRow (!s) i = D.markRow s a
  · exact .inr ⟨s, by rw [special,keep,shared]⟩
  have neq (b : Bool) : D.markRow b i ≠ D.markRow s a := by
    rcases eq_or_ne b s with rfl | ne
    · exact (D.markRow b).injective.ne hi
    · have eq : b = !s := by cases b <;> cases s <;> simp_all
      exact eq ▸ shared
  have outside (b : Bool) := outside_gap (clear b) (fun e => neq b (r.injective (Fin.ext e)))
  apply Or.inl
  change DD.compatible _ _ _
  cases s <;> unfold compatible
  all_goals
    change noninterleaved (insertRank r v (DD.markRow true none)).val
      (insertRank r v (DD.markRow false none)).val (insertRank r v (DD.markRow true (some i))).val
      (insertRank r v (DD.markRow false (some i))).val
    simp only [Bool.not_false, Bool.not_true] at opposite
    simp only [special, opposite, keep, insertRank_some_val, insertRank_none]
    have := outside true
    have := outside false
    delta noninterleaved
    omega

/-- Replace a corner by three corners of any empty rectangle. Its boundary
may contain old marks; only marks strictly between both pairs of sides matter. -/
theorem split_empty_rectangle [DecidableEq C] (s : Bool) (a : C)
    (c : C ≃ Fin n.val) (r : R ≃ Fin n.val) (u v : Fin (n.val+1))
    (clear : ∀ i b, betweenGap (c a).val u.val (c i).val →
      ¬ betweenGap (r (D.markRow s a)).val v.val (r (D.markRow b i)).val) :
    Relation.EqvGen Move (D.grid c r)
      ((D.split s a).grid (n := n+1) (insertRank c u) (insertRank r v)) := by
  let w := if (c a).val < u.val then (c a).succ else (c a).castSucc
  have near : w.val = (c a).val ∨ w.val = (c a).val+1 := by
    unfold w; split <;> simp
  apply Relation.EqvGen.trans _ _ _ (D.split_with_adjacent_column s a c r w v near)
  apply (D.split s a).reorder_columns_with_ends
  have crossed (i : C) (inv :
      ((insertRank c w none < insertRank c w (some i)) ∧ (insertRank c u (some i) < insertRank c u none)) ∨
      ((insertRank c w (some i) < insertRank c w none) ∧ (insertRank c u none < insertRank c u (some i)))) :
      betweenGap (c a).val u.val (c i).val := by
    simp only [Fin.lt_def, insertRank_none, insertRank_some_val, skip] at inv
    dsimp only [w] at inv
    split at inv <;> simp only [Fin.val_succ, Fin.val_castSucc] at inv <;>
      split_ifs at inv <;> unfold betweenGap <;> omega
  have ok (i : C) (inside : betweenGap (c a).val u.val (c i).val) :
      (D.split s a).weakCompatible (n := n+1) (insertRank r v) none (some i) := by
    have hi : i ≠ a := by rintro rfl; unfold betweenGap at inside; omega
    exact D.split_compatible s a i hi r v (fun b => clear i b inside)
  rintro (_ | i) (_ | j) h k
  · exact (lt_irrefl _ h).elim
  · exact ok j (crossed j (.inl ⟨h,k⟩))
  · exact (D.split s a).compatible_swap_pair _ (ok i (crossed i (.inr ⟨h,k⟩)))
  · change w.succAbove (c i) < w.succAbove (c j) at h
    change u.succAbove (c j) < u.succAbove (c i) at k
    exact (lt_asymm ((Fin.strictMono_succAbove w).lt_iff_lt.mp h)
      ((Fin.strictMono_succAbove u).lt_iff_lt.mp k)).elim

end Incidence

end Submission.Lib.GridMoveCalculus

namespace Submission.Lib.GridMoveCalculus

open Equiv Submission.Lib.RectangularDiagrams Set

private theorem perm_eq_of_graph {n : ℕ} {p q : Equiv.Perm (Fin n)}
    (h : range (fun i => (i.val, (p i).val)) = range (fun i => (i.val, (q i).val))) : p = q := by
  apply Equiv.ext
  intro i
  have hit : (i.val,(p i).val) ∈ range (fun k : Fin n => (k.val,(q k).val)) := by
    rw [← h]
    exact ⟨i,rfl⟩
  obtain ⟨j,eq⟩ := hit
  have index : j = i := Fin.ext (congrArg Prod.fst eq)
  subst j
  exact Fin.ext (congrArg Prod.snd eq).symm

theorem eq_of_marks {G H : Grid} (size : G.size = H.size) (h : ∀ b, G.marks b = H.marks b) : G = H := by
  cases G with
  | mk m x o sep =>
    cases H with
    | mk n u v sep' =>
      change m = n at size
      subst n
      congr 1
      · exact perm_eq_of_graph (h true)
      · exact perm_eq_of_graph (h false)

/-- Read a grid as labeled incidence data with identity rankings. -/
def incidence (G : Grid) : Incidence G.Slot G.Slot := ⟨G.xRow, G.oRow, G.separate⟩

theorem grid_incidence (G : Grid) :
    (incidence G).grid (n := G.size) (Equiv.refl _) (Equiv.refl _) = G := rfl

/-- Empty-rectangle corner replacement directly on grid marks. The interior
test uses the old ranks and the two gaps in which the new levels are inserted. -/
theorem moves_of_empty_rectangle {G H : Grid} (s : Bool) (c r u v : ℕ)
    (size : H.size.val = G.size.val + 1) (hu : u ≤ G.size.val) (hv : v ≤ G.size.val)
    (hit : (c,r) ∈ G.marks s) (pattern : CornerMarks G H s c r u v)
    (clear : ∀ b (p : ℕ × ℕ), p ∈ G.marks b → betweenGap c u p.1 → ¬ betweenGap r v p.2) :
    Relation.EqvGen Move G H := by
  let D := incidence G
  let idRank := Equiv.refl G.Slot
  let U : Fin (G.size.val+1) := ⟨u,by omega⟩
  let V : Fin (G.size.val+1) := ⟨v,by omega⟩
  have repr (b : Bool) : G.marks b = range (fun a : G.Slot => (a.val, (D.markRow b a).val)) :=
    D.marks_grid (n := G.size) idRank idRank b
  rw [repr] at hit
  obtain ⟨a,eq⟩ := hit
  have ca : a.val = c := congrArg Prod.fst eq
  have ra : (D.markRow s a).val = r := congrArg Prod.snd eq
  subst c r
  let P := (D.split s a).grid (n := G.size+1) (insertRank idRank U) (insertRank idRank V)
  have shape : CornerMarks G P s a.val (D.markRow s a).val u v := D.split_marks s a idRank idRank U V
  have target : P = H := by
    apply eq_of_marks (Subtype.ext size.symm)
    intro b
    by_cases hb : b = s
    · subst b; exact shape.1.trans pattern.1.symm
    · have e : b = !s := by cases b <;> cases s <;> simp_all
      subst b; exact shape.2.trans pattern.2.symm
  rw [← target]
  apply D.split_empty_rectangle s a idRank idRank U V
  intro i b
  apply clear b (i.val, (D.markRow b i).val)
  rw [repr]
  exact ⟨i,rfl⟩

end Submission.Lib.GridMoveCalculus
