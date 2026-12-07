import Submission.Obl.Piccirillo__braidReadingOfGridMove.Columns
import Submission.Obl.Piccirillo__braidReadingOfGridMove.Rows
import Submission.Obl.Piccirillo__braidReadingOfGridMove.Exchange

namespace Submission.Obl.Piccirillo__braidReadingOfGridMove.RowCut

open Submission.Lib.RectangularDiagrams

def translate (N k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1, (p.2 + k) % N)

theorem rowShift_marks (G : Grid) (k : ℕ) (b : Bool) :
    (rowShift G k).marks b = translate G.size.val k '' G.marks b :=
  reindex_marks G (Equiv.refl _) (shift G.size k) id (fun a => (a+k)%G.size.val)
    (fun _ => rfl) (shift_val G.size k) b

/-- Identify a row relabeling given by the column marks of the transpose. -/
private theorem of_transpose_marks (G H : Grid) (s : Equiv.Perm G.Slot) (f : ℕ → ℕ)
    (hf : ∀ a, (s a).val = f a.val) (hs : H.size = G.size)
    (hm : ∀ b, H.transpose.marks b = (fun p : ℕ × ℕ => (f p.1,p.2)) '' G.transpose.marks b) :
    H = reindex G (Equiv.refl _) s := by
  apply transpose_inj
  apply marks_ext (G := reindex G.transpose s (Equiv.refl _)) (H := H.transpose) hs
  exact fun b => (hm b).trans (reindex_marks G.transpose s (Equiv.refl _) f id hf
    (fun _ => rfl) b).symm

private theorem commute (G H : Grid) (i j : G.Slot) (adj : i.val + 1 = j.val)
    (ord : noninterleaved (G.xRow.symm i).val (G.oRow.symm i).val
      (G.xRow.symm j).val (G.oRow.symm j).val) (hs : H.size = G.size)
    (hm : ∀ b, H.transpose.marks b =
      (fun p : ℕ × ℕ => (Equiv.swap i.val j.val p.1, p.2)) '' G.transpose.marks b) :
    Related G.value H.value := by
  have he := of_transpose_marks G H (Equiv.swap i j) _ (swap_val i j) hs hm
  subst H
  let k := G.size.val - 1 - j.val
  let s := shift G.size k
  let T := reindex G (Equiv.refl _) (Equiv.swap i j)
  refine .trans _ _ _ (rowShift_related G k) (.trans _ _ _ ?_ (.symm _ _ (rowShift_related T k)))
  have conjugate : rowShift T k =
      reindex (rowShift G k) (Equiv.refl _) (Equiv.swap (s i) (s j)) := by
    change reindex G (Equiv.refl _) ((Equiv.swap i j).trans s) =
      reindex G (Equiv.refl _) (s.trans (Equiv.swap (s i) (s j)))
    exact congrArg (reindex G (Equiv.refl _)) (Equiv.ext (s.injective.map_swap i j))
  have ltj := j.isLt
  have hshift (a : G.Slot) (ha : a ≤ j) : (s a).val = a.val + k := by
    rw [shift_val, Nat.mod_eq_of_lt]
    change a.val ≤ j.val at ha
    dsimp [k]
    omega
  have hadj : (s i).val + 1 = (s j).val := by
    rw [hshift i (show i.val ≤ j.val by omega), hshift j le_rfl]
    omega
  have htop : (s j).val + 1 = G.size.val := by
    rw [hshift j le_rfl]
    dsimp [k]
    omega
  rw [conjugate]
  apply top_swap_related (rowShift G k) (s i) (s j) hadj htop
  change noninterleaved (G.xRow.symm (s.symm (s i))).val (G.oRow.symm (s.symm (s i))).val
    (G.xRow.symm (s.symm (s j))).val (G.oRow.symm (s.symm (s j))).val
  simpa only [Equiv.symm_apply_apply] using ord

theorem rows_related (G H : Grid) (h : ColumnMove G.transpose H.transpose) :
    Related G.value H.value := by
  cases h with
  | cycle k hs hm => exact row_cycle G H k hs hm
  | commute i j adj ord hs hm => exact commute G H i j adj ord hs hm

end Submission.Obl.Piccirillo__braidReadingOfGridMove.RowCut
