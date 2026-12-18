import Submission.Obl.Clifford__triangleSliceInner.Taylor.Cover

/-! Split the angular lists in two. Checking the halves in separate
declarations lets the kernel release its intermediate results sooner. -/

open Submission.Obl.Clifford__triangleSliceInner.Road (Frame Cell)
open Submission.Obl.Clifford__triangleSliceInner.Taylor
namespace Submission.Obl.Clifford__triangleSliceMiddle.Taylor

variable {α : Type} {l u : ℕ}

def endpoint (l : ℕ) (L : List (Piece α)) :=
  L.foldl (fun _ q => q.last) l

theorem strips_append {f : ℕ → ℕ → α → Bool} {L R : List (Piece α)}
    (h : strips f 0 l L) (h' : strips f u (endpoint l L) R) :
    strips f u l (L ++ R) := by
  induction L generalizing l with
  | nil => exact h'
  | cons q L ih =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
    exact (Bool.and_eq_true _ _).mpr ⟨a,ih b h'⟩

theorem strips_combine {f g k : ℕ → ℕ → α → Bool} {L : List (Piece α)}
    (hf : strips f u l L) (hg : strips g u l L)
    (h : ∀ i j s, f i j s → g i j s → k i j s) : strips k u l L := by
  induction L generalizing l with
  | nil => exact hf
  | cons q L ih =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp hf
    obtain ⟨c,d⟩ := (Bool.and_eq_true _ _).mp hg
    exact (Bool.and_eq_true _ _).mpr ⟨h _ _ _ a c,ih b d⟩

def front (test : Test) (F : Frame) (c : Cell) (m : Mesh) :=
  covers c m.1 m.2.1 &&
    strips (fun i j (L : List (Piece (ℤ × ℤ))) =>
      strips (boxTest test F c i j) 0 0 (L.take (L.length / 2))) m.2.1 m.1 m.2.2

def back (test : Test) (F : Frame) (c : Cell) (m : Mesh) :=
  strips (fun i j (L : List (Piece (ℤ × ℤ))) =>
    let n := L.length / 2
    strips (boxTest test F c i j) D (endpoint 0 (L.take n)) (L.drop n)) m.2.1 m.1 m.2.2

theorem pass_of_halves {test : Test} {F : Frame} {c : Cell} {m : Mesh}
    (h : front test F c m) (h' : back test F c m) : pass test F c m := by
  obtain ⟨hh,hf⟩ := (Bool.and_eq_true _ _).mp h
  unfold Submission.Obl.Clifford__triangleSliceInner.Taylor.pass
  refine (Bool.and_eq_true _ _).mpr ⟨hh,strips_combine hf h' ?_⟩
  intro i j L a b
  have hc := strips_append a b
  rwa [List.take_append_drop] at hc

end Submission.Obl.Clifford__triangleSliceMiddle.Taylor
