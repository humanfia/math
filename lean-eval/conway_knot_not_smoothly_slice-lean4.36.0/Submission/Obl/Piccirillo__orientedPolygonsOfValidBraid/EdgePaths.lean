import Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid.ClosureEdges
import Submission.Lib.BraidCircuits

namespace Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BraidLee Submission.Lib.OrientedBraidClosure
open Submission.Lib.RibbonBoundary

/-- Consecutive labeled edges meet, including both prescribed endpoints. -/
def Follows {α β : Type*} (src dst : α → β) (x : β) (es : List α) (y : β) : Prop :=
  x :: es.map dst = es.map src ++ [y]

theorem follows_cons {α β : Type*} {src dst : α → β} {x y : β} {e : α} {es : List α} :
    Follows src dst x (e :: es) y ↔ x = src e ∧ Follows src dst (dst e) es y := by
  simp only [Follows, List.map_cons, List.cons_append, List.cons.injEq]

theorem Follows.append {α β : Type*} {src dst : α → β} {x y z : β} {es fs : List α}
    (h : Follows src dst x es y) (j : Follows src dst y fs z) :
    Follows src dst x (es ++ fs) z := by
  change x :: _ = _
  simp only [List.map_append, ← List.cons_append, List.append_assoc]
  rw [h]
  simpa only [List.append_assoc, List.singleton_append] using congrArg (es.map src ++ ·) j

theorem Follows.flatMap {α β γ δ : Type*} {s t : α → β} {src dst : γ → δ}
    {x y : β} {l : List α} (h : Follows s t x l y) (embed : β → δ) (f : α → List γ)
    (hf : ∀ i ∈ l, Follows src dst (embed (s i)) (f i) (embed (t i))) :
    Follows src dst (embed x) (l.flatMap f) (embed y) := by
  induction l generalizing x with
  | nil =>
    have he : x = y := List.cons.inj h |>.1
    subst x
    rfl
  | cons i l ih =>
    obtain ⟨rfl, hrest⟩ := follows_cons.mp h
    exact (hf i List.mem_cons_self).append (ih hrest (fun j hj => hf j (List.mem_cons_of_mem i hj)))

def slabEdges (g : ℤ) (k p : ℕ) : List ClosureEdge := (pieces g p).map (.slab k g p)

def boxEdges : List ℤ → ℕ → ℕ → List ClosureEdge
  | [], _, _ => []
  | g :: w, k, p => slabEdges g k p ++ boxEdges w (k + 1) (endPos [g] p)

def passEdges (w : List ℤ) (p : ℕ) : List ClosureEdge :=
  let q := endPos w p
  boxEdges w 0 p ++ [.bottom q, .back q, .top q]

noncomputable def front (p k : ℕ) := mkR3 p 0 (-(k : ℝ))

abbrev SpatialPath (m : ℕ) := Follows (fun a : ClosureEdge => a.point m 0) (fun a => a.point m 1)

theorem slabEdges_follow (m : ℕ) (g : ℤ) (k p : ℕ) :
    SpatialPath m (front p k) (slabEdges g k p) (front (endPos [g] p) (k+1)) := by
  by_cases h : p = overSlot g <;>
    norm_num [Follows, slabEdges, pieces, h, ClosureEdge.point, slabPoint, SlabPiece.across,
      SlabPiece.liftY, SlabPiece.depth, front] <;>
    apply congrArg (mkR3 _ _) <;> ring

theorem boxEdges_follow (m : ℕ) (w : List ℤ) (k p : ℕ) :
    SpatialPath m (front p k) (boxEdges w k p) (front (endPos w p) (k+w.length)) := by
  induction w generalizing k p with
  | nil => rfl
  | cons g w ih =>
    rw [show k+(g::w).length = k+1+w.length by simp; omega]
    exact (slabEdges_follow m g k p).append (ih (k+1) (endPos [g] p))

theorem passEdges_follow (w : List ℤ) (p : ℕ) :
    SpatialPath w.length (front p 0) (passEdges w p) (front (endPos w p) 0) := by
  let q := endPos w p
  have h : SpatialPath w.length (front q w.length) [.bottom q, .back q, .top q] (front q 0) := by
    simp [Follows, ClosureEdge.point, front]
  exact (show SpatialPath w.length (front p 0) (boxEdges w 0 p) (front q w.length) by
    simpa only [Nat.zero_add] using boxEdges_follow w.length w 0 p).append h

theorem applyWord_vertices (m : ℕ) (s : State) (w : List ℤ) (k : ℕ) :
    (applyWord s w k).vertices = s.vertices ++ (boxEdges w k s.pos).map (fun e => e.point m 1) := by
  induction w generalizing s k with
  | nil => simp [boxEdges]; rfl
  | cons g w ih =>
    let s' := applyCrossing s g (-(k:ℝ)) (-((k:ℝ)+1))
    have he : s'.pos = endPos [g] s.pos := word_endPos s [g] k
    rw [applyWord_cons, ih, crossing_vertices]
    change _ ++ (boxEdges w (k+1) s'.pos).map _ = _
    rw [he]
    simp [boxEdges, slabEdges, List.map_map, Function.comp_def, List.append_assoc,
      ClosureEdge.point]

theorem passEdges_vertices (w : List ℤ) (p : ℕ) :
    (strandPass w p).2 = (passEdges w p).map (fun a => a.point w.length 0) := by
  let s : State := ⟨p,[mkR3 p 0 0]⟩
  let q := endPos w p
  have box := boxEdges_follow w.length w 0 p
  simp only [Nat.zero_add] at box
  change front p 0 :: (boxEdges w 0 p).map _ = (boxEdges w 0 p).map _ ++ [front q w.length] at box
  change (applyWord s w 0).vertices ++ [_, _] = _
  rw [applyWord_vertices w.length s, word_endPos]
  simp only [s, passEdges, List.map_append, List.map_cons, List.map_nil, List.singleton_append]
  change (front p 0 :: _) ++ _ = _
  rw [box]
  simp [ClosureEdge.point, front, q, List.append_assoc]

end Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid
