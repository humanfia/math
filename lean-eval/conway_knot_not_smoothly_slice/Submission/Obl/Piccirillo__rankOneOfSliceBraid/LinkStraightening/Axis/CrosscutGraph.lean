-- Adapted from this LOT tree, o154/x0374 at 4081ede, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/CrosscutGraph.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CutGraph

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing (Mesh thirds vertex_of_face)

/-- In a finite graph with just two odd vertices, a simple path connects them.
Only the parity of the degrees in their own component is used. -/
theorem path_between_odd_vertices {V : Type*} [Finite V] (G : SimpleGraph V) (a b : V)
    (odd : Odd (G.neighborSet a).ncard)
    (ends : ∀ v, Odd (G.neighborSet v).ncard → v = a ∨ v = b) :
    ∃ w : G.Walk a b, w.IsPath := by
  classical
  let := Fintype.ofFinite V
  let S := {v | G.Reachable a v}
  let x : S := ⟨a,.rfl⟩
  have deg (v : S) : (G.induce S).degree v = (G.neighborSet v.val).ncard := by
    rw [SimpleGraph.ncard_neighborSet]
    exact SimpleGraph.degree_induce_of_neighborSet_subset (fun y hy => v.property.trans hy.reachable)
  obtain ⟨y,ne,oy⟩ := (G.induce S).exists_ne_odd_degree_of_exists_odd_degree x ((deg x).symm ▸ odd)
  obtain h | h := ends y ((deg y) ▸ oy)
  · exact (ne (Subtype.ext h)).elim
  · exact (h ▸ y.property : G.Reachable a b).exists_isPath

/-- A crossing in a triangular mesh records the orientation from below to
above the level. The assigned vertex heights need not be ambient affine. -/
structure LevelEdge (B : Mesh) (height : R3 → ℝ) (c : ℝ) where
  low : R3
  high : R3
  below : height low < c
  above : c < height high
  edge : ({low,high} : Finset R3) ∈ B.faces

namespace LevelEdge

variable {B : Mesh} {height : R3 → ℝ} {c : ℝ}

@[ext] theorem ext {e f : LevelEdge B height c} (low : e.low = f.low) (high : e.high = f.high) :
    e = f := by cases e; cases f; congr

theorem different (e : LevelEdge B height c) : e.low ≠ e.high :=
  fun eq => (e.below.trans e.above).ne (congrArg height eq)

theorem finite_edges (fin : B.faces.Finite) : Finite (LevelEdge B height c) := by
  classical
  have hv : B.vertices.Finite := B.vertices_eq ▸ fin.biUnion (fun s _ => s.finite_toSet)
  let := hv.to_subtype
  let idx (e : LevelEdge B height c) : B.vertices × B.vertices :=
    (⟨e.low,vertex_of_face e.edge (by simp)⟩,⟨e.high,vertex_of_face e.edge (by simp)⟩)
  apply Finite.of_injective idx
  intro e f h
  exact ext (congrArg (fun v : B.vertices × B.vertices => v.1.val) h)
    (congrArg (fun v : B.vertices × B.vertices => v.2.val) h)

/-- Neighbors are the two cut edges of a single triangle. -/
def graph (B : Mesh) (height : R3 → ℝ) (c : ℝ) : SimpleGraph (LevelEdge B height c) where
  Adj e f := (e.low = f.low ∧ {e.low,e.high,f.high} ∈ B.faces ∧ e.high ≠ f.high) ∨
    (e.high = f.high ∧ {e.low,e.high,f.low} ∈ B.faces ∧ e.low ≠ f.low)
  symm := ⟨by
    intro e f adj
    rcases adj with ⟨lo,face,ne⟩ | ⟨hi,face,ne⟩
    · exact Or.inl ⟨lo.symm,by simpa only [← lo,Finset.pair_comm f.high e.high] using face,ne.symm⟩
    · refine Or.inr ⟨hi.symm,?_,ne.symm⟩
      convert face using 1
      ext x
      simp only [← hi,Finset.mem_insert,Finset.mem_singleton]
      tauto⟩
  loopless := ⟨fun _ h => h.elim (fun q => q.2.2 rfl) (fun q => q.2.2 rfl)⟩

noncomputable def neighborFromThird (e : LevelEdge B height c)
    (reg : ∀ v ∈ B.vertices, height v ≠ c) (z : thirds B e.low e.high) : LevelEdge B height c :=
  if low : height z.val < c then
    ⟨z.val,e.high,low,e.above,B.down_closed z.property.2.2 (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at *; tauto) (by simp)⟩
  else
    ⟨e.low,z.val,e.below,lt_of_le_of_ne (not_lt.mp low)
      (reg z.val (vertex_of_face z.property.2.2 (by simp))).symm,
      B.down_closed z.property.2.2 (by intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at *; tauto) (by simp)⟩

theorem neighborEquiv (e : LevelEdge B height c) (reg : ∀ v ∈ B.vertices, height v ≠ c) :
    Nonempty (thirds B e.low e.high ≃ (graph B height c).neighborSet e) := by
  classical
  let g := neighborFromThird e reg
  have ag (z : thirds B e.low e.high) : (graph B height c).Adj e (g z) := by
    dsimp [g,neighborFromThird]
    split
    · exact Or.inr ⟨rfl,z.2.2.2,z.2.1.symm⟩
    · exact Or.inl ⟨rfl,z.2.2.2,z.2.2.1.symm⟩
  let f (z : thirds B e.low e.high) : (graph B height c).neighborSet e := ⟨g z,ag z⟩
  apply Nonempty.intro (Equiv.ofBijective f ?_)
  constructor
  · intro x y h
    have eq : g x = g y := congrArg Subtype.val h
    dsimp [g,neighborFromThird] at eq
    split_ifs at eq with hx hy hy
    · exact Subtype.ext (congrArg low eq)
    · exact (x.2.1 (congrArg low eq)).elim
    · exact (y.2.1 (congrArg low eq).symm).elim
    · exact Subtype.ext (congrArg high eq)
  · rintro ⟨y,hy⟩
    rcases hy with ⟨lo,fc,neq⟩ | ⟨hi,fc,neq⟩
    · let z : thirds B e.low e.high := ⟨y.high,fun he => y.different (lo.symm.trans he.symm),neq.symm,fc⟩
      refine ⟨z,Subtype.ext ?_⟩
      change neighborFromThird e reg z = y
      rw [neighborFromThird,dite_eq_right (not_lt.mpr y.above.le)]
      exact ext lo rfl
    · let z : thirds B e.low e.high := ⟨y.low,neq.symm,fun he => y.different (he.trans hi),fc⟩
      refine ⟨z,Subtype.ext ?_⟩
      change neighborFromThird e reg z = y
      rw [neighborFromThird,dite_eq_left y.below]
      exact ext rfl hi

/-- Exactly two crossing edges incident to an odd number of triangles force a
polygonal chain of faces between those two edges in the same level. -/
theorem crossing_path (fin : B.faces.Finite) (reg : ∀ v ∈ B.vertices, height v ≠ c)
    (a b : LevelEdge B height c) (odd : Odd (thirds B a.low a.high).ncard)
    (ends : ∀ e : LevelEdge B height c, Odd (thirds B e.low e.high).ncard → e = a ∨ e = b) :
    ∃ w : (graph B height c).Walk a b, w.IsPath := by
  have := finite_edges (height := height) (c := c) fin
  have eq (e : LevelEdge B height c) : ((graph B height c).neighborSet e).ncard =
      (thirds B e.low e.high).ncard := Nat.card_congr (neighborEquiv e reg).some.symm
  exact path_between_odd_vertices _ a b ((eq a).symm ▸ odd) (fun e h => ends e ((eq e) ▸ h))

end LevelEdge
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
