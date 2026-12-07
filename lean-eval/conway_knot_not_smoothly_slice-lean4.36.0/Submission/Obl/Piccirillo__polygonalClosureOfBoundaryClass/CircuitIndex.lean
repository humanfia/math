import Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid
import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.Presentations

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open LeanEval.KnotTheory BraidClosure Set Function
open Lib Lib.BraidCircuits Lib.BraidBands Lib.BraidLee Lib.RibbonPresentation Lib.OrientedBraidClosure
open Lib.PolygonMotion Piccirillo__orientedPolygonsOfValidBraid

open scoped Fin.CommRing

noncomputable section

theorem componentPolygon_simple (d : Diagram) (hd : d.Valid) (i : Fin d.strands) :
    (componentPolygon d i).IsSimple := by
  obtain ⟨L,hL,hrep⟩ := Piccirillo.orientedPolygonsOfValidBraid d hd
  obtain ⟨Q,hQ,h⟩ := hrep.2 i
  have h' := Piccirillo__triangleMovesOfFinitePLLinkMap.carries_cancel h
    (Lib.RibbonBoundary.carries_id (component d i))
  exact Piccirillo__triangleMovesOfFinitePLLinkMap.carries_simple injective_id h' (hL.2.1 Q hQ)

/-- The slot attached to a crossing piece is its starting slot in that slab,
and every return edge bears the final slot of the pass. -/
def edgeSlot : ClosureEdge → ℕ
  | .slab _ _ q _ | .bottom q | .back q | .top q => q

private theorem box_slot {n : ℕ} (hn : 0<n) {w : List ℤ} (hw : WordValid n w)
    (k : ℕ) (i : Fin n) {e : ClosureEdge} (he : e ∈ boxEdges w k (i.val+1)) :
    ∃ b : Fin n, edgeSlot e = b.val+1 := by
  induction w generalizing k i with
  | nil => simp [boxEdges] at he
  | cons g w ih =>
    obtain ⟨hg,hw'⟩ := wordValid_cons.mp hw
    rcases List.mem_append.mp he with he|he
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp he
      exact ⟨i,rfl⟩
    · have hv : WordValid n [g] := wordValid_cons.mpr ⟨hg,wordValid_nil _⟩
      rw [endPos_eq_perm hn [g] hv i] at he
      exact ih hw' (k+1) _ he

theorem circuit_slot {d : Diagram} (hd : d.Valid) (i : Fin d.strands)
    {e : ClosureEdge} (he : e ∈ circuitEdges d hd i) :
    ∃ b : Fin d.strands, edgeSlot e = b.val+1 := by
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp he
  rcases List.mem_append.mp h with h|h
  · exact box_slot hd.1 hd.2 0 a h
  · change e ∈ [.bottom _,.back _,.top _] at h
    rw [endPos_eq_perm hd.1 _ hd.2 a] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> exact ⟨_,rfl⟩

/-- Reading a cyclic polygon at any integer edge, including negative edge
indices, gives the same labelled spatial arc as the oriented circuit list. -/
theorem spatialPath_edge (P : PLKnot) (m : ℕ) (es : List ClosureEdge) (x : R3)
    (hs : SpatialPath m x es x) (hv : P.vertices = es.map (fun e => e.point m 0)) (j : ℤ) :
    ∃ e ∈ es, ∀ u ∈ Icc (0:ℝ) 1, plCurve P.vertices (j+u) = e.point m u := by
  have hl : P.vertices.length = es.length := by simp [hv]
  have hlen : 3 ≤ es.length := hl ▸ P.three_le
  have hn : 0 < es.length := by omega
  let : NeZero es.length := ⟨hn.ne'⟩
  let a : Fin es.length := (j : Fin es.length)
  have vertex_src (k : ℤ) : vertex P k = es[(k : Fin es.length).val].point m 0 := by
    unfold vertex
    have hlt : (k : Fin es.length).val < P.vertices.length := hl.symm ▸ (k : Fin es.length).isLt
    rw [hl,← Fin.val_intCast, List.getD_eq_getElem _ _ hlt]
    simp [hv]
  have rotate : (es.map (fun e => e.point m 0)).rotate 1 = es.map (fun e => e.point m 1) := by
    cases es with
    | nil => rfl
    | cons e es =>
      obtain ⟨h₀,h₁⟩ := follows_cons.mp hs
      simpa [h₀,Follows] using h₁.symm
  have hi : (a.val+1)%es.length < es.length := Nat.mod_lt _ hn
  have ends : es[(a.val+1)%es.length].point m 0 = es[a.val].point m 1 := by
    have ha : a.val < (es.map (fun e => e.point m 0)).length := by simp
    have r := congrArg (fun l : List R3 => l[a.val]?) rotate
    simpa only [List.getElem?_rotate ha,List.getElem?_map,List.length_map,
      List.getElem?_eq_getElem a.isLt,List.getElem?_eq_getElem (Nat.mod_lt _ hn),
      Option.map_some,Option.some.injEq] using r
  have next : ((j+1 : ℤ) : Fin es.length).val = (a.val+1)%es.length := by
    rw [Int.cast_add,Int.cast_one,Fin.val_add]
    change (a.val+1%es.length)%es.length = _
    rw [Nat.mod_eq_of_lt (show 1 < es.length by omega)]
  refine ⟨es[a.val],List.getElem_mem a.isLt,fun u hu => ?_⟩
  rw [pl_edge P j _ ⟨by linarith [hu.1],by linarith [hu.2]⟩,edgeVelocity,
      vertex_src j,vertex_src (j+1)]
  simp only [next,ends]
  rw [ClosureEdge.point_segment m es[a.val] u]
  change es[a.val].point m 0 + ((j:ℝ)+u-j) • (es[a.val].point m 1 - es[a.val].point m 0) =
    (1-u) • es[a.val].point m 0 + u • es[a.val].point m 1
  module

theorem componentPolygon_start {d : Diagram} (hd : d.Valid) (hw : d.word ≠ []) (i : Fin d.strands) :
    plCurve (componentPolygon d i).vertices 0 = front (i.val+1) 0 := by
  let es := circuitEdges d hd i
  have hv : (componentPolygon d i).vertices = es.map (fun e => e.point d.word.length 0) :=
    circuitEdges_vertices d hd hw i
  have hs : SpatialPath d.word.length (front (i.val+1) 0) es (front (i.val+1) 0) := circuitEdges_follow d hd i
  have hh : (es.map (fun e => e.point d.word.length 0)).headD 0 = front (i.val+1) 0 := by
    cases he : es with
    | nil => have h := (componentPolygon d i).three_le; simp [hv,he] at h
    | cons e es =>
      rw [he] at hs
      exact (follows_cons.mp hs).1.symm
  rw [pl_floor]
  have hhead : es[0]? = es.head? := by cases es <;> rfl
  simpa [vertex,hv,List.getD_eq_getElem?_getD,hhead] using hh

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
