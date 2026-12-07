import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Arcs
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.WordPlot
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Deformation
import Submission.Obl.Piccirillo__matchSplitRims.Parameters

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure Set Function
open Submission.Lib.RibbonPresentation Submission.Lib.OrientedBraidClosure
open Submission.Lib.BraidCircuits Submission.Lib.BraidBands Submission.Lib.BraidLee
open Submission.Lib.GridReturnMarks Submission.Lib.RectangularDiagrams
open Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid
open Submission.Obl.Piccirillo__matchSplitRims (polygon_loop_range)
open scoped unitInterval

noncomputable section

def labelImage (m : ℕ) (es : List ClosureEdge) : Set R3 :=
  ⋃ e ∈ es, segment ℝ (e.point m 0) (e.point m 1)

@[simp] theorem labelImage_append (m : ℕ) (es fs : List ClosureEdge) :
    labelImage m (es++fs) = labelImage m es ∪ labelImage m fs := by
  ext z
  simp [labelImage]; aesop

theorem labelImage_slab (m : ℕ) (g : ℤ) (p k : ℕ) :
    labelImage m (slabEdges g k p) = arc (letterPlot g p) (fun s => k + s) 0 1 := by
  ext z
  simp only [labelImage,mem_iUnion,slabEdges,List.mem_map,exists_prop]
  constructor
  · rintro ⟨_,⟨l,hl,rfl⟩,hz⟩
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    have dp : l.depth u ∈ Icc 0 1 := by
      cases l <;> simp only [SlabPiece.depth] <;> constructor <;> linarith [hu.1,hu.2]
    exact ⟨l.depth u,dp,(plane_at_piece hl k ⟨u,hu⟩).trans
      ((slabPoint_segment g k p l u).trans (AffineMap.lineMap_apply_module ..).symm)⟩
  · rintro ⟨s,hs,rfl⟩
    have witness (l) (hl : l ∈ pieces g p) (u : I) (eq : l.depth u = s) :
        ∃ e, (∃ l ∈ pieces g p, ClosureEdge.slab k g p l = e) ∧
          atPage (letterPlot g p s) (k+s) ∈ segment ℝ (e.point m 0) (e.point m 1) := by
      subst s
      refine ⟨_,⟨l,hl,rfl⟩,?_⟩
      rw [plane_at_piece hl, segment_eq_image_lineMap]
      exact ⟨u,u.2,((AffineMap.lineMap_apply_module ..).trans (slabPoint_segment ..).symm)⟩
    rcases hs.2.lt_or_eq with h|rfl
    · obtain ⟨l,hl,u,_,hd⟩ := exists_piece g p s ⟨hs.1,h⟩
      exact witness l hl u hd
    · by_cases hp : p = overSlot g
      · exact witness .fall (by simp [pieces,hp]) 1 (by norm_num [SlabPiece.depth])
      · exact witness .ground (by simp [pieces,hp]) 1 rfl

theorem walk_box (m : ℕ) (w : List ℤ) (p k : ℕ) :
    arc (walk w p) (fun s => k+s) 0 w.length =
      labelImage m (boxEdges w k p) ∪ {front (endPos w p) (k+w.length)} := by
  induction w generalizing p k with
  | nil => simp [arc,labelImage,boxEdges,walk,endPos,rowPoint,atPage,xyz,front]
  | cons g w ih =>
    let q := endPos [g] p
    have early (s : ℝ) (hs : s ≤ 1) : walk (g::w) p s = letterPlot g p s := by
      rcases hs.lt_or_eq with h|rfl
      · simp [walk,h]
      · simp [walk]
    have late (s : ℝ) (hs : 1 ≤ s) : walk (g::w) p s = walk w q (s-1) := by
      simp [walk,not_lt.mpr hs,q]
    have split : arc (walk (g::w) p) (fun s => k+s) 0 (g::w).length =
        arc (letterPlot g p) (fun s => k+s) 0 1 ∪ arc (walk w q) (fun s => (k+1:ℕ)+s) 0 w.length := by
      ext z
      simp only [arc,mem_union,mem_image,List.length_cons,Nat.cast_add,Nat.cast_one]
      constructor
      · rintro ⟨s,hs,rfl⟩
        by_cases le : s ≤ 1
        · exact .inl ⟨s,⟨hs.1,le⟩,by rw [early _ le]⟩
        · exact .inr ⟨s-1,⟨by linarith,by linarith [hs.2]⟩,
            by rw [late _ (by linarith)]; congr 1; ring⟩
      · rintro (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
        · exact ⟨s,⟨hs.1,by linarith [hs.2,Nat.cast_nonneg (α := ℝ) w.length]⟩,by rw [early _ hs.2]⟩
        · exact ⟨1+s,⟨by linarith [hs.1],by linarith [hs.2]⟩, by
            rw [late _ (by linarith [hs.1]),add_sub_cancel_left]; congr 1; ring⟩
    rw [split,← labelImage_slab m,ih,boxEdges,labelImage_append,union_assoc]
    simp only [List.length_cons,show k+1+w.length=k+(w.length+1) by omega]
    rfl

private theorem read_nonempty (d : Diagram) (hd : d.Valid) (hw : d.word ≠ []) :
    (⋃ i, range (component d i)) =
      graph (wordFront d) id 0 d.word.length ∪ returnSet (slot (n := d.strands)) 0 d.word.length := by
  let π := traversalPerm d hd
  have one i : range (component d i) = labelImage d.word.length (circuitEdges d hd i) :=
    (polygon_loop_range (componentPolygon d i)).trans
      (image_labels (circuitEdges_follow d hd i) _ (circuitEdges_vertices d hd hw i))
  have allPass : (⋃ i, range (component d i)) = ⋃ i : Fin d.strands,
      labelImage d.word.length (passEdges d.word (i.val+1)) := by
    ext z
    simp only [one,labelImage,mem_iUnion,circuitEdges,List.mem_flatMap]
    constructor
    · rintro ⟨i,e,⟨j,_,he⟩,hz⟩; exact ⟨j,e,he,hz⟩
    · rintro ⟨j,e,he,hz⟩
      exact ⟨j,e,⟨j,mem_orbitStrands_iff.mpr (.refl ..),he⟩,hz⟩
  let m := d.word.length
  let back (i : Fin d.strands) := segment ℝ (xyz (slot i) 0 m) (xyz (slot i) 100 m) ∪
    segment ℝ (xyz (slot i) 100 m) (xyz (slot i) 100 0) ∪ segment ℝ (xyz (slot i) 100 0) (xyz (slot i) 0 0)
  have whole (i : Fin d.strands) :
      labelImage m (passEdges d.word (i.val+1)) =
      arc (wordFront d i) id 0 m ∪ back (π i) := by
    have ep : endPos d.word (i.val+1) = (π i).val+1 := endPos_eq_perm hd.1 _ hd.2 i
    have box := walk_box m d.word (i.val+1) 0
    simp only [Nat.cast_zero,zero_add] at box
    rw [passEdges,labelImage_append,ep]
    change _ = arc (walk d.word (i.val+1)) (fun s => s) 0 d.word.length ∪ _
    rw [box,ep]
    have hb : front ((π i).val+1) m ∈ back (π i) :=
      Or.inl (Or.inl (by simpa [front,xyz,slot] using left_mem_segment ℝ (xyz (slot (π i)) 0 m) (xyz (slot (π i)) 100 m)))
    have ret : labelImage m [.bottom ((π i).val+1),.back ((π i).val+1),.top ((π i).val+1)] = back (π i) := by
      ext z
      simp [labelImage,ClosureEdge.point,back,slot,xyz,or_assoc]
    rw [ret]
    exact Set.ext fun z => by simp only [mem_union,mem_singleton_iff]; constructor <;> rintro (h|h)
                              <;> first | tauto | (rcases h with h|rfl; exact Or.inl h; exact Or.inr hb)
  rw [allPass,graph_arcs]
  change (⋃ i : Fin d.strands, labelImage m (passEdges d.word (i.val+1))) = _ ∪ ⋃ i, back i
  simp_rw [whole]
  rw [iUnion_union_distrib,π.surjective.iUnion_comp]

private theorem read_empty (n : ℕ) (i : Fin n) :
    range (component ⟨n,[]⟩ i) =
      segment ℝ (xyz (slot i) 0 0) (xyz (slot i) 0 1) ∪
      (segment ℝ (xyz (slot i) 0 1) (xyz (slot i) 100 1) ∪
      segment ℝ (xyz (slot i) 100 1) (xyz (slot i) 100 0) ∪
      segment ℝ (xyz (slot i) 100 0) (xyz (slot i) 0 0)) := by
  let V : Fin 4 → R3 := ![xyz (slot i) 0 0, xyz (slot i) 0 1, xyz (slot i) 100 1, xyz (slot i) 100 0]
  let es := List.finRange 4
  let a := V
  let b (k : Fin 4) := V (k+1)
  have h : Follows a b (V 0) es (V 0) := by rfl
  have hp : (componentPolygon ⟨n,[]⟩ i).vertices = es.map a := by
    change vertices (⟨n,[]⟩ : Diagram) i = _
    simp [vertices,es,a,V,slot,xyz,List.finRange_succ]
  rw [show range (component ⟨n,[]⟩ i) = (componentPolygon ⟨n,[]⟩ i).image from polygon_loop_range (componentPolygon ⟨n,[]⟩ i),
    image_labels h _ hp]
  ext z
  simp [es,a,b,V,Fin.exists_fin_succ,or_assoc]

private theorem word_graph_carrier (d : Diagram) (valid : d.Valid) :
    (⋃ i, range (component d i)) =
      graph (wordFront d) id 0 ((max 1 d.word.length : ℕ) : ℝ) ∪
      returnSet (slot (n := d.strands)) 0 ((max 1 d.word.length : ℕ) : ℝ) := by
  by_cases hw : d.word = []
  · obtain ⟨n,w⟩ := d
    change w = [] at hw
    subst w
    simp only [List.length_nil,max_eq_left (Nat.zero_le 1),Nat.cast_one,graph_arcs,read_empty]
    have straight (i : Fin n) : arc (wordFront ⟨n,[]⟩ i) id 0 1 =
        segment ℝ (xyz (slot i) 0 0) (xyz (slot i) 0 1) := by
      rw [arc_single _ _ zero_lt_one (fun u => (planeBlend_self _ _).symm) (fun _ => rfl)]
      simp [wordFront,walk,rowPoint,atPage,slot]
    simp only [straight,iUnion_union_distrib,returnSet]
  · rw [max_eq_right (List.length_pos_iff.mpr hw)]
    exact read_nonempty d valid hw

theorem reading_eq_graph (G : Grid) : reading G =
    closedFront slot 0 ((max 1 G.diagram.word.length : ℕ) : ℝ)
      (graph (wordFront G.diagram) id 0 ((max 1 G.diagram.word.length : ℕ) : ℝ)) := by
  exact congrArg (fun S => MarkedCarrier.mk S (reading G).mark)
    (word_graph_carrier G.diagram G.diagram_valid)

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
