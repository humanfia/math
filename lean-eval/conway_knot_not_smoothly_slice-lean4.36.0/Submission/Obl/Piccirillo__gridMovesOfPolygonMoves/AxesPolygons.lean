import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.AxesEdges
import Submission.Obl.Piccirillo__openBackwardGridRows.OpeningPolygons

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure AffineMap Set
open Submission.Lib.RectangularDiagrams Submission.Lib.OrientedPolygonMoves Submission.Lib.BraidCircuits
open Submission.Obl.Piccirillo__openBackwardGridRows
  (OrbitRep rep_eq_of_sameCycle labelled_on_edge gridPoint_lineMap)
open Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid (Follows orbit_follows)

noncomputable section

private theorem affine_clock (a b : R3) (s t u : ℝ) :
    lineMap (lineMap a b s) (lineMap a b t) u = lineMap a b ((1-u)*s+u*t) := by
  simp only [lineMap_apply_module]
  module

private theorem affine_square (a b c d : R3) (s t : ℝ) :
    lineMap (lineMap a b s) (lineMap c d s) t = lineMap (lineMap a c t) (lineMap b d t) s := by
  simp only [lineMap_apply_module]
  module

variable (G : Grid)

private theorem source_linear (e : Edge G) (u : ℝ) :
    lineMap (sourcePoint G e 0) (sourcePoint G e 1) u = sourcePoint G e u := by
  unfold sourcePoint
  rw [← gridPoint_lineMap G _ (baseTime _ 0),← gridPoint_lineMap G _ (baseTime _ 1),affine_clock,
    gridPoint_lineMap]
  congr 1
  cases e.2 <;> simp [baseTime] <;> ring

theorem point_linear (t : ℝ) (e : Edge G) (u : ℝ) :
    lineMap (point G t e 0) (point G t e 1) u = point G t e u := by
  unfold point
  rw [affine_square,source_linear,CycleMovie.edge,CycleMovie.edge,affine_clock]
  unfold CycleMovie.edge
  congr 2
  unfold markTime
  ring

def block (c : G.Slot) : List (Edge G) :=
  [(c,.rowStart),(c,.rowEnd),(c,.down),(c,.columnStart),(c,.columnEnd),(c,.up)]

def edges (c : G.Slot) := (orbitStrands G.next c).flatMap (block G)

private theorem follows_block (t : ℝ) (c : G.Slot) :
    Follows (fun e => point G t e 0) (fun e => point G t e 1)
      (point G t (c,.rowStart) 0) (block G c) (point G t (G.next c,.rowStart) 0) := by
  norm_num [Follows,block,point,sourcePoint,basePart,baseTime,Submission.Obl.Piccirillo__openBackwardGridRows.gridPoint,
    Submission.Obl.Piccirillo__openBackwardGridRows.mix,mark,third,markTime,CycleMovie.edge,model,next]
  simp [Grid.next,Submission.Obl.Piccirillo__openBackwardGridRows.rowX,Submission.Obl.Piccirillo__openBackwardGridRows.colZ]

theorem follows_edges (t : ℝ) (c : G.Slot) :
    Follows (fun e => point G t e 0) (fun e => point G t e 1)
      (point G t (c,.rowStart) 0) (edges G c) (point G t (c,.rowStart) 0) :=
  (orbit_follows G.next c).flatMap (fun j => point G t (j,.rowStart) 0) (block G) (fun j _ => follows_block G t j)

private theorem block_column {c : G.Slot} {e : Edge G} (h : e ∈ block G c) : e.1=c := by
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem edges_nodup (c : G.Slot) : (edges G c).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => by simp [block],(orbitStrands_nodup G.next c).imp ?_⟩
  intro a b ne e ha hb
  exact ne ((block_column G ha).symm.trans (block_column G hb))

private theorem edge_orbit {c : G.Slot} {e : Edge G} (h : e ∈ edges G c) :
    G.next.SameCycle c e.1 := by
  obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp h
  rw [block_column G he]
  exact mem_orbitStrands_iff.mp hj

def poly (t : ℝ) (c : G.Slot) : PLKnot where
  vertices := (edges G c).map fun e => point G t e 0
  three_le := by
    have hc : c ∈ orbitStrands G.next c := mem_orbitStrands_iff.mpr (.refl _ _)
    cases h : orbitStrands G.next c with
    | nil => exact (List.ne_nil_of_mem hc h).elim
    | cons a l => simp [edges,h,block]

theorem poly_length (t : ℝ) (c : G.Slot) : (poly G t c).vertices.length = (edges G c).length := by
  simp [poly]

private theorem on_edge (t : ℝ) (c : G.Slot) {s : ℝ} (hs : s ∈ Ico (0:ℝ) ((poly G t c).vertices.length:ℝ)) :
    ∃ i : Fin (edges G c).length, ∃ u ∈ Ico (0:ℝ) 1,
      s=i.val+u ∧ plCurve (poly G t c).vertices s = point G t (edges G c)[i.val] u :=
  labelled_on_edge _ _ _ rfl (follows_edges G t c) (point_linear G t) hs

theorem poly_simple {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (c : G.Slot) : (poly G t c).IsSimple := by
  intro s v hs hv eq
  obtain ⟨i,u,hu,si,eu⟩ := on_edge G t c hs
  obtain ⟨j,w,hw,vj,ew⟩ := on_edge G t c hv
  have ⟨same,uw⟩ := point_injective G ht hu hw (eu.symm.trans (eq.trans ew))
  rw [si,vj,(edges_nodup G c).getElem_inj_iff.mp same,uw]

theorem poly_disjoint {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {c d : OrbitRep G} (hne : c≠d) :
    Disjoint (poly G t c.val).image (poly G t d.val).image := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨v,hv,eq⟩
  obtain ⟨i,u,hu,_,eu⟩ := on_edge G t c.val hs
  obtain ⟨j,w,hw,_,ew⟩ := on_edge G t d.val hv
  have same := (point_injective G ht hu hw (eu.symm.trans (eq.symm.trans ew))).1
  have a := edge_orbit G (List.getElem_mem i.isLt)
  have b := edge_orbit G (List.getElem_mem j.isLt)
  exact hne (rep_eq_of_sameCycle G (a.trans (same ▸ b.symm)))

def stage (t : ℝ) := range (fun r : OrbitRep G => poly G t r.val)

theorem stage_link {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : IsLink (stage G t) := by
  refine ⟨finite_range _,?_,?_⟩
  · rintro _ ⟨r,rfl⟩
    exact poly_simple G ht _
  · rintro _ ⟨r,rfl⟩ _ ⟨s,rfl⟩ ne
    exact poly_disjoint G ht (fun eq => ne (eq ▸ rfl))

theorem continuous_poly (c : G.Slot) (k : Fin (edges G c).length) :
    Continuous fun t : unitInterval => (poly G t.val c).vertices.getD k.val 0 := by
  have bound (t : unitInterval) : k.val < (poly G t.val c).vertices.length := by
    rw [poly_length]
    exact k.isLt
  have eq (t : unitInterval) : (poly G t.val c).vertices.getD k.val 0 = point G t.val (edges G c)[k.val] 0 := by
    rw [List.getD_eq_getElem _ _ (bound t)]
    exact List.getElem_map ..
  have cont : Continuous (fun t : unitInterval => point G t.val (edges G c)[k.val] 0) :=
    lineMap_continuous.comp continuous_subtype_val
  exact cont.congr (fun t => (eq t).symm)

end

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes
