import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.AffineSweep
import Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function LeanEval.KnotTheory Geometry AffineMap
open Lib.AffineArrangement Lib.PolyhedralRegions
open Piccirillo__triangleMovesOfFinitePLLinkMap (carrier)
open Piccirillo__mapTriangleMoveThroughFinitePL (walk trace trace_single trace_append image_eq_trace)
open scoped unitInterval
noncomputable section

theorem walk_segments (l : List R3) (b : R3) : ∃ E : Finset (R3 × R3),
    trace l b = ⋃ e ∈ E, segment ℝ e.1 e.2 := by
  classical
  induction l with
  | nil =>
    refine ⟨{(b,b)},?_⟩
    simp [trace,walk]
  | cons a l ih =>
    obtain ⟨E,hE⟩ := ih
    refine ⟨insert (a,l.headD b) E,?_⟩
    rw [show a :: l = [a] ++ l from rfl,trace_append,trace_single,hE]
    simp

theorem carrier_segments {L : Set PLKnot} (hL : L.Finite) :
    ∃ E : Finset (R3 × R3), carrier L = ⋃ e ∈ E, segment ℝ e.1 e.2 := by
  classical
  let := hL.fintype
  choose T hT using fun P : L => walk_segments P.val.vertices (P.val.vertices.headD 0)
  refine ⟨Finset.univ.biUnion T,?_⟩
  ext x
  change (x ∈ ⋃ P ∈ L, P.image) ↔ _
  constructor
  · intro hx
    obtain ⟨P,hp,hx⟩ := mem_iUnion₂.mp hx
    rw [image_eq_trace,hT ⟨P,hp⟩] at hx
    obtain ⟨e,he,hy⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨e,Finset.mem_biUnion.mpr ⟨⟨P,hp⟩,Finset.mem_univ _,he⟩,hy⟩
  · intro hx
    obtain ⟨e,he,hy⟩ := mem_iUnion₂.mp hx
    obtain ⟨P,_,hP⟩ := Finset.mem_biUnion.mp he
    refine mem_iUnion₂.mpr ⟨P,P.2,?_⟩
    rw [image_eq_trace,hT P]
    exact mem_iUnion₂.mpr ⟨e,hP,hy⟩

/-- Both marked ends of a straight translation. -/
def sweepEnds (L : Set PLKnot) (v : R3) := carrier L ∪ (fun x => x+v) '' carrier L

private theorem triangle_of_edge (a b v : R3) : ∃ s : Finset R3, s.card ≤ 3 ∧
    ∀ p ∈ segment ℝ a b, ∀ t : I, p+shift t v ∈ convexHull ℝ (s : Set R3) := by
  classical
  let B := a+(2:ℝ) • (b-a)
  let C := a+(2:ℝ) • v
  let s : Finset R3 := {a,B,C}
  have hs : s.card ≤ 3 := (Finset.card_insert_le a {B,C}).trans (by have := Finset.card_le_two (a := B) (b := C); omega)
  refine ⟨s,hs,fun p hp t => ?_⟩
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨u,hu,rfl⟩ := hp
  let H := convexHull ℝ (s : Set R3)
  have cv : Convex ℝ H := convex_convexHull ..
  have mem (x : R3) (h : x ∈ s) : x ∈ H := subset_convexHull ℝ _ h
  have base := cv.segment_subset (mem a (by simp [s])) (mem B (by simp [s])) (lineMap_mem_segment ℝ a B hu)
  have side := cv.segment_subset (mem a (by simp [s])) (mem C (by simp [s]))
    (lineMap_mem_segment ℝ a C (show 1-(t:ℝ) ∈ Icc (0:ℝ) 1 from ⟨sub_nonneg.mpr t.2.2,sub_le_self _ t.2.1⟩))
  have avg := cv base side (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  convert avg using 1
  simp only [B,C,shift,lineMap_apply_module]
  module

/-- A finite two-dimensional mesh covers the swept surface. Both end links
form a subcomplex, including all crossings among different swept strips. -/
theorem mesh_of_translation_sweep (L : Set PLKnot) (finite : L.Finite) (v : R3) :
    ∃ M B : SimplicialComplex ℝ R3, M.faces.Finite ∧ B ≤ M ∧ B.space = sweepEnds L v ∧
      swept L v ⊆ M.space ∧ ∀ s ∈ M.faces, s.card ≤ 3 := by
  classical
  obtain ⟨E,edges⟩ := carrier_segments finite
  choose T count encl using fun e : E => triangle_of_edge e.val.1 e.val.2 v
  let tile (e : E) := convexHull ℝ (T e : Set R3)
  let S := ⋃ e, tile e
  let D := sweepEnds L v
  have cuts (a b : R3) : HasCutPlanes (segment ℝ a b) := by
    simpa [convexHull_pair] using cuts_convexHull ({a,b} : Finset R3)
  have cutsEnds : HasCutPlanes D := by
    have shifted (a b : R3) : (fun x => x+v) '' segment ℝ a b = segment ℝ (a+v) (b+v) := by
      simpa only [add_comm v] using segment_translate_image ℝ v a b
    dsimp [D,sweepEnds]
    rw [edges,← iUnion_subtype (· ∈ E) (fun e => segment ℝ e.val.1 e.val.2),image_iUnion]
    apply (HasCutPlanes.iUnion _ (fun e : E => cuts e.val.1 e.val.2)).union
    apply HasCutPlanes.iUnion
    intro e
    rw [shifted]
    apply cuts
  obtain ⟨F,hF⟩ := HasCutPlanes.finite_family tile (fun e => cuts_convexHull (T e))
  obtain ⟨G,hG⟩ := cutsEnds
  let A := ofForms (F ∪ G)
  have cells (e : E) : IsUnionOfCells A (tile e) := hF A (fun _ h => mem_ofForms (Finset.mem_union_left _ h)) e
  have marked : IsUnionOfCells A D := hG A (fun _ h => mem_ofForms (Finset.mem_union_right _ h))
  have inclusion : swept L v ⊆ S := by
    intro y hy
    obtain ⟨t,x,hx,rfl⟩ := mem_iUnion.mp hy
    obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp (edges ▸ hx)
    exact mem_iUnion.mpr ⟨⟨e,he⟩,encl ⟨e,he⟩ x hx t⟩
  have endsub : D ⊆ S := by
    rintro x (hx | ⟨x,hx,rfl⟩)
    · exact inclusion (by simpa [shift] using mem_swept hx v 1)
    · exact inclusion (by simpa [shift] using mem_swept hx v 0)
  have compact : IsCompact S := isCompact_iUnion (fun e : E => (T e).finite_toSet.isCompact_convexHull ℝ)
  have cover : (complex A S).space = S := space_eq_of_cells compact.isBounded (by
    intro x hx y hy
    obtain ⟨e,he⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨e,cells e x he hy⟩)
  refine ⟨complex A S,complex A D,faces_finite ..,?_,space_eq_of_cells (compact.isBounded.subset endsub) marked,
    (by rwa [cover]),?_⟩
  · rintro s ⟨hn,hc,x,hx,hsub⟩
    exact ⟨hn,hc,x,endsub hx,hsub⟩
  · intro s hs
    obtain ⟨x,hx,hsub⟩ := hull_subset_cell_of_face hs
    obtain ⟨e,he⟩ := mem_iUnion.mp hx
    exact ((complex A S).indep hs).card_le_card_of_subset_affineSpan
      (((subset_convexHull ℝ _).trans hsub).trans ((cells e x he).trans (convexHull_subset_affineSpan _))) |>.trans (count e)

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
