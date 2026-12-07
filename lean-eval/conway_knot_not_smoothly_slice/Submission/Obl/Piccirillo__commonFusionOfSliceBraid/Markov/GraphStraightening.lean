import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.SurfaceComparison

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Geometry LeanEval.KnotTheory
open Lib.PolyhedralRegions Lib.AffineArrangement
open Piccirillo__triangleMovesOfFinitePLLinkMap (carrier)

/-- Triangulate a finite union of segments, retaining a prescribed polyhedral
subset as a subcomplex even where some of the original segments overlap. -/
theorem mesh_of_marked_graph {D C : Set R3} (graph : ∃ E : Finset (R3 × R3), D = ⋃ e ∈ E, segment ℝ e.1 e.2)
    (mark : HasCutPlanes C) (sub : C ⊆ D) :
    ∃ M B : SimplicialComplex ℝ R3, M.faces.Finite ∧ B ≤ M ∧ B.space = C ∧ M.space = D ∧
      ∀ s ∈ M.faces, s.card ≤ 2 := by
  classical
  obtain ⟨E,hE⟩ := graph
  let S (e : E) := segment ℝ e.val.1 e.val.2
  have cover : D = ⋃ e, S e := hE.trans (iUnion_subtype (· ∈ E) (fun e => segment ℝ e.val.1 e.val.2)).symm
  have cuts (e : E) : HasCutPlanes (S e) := by
    simpa only [S,Finset.coe_insert,Finset.coe_singleton,convexHull_pair] using cuts_convexHull ({e.val.1,e.val.2} : Finset R3)
  obtain ⟨F,hF⟩ := HasCutPlanes.finite_family S cuts
  obtain ⟨G,hG⟩ := mark
  let T := ofForms (F ∪ G)
  have segs (e : E) := hF T (fun _ h => mem_ofForms (Finset.mem_union_left _ h)) e
  have mC := hG T (fun _ h => mem_ofForms (Finset.mem_union_right _ h))
  have mD : IsUnionOfCells T D := by
    rw [cover]
    intro x hx y hy
    obtain ⟨e,he⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨e,segs e x he hy⟩
  have bound : Bornology.IsBounded D := by
    rw [cover]
    apply (isCompact_iUnion ?_).isBounded
    intro e
    change IsCompact (segment ℝ e.val.1 e.val.2)
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap (k := ℝ) _ _).continuous_of_finiteDimensional
  refine ⟨complex T D,complex T C,faces_finite ..,?_,space_eq_of_cells (bound.subset sub) mC,space_eq_of_cells bound mD,?_⟩
  · rintro s ⟨hn,hc,x,hx,hsub⟩
    exact ⟨hn,hc,x,sub hx,hsub⟩
  · intro s hs
    obtain ⟨x,hx,cell⟩ := hull_subset_cell_of_face hs
    obtain ⟨e,he⟩ := mem_iUnion.mp (cover ▸ hx)
    let V : Finset R3 := {e.val.1,e.val.2}
    have hVS : S e = convexHull ℝ (V : Set R3) := by simp [V,S,convexHull_pair]
    have hull : (s : Set R3) ⊆ affineSpan ℝ (V : Set R3) :=
      ((subset_convexHull ℝ _).trans cell).trans ((segs e x he).trans (hVS ▸ convexHull_subset_affineSpan _))
    exact (((complex T D).indep hs).card_le_card_of_subset_affineSpan hull).trans (Finset.card_le_two (a := e.val.1) (b := e.val.2))

/-- Pointwise relative straightening of any finite polygonal graph needs only
segment straightening relative to its endpoints. No face operation occurs. -/
theorem straighten_polygonal_graph (edges : SegmentStraightening) {D C : Set R3}
    (graph : ∃ E : Finset (R3 × R3), D = ⋃ e ∈ E, segment ℝ e.1 e.2) (mark : HasCutPlanes C) (sub : C ⊆ D)
    (h : R3 ≃ₜ R3) (supported : CompactAmbient h) (germs : ∀ x ∈ C, AffineGerm h x) :
    ∃ k : R3 ≃ₜ R3, CompactAmbient k ∧ EqOn k h C ∧ ∀ x ∈ D, AffineGerm k x := by
  obtain ⟨M,B,finite,inc,mC,mD,dim⟩ := mesh_of_marked_graph graph mark sub
  obtain ⟨k,ck,hold,available⟩ := straighten_marked_skeleton_one (edge_straightening edges) finite inc h supported (mC ▸ germs)
  refine ⟨k,ck,mC ▸ hold,fun x hx => ?_⟩
  obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp (mD.symm ▸ hx)
  exact available _ (Or.inr ⟨s,hs,dim s hs,hx⟩)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
