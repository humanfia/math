import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MarkedMesh
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MoveGraph
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.StraightenGraphSkeleton

open Set Function Geometry LeanEval.KnotTheory
open Submission.Lib.RelativeDiskApproximation
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MoveGraph

open DiskSweep

private theorem segment_face_card {S : SimplicialComplex ℝ R3} {s : Finset R3} (hs : s ∈ S.faces)
    {a b : R3} (inc : S.space ⊆ side a b) : s.card ≤ 2 := by
  classical
  let p : Finset R3 := {a,b}
  have hsub : (s : Set R3) ⊆ affineSpan ℝ (p : Set R3) := by
    have car := (S.convexHull_subset_space hs).trans inc
    rw [show side a b = convexHull ℝ ({a,b} : Set R3) from (convexHull_pair ..).symm] at car
    exact (subset_convexHull ℝ _).trans (car.trans (by simpa [p] using
      (convexHull_subset_affineSpan (𝕜 := ℝ) ({a,b} : Set R3))))
  exact ((S.indep hs).card_le_card_of_subset_affineSpan hsub).trans
    ((Finset.card_insert_le ..).trans (by simp))

/-- Straighten one finite family of segments while retaining the entire
marked polygonal family point by point, even where the two families meet. -/
theorem regularize_graph (edge : SegmentStraightening) (h : R3 ≃ₜ R3)
    {C : Set R3} (hc : IsCompact C) (hf : EqOn h id Cᶜ)
    (M E : Finset (R3 × R3)) (marked : ∀ x ∈ edgeSet M, Germ h x) :
    ∃ g : R3 ≃ₜ R3, EqOn g h (edgeSet M) ∧ ∀ x ∈ edgeSet E, Germ g x := by
  classical
  let J := M ∪ E
  have inJ {p : R3 × R3} (hp : p ∈ J) : side p.1 p.2 ⊆ edgeSet J :=
    fun _ hx => mem_iUnion₂.mpr ⟨p,hp,hx⟩
  obtain ⟨b,enclose⟩ := exists_enclosing_tetrahedron (compact_edges J).isBounded
  obtain ⟨T,finite,_,segments⟩ := segmentwise_triangulation b
    (fun p : J => p.val.1) (fun p : J => p.val.2)
    (iUnion_subset (fun p => (inJ p.property).trans (enclose.trans interior_subset)))
  choose L sub carrier using segments
  have adapt (s : Finset R3) (hs : s ∈ T.faces) (_ : s.card ≤ 2) :
      convexHull ℝ (s : Set R3) ⊆ edgeSet M ∨
        Disjoint (convexHull ℝ (s : Set R3) \ simplexRim s) (edgeSet M) := by
    by_cases inside : ∃ p ∈ M, convexHull ℝ (s : Set R3) ⊆ side p.1 p.2
    · obtain ⟨p,hp,sp⟩ := inside
      exact Or.inl (fun x hx => mem_iUnion₂.mpr ⟨p,hp,sp hx⟩)
    · refine Or.inr (disjoint_left.mpr ?_)
      intro x hx hM
      obtain ⟨p,hp,xp⟩ := mem_iUnion₂.mp hM
      let i : J := ⟨p,Finset.mem_union_left _ hp⟩
      have car : (L i).space = side p.1 p.2 := carrier i
      rcases face_or_disjoint_subcomplex T (L i) (sub i) hs with included|avoid
      · exact inside ⟨p,hp,car ▸ included⟩
      · exact disjoint_left.mp avoid hx (car.symm ▸ xp)
  obtain ⟨g,D,_,free,agree,good⟩ := straighten_mesh_edges edge T finite
    (compact_edges M).isClosed adapt h hc hf (fun _ hx => marked _ hx)
  refine ⟨g,fun x hx => agree (fun hd => free hd hx),?_⟩
  intro x hx
  obtain ⟨p,hp,xp⟩ := mem_iUnion₂.mp hx
  let i : J := ⟨p,Finset.mem_union_right _ hp⟩
  have car : (L i).space = side p.1 p.2 := carrier i
  obtain ⟨s,hs,hxs⟩ := SimplicialComplex.mem_space_iff.mp (car.symm ▸ xp)
  exact good s (sub i hs) (segment_face_card hs car.subset) hxs

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MoveGraph
