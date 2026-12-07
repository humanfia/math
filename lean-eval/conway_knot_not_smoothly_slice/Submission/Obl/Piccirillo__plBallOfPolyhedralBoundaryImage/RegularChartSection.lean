-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/RegularChartSection.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.RegularDivision
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Pyramid

open Set LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- A regular section of a marked sphere in any specified PL slab chart gives a
finite disjoint family of complete polygons. The height may be chosen inside
any open interval, even when the chart does not preserve Euclidean height. -/
theorem section_of_marked (s : AffineBasis (Fin 4) ℝ R3) (g : SlicePlane × ℝ ≃ₜ R3) (hg : AffineCharts g)
    {S : Set (SlicePlane × ℝ)} (m : Marked s (g '' S)) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, ∃ F : Finset PolygonalCircle,
      (∀ J ∈ F, ∀ K ∈ F, J ≠ K → Disjoint J.carrier K.carrier) ∧
      ∀ w : SlicePlane, (w,t) ∈ S ↔ ∃ J ∈ F, w ∈ J.carrier := by
  classical
  let q := Pyramid.pack.symm.toAffineEquiv
  let Q := q.toContinuousAffineEquiv.toHomeomorph
  let e := (g.image S).symm.trans (Q.symm.image S)
  have ef : ChartFormulas e := .of_ambient ((Formulas.affine q.symm.toAffineMap).comp hg.backward)
    (fun _ => rfl)
  obtain ⟨m,hm⟩ := m
  obtain ⟨B,hB,hs,hT,_⟩ := marked_sphere_mesh s (m.trans e) (hm.trans ef)
  let _ : ChartedSpace SlicePlane (frontier (solid s)) := (charted_tetrahedron_boundary s).some
  let _ : ChartedSpace SlicePlane B.space := hs.symm ▸ (m.trans e).chartedSpace
  have hv : B.vertices.Finite := B.vertices_eq ▸ hB.biUnion fun f _ => f.finite_toSet
  obtain ⟨t,ht,hn⟩ := not_subset.mp (show ¬ Ioo a b ⊆ height q '' B.vertices from
    fun h => Ioo_infinite hab ((hv.image _).subset h))
  obtain ⟨ι,hι,J,hd,hj⟩ := regular_mesh_polygons B hB hT q t (fun v hv he => hn ⟨v,hv,he⟩)
  let _ := hι
  let F := (finite_range J).toFinset
  refine ⟨t,ht,F,?_,fun w => ?_⟩
  · intro L hL K hK hn
    obtain ⟨i,rfl⟩ := (finite_range J).mem_toFinset.mp hL
    obtain ⟨j,rfl⟩ := (finite_range J).mem_toFinset.mp hK
    exact hd (fun h => hn (congrArg J h))
  · have test : (w,t) ∈ S ↔ w ∈ (Slicing.level q t) ⁻¹' B.space := by
      rw [hs,mem_preimage]
      exact (Q.symm.injective.mem_set_image).symm
    rw [test,hj,mem_iUnion]
    exact ⟨fun ⟨i,hi⟩ => ⟨J i,(finite_range J).mem_toFinset.mpr (mem_range_self _),hi⟩,
      fun ⟨L,hL,hw⟩ => by obtain ⟨i,rfl⟩ := (finite_range J).mem_toFinset.mp hL; exact ⟨i,hw⟩⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
