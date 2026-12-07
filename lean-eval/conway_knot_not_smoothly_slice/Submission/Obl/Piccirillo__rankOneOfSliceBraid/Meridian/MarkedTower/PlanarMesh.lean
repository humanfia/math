-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/PlanarMesh.lean.
-- Adapted from o150/x0392 at 715ed45, PlanarMesh.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalPolyhedron

open Set Metric Function
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (TriangleMesh)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise.PolygonalCircle
  (enclosingTriangleVertices enclosingTriangleVertices_affineIndependent closedBall_subset_enclosingTriangle)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

private theorem triangle_misses_line (M : TriangleMesh) (t : M.Triangle)
    (f : Plane →ᵃ[ℝ] ℝ) (fs : Surjective f) (mono : M.IsMonochromatic f) :
    ∀ x ∈ interior (M.triangleCarrier t.val), f x ≠ 0 := by
  intro x hx
  have cf := f.continuous_of_finiteDimensional
  have sign {S : Set ℝ} (co : Convex ℝ S) (v : ∀ a ∈ t.val, f (M.position a) ∈ S) :
      f x ∈ interior S := by
    change x ∈ f ⁻¹' interior S
    rw [(f.isOpenMap cf fs).preimage_interior_eq_interior_preimage cf]
    apply interior_mono (t := f ⁻¹' S) _ hx
    apply convexHull_min _ (co.affine_preimage f)
    rintro _ ⟨a,ha,rfl⟩
    exact v a ha
  rcases mono t.val t.property with h|h
  · have hh := sign (convex_Ici 0) h
    rw [interior_Ici] at hh
    exact ne_of_gt hh
  · have hh := sign (convex_Iic 0) h
    rw [interior_Iic] at hh
    exact ne_of_lt hh

/-- A compact regular closed planar set whose boundary is carried by finitely
many lines has a finite face-to-face mesh of nondegenerate triangles. -/
theorem mesh_of_frontier_lines {W : Set Plane} (compact : IsCompact W)
    (reg : closure (interior W) = W) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (nonconstant : ∀ l ∈ lines, Surjective l)
    (bd : ∀ x ∈ frontier W, ∃ l ∈ lines, l x = 0) :
    ∃ M : TriangleMesh, M.toPlaneComplex.support = W := by
  classical
  obtain ⟨r,hr⟩ := compact.isBounded.subset_closedBall (0 : Plane)
  let R := max r 1
  have pos : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  let seed := LeanEval.Topology.ClassificationOfSurfaces.Moise.TriangleMesh.single
    (enclosingTriangleVertices R) (enclosingTriangleVertices_affineIndependent pos)
  let M := seed.refineByLines lines
  have covered : W ⊆ M.toPlaneComplex.support := by
    rw [show M.toPlaneComplex.support = seed.toPlaneComplex.support from seed.refineByLines_support _,
      LeanEval.Topology.ClassificationOfSurfaces.Moise.TriangleMesh.single_support]
    exact hr.trans ((closedBall_subset_closedBall (le_max_left r 1)).trans (closedBall_subset_enclosingTriangle pos))
  let take (t : Finset M.Vertex) := M.triangleCarrier t ⊆ W
  let N := M.restrictTriangles take
  have mem (t : Finset M.Vertex) : t ∈ N.triangles ↔ t ∈ M.triangles ∧ take t :=
    M.mem_restrictTriangles_triangles take
  have outer : N.toPlaneComplex.support ⊆ W := by
    rw [LeanEval.Topology.ClassificationOfSurfaces.Moise.TriangleMesh.toPlaneComplex_support]
    intro x hx
    obtain ⟨t,ht,hx⟩ := mem_iUnion₂.mp hx
    exact ((mem t).mp ht).2 hx
  refine ⟨N,Subset.antisymm outer ?_⟩
  rw [← reg]
  apply closure_minimal _ N.toPlaneComplex.isCompact_support.isClosed
  intro x hx
  have hm := covered (interior_subset hx)
  rw [LeanEval.Topology.ClassificationOfSurfaces.Moise.TriangleMesh.toPlaneComplex_support] at hm ⊢
  obtain ⟨t,ht,hxt⟩ := mem_iUnion₂.mp hm
  let P := M.triangleCarrier t
  have regular : closure (interior P) = P := M.closure_interior_triangleCarrier ⟨t,ht⟩
  have dis : interior P ⊆ (frontier W)ᶜ := by
    intro y hy hh
    obtain ⟨l,hl,zero⟩ := bd y hh
    exact triangle_misses_line M ⟨t,ht⟩ l (nonconstant l hl)
      (seed.refineByLines_isMonochromatic_of_mem lines hl) y hy zero
  have pc : IsPreconnected (interior P) := (convex_convexHull ℝ _).interior.isPreconnected
  have sides := pc.subset_or_subset isOpen_interior (isOpen_interior (s := Wᶜ))
    (disjoint_compl_right.mono interior_subset interior_subset) (compl_frontier_eq_union_interior (s := W) ▸ dis)
  have hit : (interior W ∩ interior P).Nonempty :=
    Nonempty.of_closure ⟨x,isOpen_interior.inter_closure ⟨hx,regular.symm ▸ hxt⟩⟩
  have inside := sides.resolve_right (fun hh => by
    obtain ⟨y,hy,hy'⟩ := hit
    exact interior_subset (hh hy') (interior_subset hy))
  have accept : take t := by
    change P ⊆ W
    rw [← regular,← reg]
    exact closure_mono inside
  exact mem_iUnion₂.mpr ⟨t,(mem t).mpr ⟨ht,accept⟩,hxt⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
