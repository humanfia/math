-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MeshEngulfment.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.Engulfment
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.Section
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalSchoenflies

open Set Function Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

private theorem face_formula (b : AffineBasis (Fin 4) ℝ R3) (J : Finset (Fin 4)) :
    simplexFace b J = convexHull ℝ (b '' (J : Set (Fin 4))) := rfl

private theorem facets_formula (b : AffineBasis (Fin 4) ℝ R3) (J I : Finset (Fin 4)) :
    attachingFacets b J I = ⋃ i ∈ I, simplexFace b (J.erase i) := rfl

private theorem extend_triangle_vertices {p : Fin 3 → R3} (hp : AffineIndependent ℝ p) :
    ∃ (b : AffineBasis (Fin 4) ℝ R3) (a : Fin 3 ↪ Fin 4), ∀ i, b (a i) = p i := by
  classical
  obtain ⟨s,hs,hi,ht⟩ := exists_subset_affineIndependent_affineSpan_eq_top hp.range
  let c : AffineBasis s ℝ R3 := ⟨Subtype.val,hi,by rwa [Subtype.range_coe]⟩
  let : Fintype s := c.setFinite.fintype
  let e : s ≃ Fin 4 := Fintype.equivOfCardEq (by rw [c.card_eq_finrank_add_one]; simp [R3])
  let j : Fin 3 ↪ s := ⟨fun i => ⟨p i,hs (mem_range_self i)⟩,fun _ _ h => hp.injective (congrArg Subtype.val h)⟩
  refine ⟨c.reindex e,j.trans e.toEmbedding,fun i => ?_⟩
  change c (e.symm (e (j i))) = p i
  rw [e.symm_apply_apply]
  rfl

/-- Express the image of a triangle and both possible attachments in the
coordinates of one ambient tetrahedron. -/
private theorem physical_triangle {p : Fin 3 → Plane} (hp : AffineIndependent ℝ p)
    (L : Plane →ᵃ[ℝ] R3) (hL : Injective L) :
    ∃ (b : AffineBasis (Fin 4) ℝ R3) (J I A : Finset (Fin 4)),
      J.Nonempty ∧ I.Nonempty ∧ I ⊆ J ∧ (J \ I).Nonempty ∧
      A.Nonempty ∧ A ⊆ J ∧ (J \ A).Nonempty ∧
      L '' convexHull ℝ (range p) = simplexFace b J ∧
      L '' segment ℝ (p 0) (p 1) = attachingFacets b J I ∧
      L '' (segment ℝ (p 0) (p 2) ∪ segment ℝ (p 1) (p 2)) = attachingFacets b J A := by
  classical
  obtain ⟨b,a,hb⟩ := extend_triangle_vertices (hp.map' L hL)
  let J : Finset (Fin 4) := {a 0,a 1,a 2}
  have ne01 : a 0 ≠ a 1 := a.injective.ne (by decide)
  have ne02 : a 0 ≠ a 2 := a.injective.ne (by decide)
  have ne12 : a 1 ≠ a 2 := a.injective.ne (by decide)
  have er0 : J.erase (a 0) = {a 1,a 2} := by ext x; simp [J]
  have er1 : J.erase (a 1) = {a 0,a 2} := by ext x; simp [J]; grind
  have er2 : J.erase (a 2) = {a 0,a 1} := by ext x; simp [J]; grind
  refine ⟨b,J,{a 2},{a 0,a 1},⟨a 0,by simp [J]⟩,by simp,
    by simp [J],⟨a 0,by simp [J,ne02]⟩,by simp,by simp [J],
    ⟨a 2,by simp [J,ne02.symm,ne12.symm]⟩,?_,?_,?_⟩
  · rw [L.image_convexHull,← range_comp]
    have eq : range (L ∘ p) = {(L ∘ p) 0,(L ∘ p) 1,(L ∘ p) 2} := by
      ext x
      simp [Set.range,Fin.exists_fin_succ,eq_comm]
    simp [eq,face_formula,J,hb]
  · simp only [facets_formula,Finset.mem_singleton,Set.iUnion_iUnion_eq_left,er2]
    simp [face_formula,hb,convexHull_pair,image_segment]
  · have facets : attachingFacets b J {a 0,a 1} =
        simplexFace b (J.erase (a 0)) ∪ simplexFace b (J.erase (a 1)) := by
      simp [facets_formula]
    rw [facets,er0,er1]
    simp [face_formula,hb,convexHull_pair,image_union,image_segment,union_comm]


/-- Engulf an embedded planar mesh in any open neighborhood of its spatial
image. A geometrically free triangle meets the rest in one edge or two.
The ambient compression at each such step is supported inside the neighborhood. -/
theorem engulf_embedded_polygon_mesh (M : TriangleMesh) (K : PolygonalCircle)
    (support : M.toPlaneComplex.support = K.closedRegion) (f : Plane → R3)
    (cf : ContinuousOn f M.toPlaneComplex.support) (inj : InjOn f M.toPlaneComplex.support)
    (aff : ∀ T : M.Triangle, ∃ L : Plane →ᵃ[ℝ] R3, EqOn f L (M.triangleCarrier T.1))
    {W : Set R3} (hW : IsOpen W) (inside : MapsTo f M.toPlaneComplex.support W) :
    EngulfedIn (f '' M.toPlaneComplex.support) W := by
  classical
  induction hn : M.triangles.card using Nat.strong_induction_on generalizing M K with
  | ind n ih =>
    have any : M.triangles.Nonempty := by
      by_contra hempty
      have h : K.closedRegion = ∅ := by
        rw [← support,M.toPlaneComplex_support,Finset.not_nonempty_iff_eq_empty.mp hempty]
        simp
      have hv : K.vertex 0 ∈ K.closedRegion := K.closedRegion_eq_union ▸ Or.inr (K.vertex_mem_carrier 0)
      rw [h] at hv
      exact hv
    have one (T : M.Triangle) : M.triangleCarrier T.1 ⊆ M.toPlaneComplex.support := by
      rw [M.support_eq_eraseTriangle_union_triangleCarrier T.2]
      exact subset_union_right
    have frame (T : M.Triangle) (k : Fin 3) :
        ∃ (b : AffineBasis (Fin 4) ℝ R3) (J I A : Finset (Fin 4)),
          J.Nonempty ∧ I.Nonempty ∧ I ⊆ J ∧ (J \ I).Nonempty ∧
          A.Nonempty ∧ A ⊆ J ∧ (J \ A).Nonempty ∧
          f '' M.triangleCarrier T.1 = simplexFace b J ∧
          f '' segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 1) =
            attachingFacets b J I ∧
          f '' (segment ℝ (M.freeTriangleOrder T k 0) (M.freeTriangleOrder T k 2) ∪
            segment ℝ (M.freeTriangleOrder T k 1) (M.freeTriangleOrder T k 2)) =
            attachingFacets b J A := by
      let p := M.freeTriangleOrder T k
      have hull : convexHull ℝ (range p) = M.triangleCarrier T.1 := by
        rw [show range p = _ from M.range_freeTriangleOrder T k]
        rfl
      obtain ⟨L,hL⟩ := aff T
      have li : Injective L := affine_injective_of_interior L (fun x hx y hy eq =>
        inj (one T hx) (one T hy) ((hL hx).trans (eq.trans (hL hy).symm)))
        (M.interior_triangleCarrier_nonempty T)
      have seg (i j : Fin 3) : segment ℝ (p i) (p j) ⊆ M.triangleCarrier T.1 := by
        rw [← hull]
        exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_range_self i))
          (subset_convexHull ℝ _ (mem_range_self j))
      obtain ⟨b,J,I,A,hJ,hI,subI,properI,hA,subA,properA,tri,base,apex⟩ :=
        physical_triangle (M.freeTriangleOrder_affineIndependent T k) L li
      exact ⟨b,J,I,A,hJ,hI,subI,properI,hA,subA,properA,hL.image_eq.trans (hull ▸ tri),
        (hL.mono (seg 0 1)).image_eq.trans base,
        (hL.mono (union_subset (seg 0 2) (seg 1 2))).image_eq.trans apex⟩
    by_cases hc : M.triangles.card = 1
    · obtain ⟨t,ht⟩ := Finset.card_eq_one.mp hc
      let T : M.Triangle := ⟨t,by rw [ht]; simp⟩
      have eq : M.toPlaneComplex.support = M.triangleCarrier T.1 := by
        change M.toPlaneComplex.support = M.triangleCarrier t
        rw [M.toPlaneComplex_support,ht]
        simp [LeanEval.Topology.ClassificationOfSurfaces.Moise.TriangleMesh.triangleCarrier]
      obtain ⟨b,J,_,_,hJ,_,_,_,_,_,_,htri,_,_⟩ := frame T 0
      rw [eq,htri]
      exact engulf_simplex_face b J hW hJ (htri ▸ (image_subset_iff.mpr (inside.mono_left (one T))))
    have more : 1 < M.triangles.card := by have := Finset.card_pos.mpr any; omega
    obtain ⟨T,_,_,hfree,_⟩ := M.exists_two_geometricallyFreeTriangles_of_polygonalDisk K support more
    obtain ⟨k,hk⟩ := hfree
    let R := (M.eraseTriangle T.1).toPlaneComplex.support
    have sub : R ⊆ M.toPlaneComplex.support := M.eraseTriangle_support_subset T.1
    have cut : M.toPlaneComplex.support = R ∪ M.triangleCarrier T.1 :=
      M.support_eq_eraseTriangle_union_triangleCarrier T.2
    have tailDisk (K' : PolygonalCircle) (es : R = K'.closedRegion) : EngulfedIn (f '' R) W := by
      have less := M.card_eraseTriangle_triangles T.2
      exact ih (M.eraseTriangle T.1).triangles.card (by omega) (M.eraseTriangle T.1) K' es
        (cf.mono sub) (inj.mono sub) (fun t => aff ⟨t.1,Finset.mem_of_mem_erase t.2⟩)
        (inside.mono_left sub) rfl
    obtain ⟨b,J,I,A,_,hI,subI,properI,hA,subA,properA,tri,base,apex⟩ := frame T k
    have attach (K' : PolygonalCircle) (es : R = K'.closedRegion) (B : Finset (Fin 4))
        (hB : B.Nonempty) (subB : B ⊆ J) (proper : (J \ B).Nonempty)
        (hit : f '' (R ∩ M.triangleCarrier T.1) = attachingFacets b J B) :
        EngulfedIn (f '' M.toPlaneComplex.support) W := by
      have compact : IsCompact R := es ▸ K'.isCompact_closedRegion
      have contact : simplexFace b J ∩ f '' R = attachingFacets b J B := by
        rw [← tri, inter_comm, ← inj.image_inter sub (one T)]
        exact hit
      have glued := engulf_simplex_attachment hW (compact.image_of_continuousOn (cf.mono sub)).isClosed
        (tailDisk K' es) b J B hB subB proper contact (sdiff_subset.trans (tri ▸
          (image_subset_iff.mpr (inside.mono_left (one T)))))
      rwa [cut,image_union,tri]
    rcases hk with hk | hk
    · obtain ⟨_,K',_,_,_,es⟩ := PolygonalCircle.TriangleMesh.exists_supported_polygonalDisk_move_of_oneEdgeFree
        M K support T k hk more univ isOpen_univ (subset_univ _)
      apply attach K' es A hA subA properA
      rw [show R ∩ M.triangleCarrier T.1 = _ from
        M.eraseTriangle_support_inter_triangleCarrier_of_oneEdgeFree T k hk]
      exact apex
    · obtain ⟨K',es,ec⟩ := M.exists_polygonalDisk_eraseTriangle_of_twoEdgeFree K support T k hk
      apply attach K' es I hI subI properI
      rw [show R = _ from es,ec]
      exact base

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
