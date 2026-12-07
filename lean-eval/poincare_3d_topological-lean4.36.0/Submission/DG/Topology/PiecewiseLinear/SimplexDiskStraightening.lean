-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/PlanarDiskSubdivision.lean, DifferentialGeometry/Topology/PiecewiseLinear/TriangleSubcomplex.lean, DifferentialGeometry/Topology/PiecewiseLinear/PlanarRelativeDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/PlanarFreeFace.lean, DifferentialGeometry/Topology/PiecewiseLinear/PlanarSubcomplex.lean, DifferentialGeometry/Topology/PiecewiseLinear/PlanarRelativeSubcomplex.lean, DifferentialGeometry/Topology/PiecewiseLinear/PlanarChartDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/SimplexDiskDeletion.lean, DifferentialGeometry/Topology/PiecewiseLinear/FreeFaceTransport.lean, DifferentialGeometry/Topology/PiecewiseLinear/FaceStarTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/SimplexDiskStraightening.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.PlanarSchoenflies
import Submission.DG.Topology.PiecewiseLinear.StarSubdivision
import Submission.DG.Topology.PiecewiseLinear.BallSphereLink
import Submission.DG.Topology.PiecewiseLinear.GeneratedSubcomplex
import Submission.DG.Topology.PiecewiseLinear.TriangleDeletion
import Submission.DG.Topology.PiecewiseLinear.FaceStarBoundary
import Submission.DG.Topology.PiecewiseLinear.AffineImageTransport
import Submission.DG.Topology.PiecewiseLinear.BoundaryTraceTransport
import Submission.DG.Topology.PiecewiseLinear.SimplexCornerChart
import Submission.DG.Topology.PiecewiseLinear.FrontierBoundary

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarDiskSubdivision.lean ======
section


open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise
  (Plane standardTrianglePosition standardTrianglePosition_affineIndependent)

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E]

theorem exists_isSubdivision_subcomplex_isGlueIso_planar
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {D : Set E} (hD : IsPLBall 2 D) (hDK : D ⊆ K.space) :
    ∃ (R A : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ Plane)
      (φ : E → Plane) (ψ : Plane → E),
      IsSubdivision R K ∧ R.faces.Finite ∧ A.faces ⊆ R.faces ∧ A.faces.Finite ∧
      A.space = D ∧ L.faces.Finite ∧ IsPLBall 2 L.space ∧ IsGlueIso A L φ ψ ∧
      ∀ s ∈ R.faces, ∃ v ∈ K.vertices, (⋃ w ∈ s, closedStar R w) ⊆ openStar K v := by
  classical
  obtain ⟨R₀, hR₀, hR₀fin, hD₀, hstars₀⟩ :=
    exists_isSubdivision_subcomplexes_closedStars_subset_openStar K
      (fun _ : Unit => D) (fun _ => hD.isPolyhedron) (fun _ => hDK)
  let _ : Finite R₀.faces := hR₀fin.to_subtype
  let A₀ := restrict R₀ D
  let _ : Finite A₀.faces := (restrict_faces_finite R₀ D).to_subtype
  have hA₀ : A₀.space = D := hD₀ ()
  let Q : Set Plane := convexHull ℝ (range standardTrianglePosition)
  have hQ : IsPLBall 2 Q := isPLBall_two_of_isTriangle
    ⟨standardTrianglePosition, standardTrianglePosition_affineIndependent, rfl⟩
  obtain ⟨C, hCfin, hCspace⟩ := hQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite C.faces := hCfin.to_subtype
  obtain ⟨f, hf⟩ := hD
  obtain ⟨g, hg⟩ := hQ
  let φ := g ∘ Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
  have hφ : IsPLHomeomorphOn φ A₀.space C.space := by
    rw [hA₀, hCspace]
    exact hf.symm.trans hg
  obtain ⟨A, L, ψ, hA, hAfin, hL, hLfin, hiso, -⟩ :=
    exists_isGlueIso_of_isPLHomeomorphOn A₀ C hφ
  let _ : Finite A.faces := hAfin.to_subtype
  have hc := centroid_mem_openSimplex_of_mem_faces R₀
  let R := relDerived (restrict_faces_subset R₀ D) hA hc
  have hR : IsSubdivision R R₀ := relDerived_isSubdivision _ _ _
  have hAR : A.faces ⊆ R.faces := faces_subset_relDerived _ _ _
  have hRfin : R.faces.Finite := relDerived_faces_finite _ _ _
  have hAL : IsPLBall 2 L.space := by
    rw [hL.space_eq, hCspace]
    exact ⟨g, hg⟩
  have hcover₀ : ∀ t ∈ R₀.faces,
      ∃ v : K.vertices, (⋃ w ∈ t, closedStar R₀ w) ⊆ openStar K v := by
    intro t ht
    obtain ⟨v, hv, hvt⟩ := hstars₀ t ht
    exact ⟨⟨v, hv⟩, hvt⟩
  refine ⟨R, A, L, φ, ψ, hR.trans hR₀, hRfin, hAR, hAfin,
    hA.space_eq.trans hA₀, hLfin, hAL, hiso, ?_⟩
  intro s hs
  obtain ⟨v, hv⟩ := hR.closedStars_subset_cover hcover₀ s hs
  exact ⟨v, v.property, hv⟩

theorem exists_isSubdivision_isGlueIso_planar [DecidableEq Plane]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space) :
    ∃ (A : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ Plane)
      (φ : E → Plane) (ψ : Plane → E), IsSubdivision A K ∧ A.faces.Finite ∧
        L.faces.Finite ∧ IsPLBall 2 L.space ∧ IsGlueIso A L φ ψ := by
  classical
  let Q : Set Plane := convexHull ℝ (range standardTrianglePosition)
  have hQ : IsPLBall 2 Q := isPLBall_two_of_isTriangle
    ⟨standardTrianglePosition, standardTrianglePosition_affineIndependent, rfl⟩
  obtain ⟨C, hCfin, hCspace⟩ := hQ.isPolyhedron.exists_simplicialComplex
  have : Finite C.faces := hCfin.to_subtype
  obtain ⟨f, hf⟩ := hK
  obtain ⟨g, hg⟩ := hQ
  have hφ : IsPLHomeomorphOn (g ∘ Function.invFunOn f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))) K.space C.space := by
    rw [hCspace]
    exact hf.symm.trans hg
  obtain ⟨A, L, ψ, hA, hAfin, hL, hLfin, hiso, -⟩ := exists_isGlueIso_of_isPLHomeomorphOn K C hφ
  refine ⟨A, L, _, ψ, hA, hAfin, hLfin, ?_, hiso⟩
  rw [hL.space_eq, hCspace]
  exact ⟨g, hg⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarDiskSubdivision.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TriangleSubcomplex.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def triangleSubcomplexIn (K : Geometry.SimplicialComplex ℝ E) (U : Set E) :
    Geometry.SimplicialComplex ℝ E :=
  subcomplexGeneratedBy K {t | t.card = 3 ∧ convexHull ℝ (t : Set E) ⊆ U}

theorem triangleSubcomplexIn_faces_subset (K : Geometry.SimplicialComplex ℝ E) (U : Set E) :
    (triangleSubcomplexIn K U).faces ⊆ K.faces := subcomplexGeneratedBy_faces_subset K _

theorem triangleSubcomplexIn_faces_finite (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (U : Set E) : (triangleSubcomplexIn K U).faces.Finite := subcomplexGeneratedBy_faces_finite K _

theorem triangleSubcomplexIn_space_subset (K : Geometry.SimplicialComplex ℝ E) (U : Set E) :
    (triangleSubcomplexIn K U).space ⊆ U := by
  rw [triangleSubcomplexIn, subcomplexGeneratedBy_space]
  exact iUnion₂_subset fun t ht => ht.2.2

theorem exists_face_superset_card_eq_triangleSubcomplexIn
    (K : Geometry.SimplicialComplex ℝ E) (U : Set E) {s : Finset E}
    (hs : s ∈ (triangleSubcomplexIn K U).faces) :
    ∃ t ∈ (triangleSubcomplexIn K U).faces, s ⊆ t ∧ t.card = 3 :=
  exists_face_superset_card_eq_subcomplexGeneratedBy K {t | t.card = 3 ∧ convexHull ℝ (t : Set E) ⊆ U}
    (fun _ ht => ht.2.1) hs

theorem mem_triangleSubcomplexIn_triangle_iff
    (K : Geometry.SimplicialComplex ℝ E) (U : Set E) {s : Finset E} (hscard : s.card = 3) :
    s ∈ (triangleSubcomplexIn K U).faces ↔ s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ U := by
  change s ∈ (subcomplexGeneratedBy K _).faces ↔ _
  rw [mem_subcomplexGeneratedBy_faces_of_card K {t | t.card = 3 ∧ convexHull ℝ (t : Set E) ⊆ U}
    (fun _ ht => ht.2.1) hscard]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hscard, h.2⟩⟩

open Classical in
theorem faceStarComplex_triangleSubcomplexIn_eq
    (K : Geometry.SimplicialComplex ℝ E) (U : Set E) (s : Finset E)
    (hpure : ∀ u ∈ (faceStarComplex K s).faces,
      ∃ v ∈ (faceStarComplex K s).faces, u ⊆ v ∧ v.card = 3)
    (hU : (faceStarComplex K s).space ⊆ U) :
    faceStarComplex (triangleSubcomplexIn K U) s = faceStarComplex K s := by
  have hsub : (faceStarComplex K s).faces ⊆ (triangleSubcomplexIn K U).faces := by
    intro u hu
    obtain ⟨v, hv, huv, hvcard⟩ := hpure u hu
    exact ⟨v, ⟨hv.1, hvcard, ((faceStarComplex K s).convexHull_subset_space hv).trans hU⟩,
      huv, K.nonempty_of_mem_faces hu.1⟩
  ext u
  constructor
  · intro hu
    exact ⟨triangleSubcomplexIn_faces_subset K U hu.1,
      triangleSubcomplexIn_faces_subset K U hu.2⟩
  · intro hu
    refine ⟨hsub hu, hsub ⟨hu.2, ?_⟩⟩
    simpa only [Finset.union_assoc, Finset.union_self] using hu.2

theorem space_eq_triangleSubcomplexIn_union
    (K : Geometry.SimplicialComplex ℝ E) (U B : Set E)
    (hpure : ∀ u ∈ K.faces, ∃ v ∈ K.faces, u ⊆ v ∧ v.card = 3)
    (hcover : ∀ t ∈ K.faces, t.card = 3 →
      convexHull ℝ (t : Set E) ⊆ U ∨ convexHull ℝ (t : Set E) ⊆ B) :
    K.space = (triangleSubcomplexIn K U).space ∪ (K.space ∩ B) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨u, hu, hxu⟩ := K.mem_space_iff.mp hx
    obtain ⟨t, ht, hut, htcard⟩ := hpure u hu
    have hxt := convexHull_mono (Finset.coe_subset.mpr hut) hxu
    rcases hcover t ht htcard with htU | htB
    · exact Or.inl ((triangleSubcomplexIn K U).convexHull_subset_space
        ((mem_triangleSubcomplexIn_triangle_iff K U htcard).mpr ⟨ht, htU⟩) hxt)
    · exact Or.inr ⟨hx, htB hxt⟩
  · exact union_subset (space_mono_of_faces_subset (triangleSubcomplexIn_faces_subset K U))
      inter_subset_left

open Classical in
theorem eraseTriangleComplex_space_eq_triangleSubcomplexIn_union
    (K : Geometry.SimplicialComplex ℝ E) (U B : Set E)
    (hpure : ∀ u ∈ K.faces, ∃ v ∈ K.faces, u ⊆ v ∧ v.card = 3)
    (hcover : ∀ u ∈ K.faces, u.card = 3 →
      convexHull ℝ (u : Set E) ⊆ U ∨ convexHull ℝ (u : Set E) ⊆ B)
    {t : Finset E} (htB : Disjoint (convexHull ℝ (t : Set E)) B) :
    (eraseTriangleComplex K t).space =
      (eraseTriangleComplex (triangleSubcomplexIn K U) t).space ∪ (K.space ∩ B) := by
  rw [eraseTriangleComplex_space K t, eraseTriangleComplex_space (triangleSubcomplexIn K U) t]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨u, ⟨hu, hucard, hut⟩, hxu⟩ := mem_iUnion₂.mp hx
    rcases hcover u hu hucard with huU | huB
    · exact Or.inl (mem_iUnion₂.mpr ⟨u,
        ⟨(mem_triangleSubcomplexIn_triangle_iff K U hucard).mpr ⟨hu, huU⟩, hucard, hut⟩, hxu⟩)
    · exact Or.inr ⟨K.convexHull_subset_space hu hxu, huB hxu⟩
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨u, ⟨hu, hucard, hut⟩, hxu⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨u, ⟨triangleSubcomplexIn_faces_subset K U hu, hucard, hut⟩, hxu⟩
    · obtain ⟨u, hu, hxu⟩ := K.mem_space_iff.mp hx.1
      obtain ⟨v, hv, huv, hvcard⟩ := hpure u hu
      have hxv := convexHull_mono (Finset.coe_subset.mpr huv) hxu
      refine mem_iUnion₂.mpr ⟨v, ⟨hv, hvcard, ?_⟩, hxv⟩
      intro hvt
      exact Set.disjoint_left.mp htB (hvt ▸ hxv) hx.2

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TriangleSubcomplex.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarRelativeDeletion.lean ======
section


open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open LeanEval.Topology.ClassificationOfSurfaces.Moise.PolygonalCircle

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLBall.image_eq_of_image_frontier_eq {P : Set Plane}
    (hP : IsPLBall 2 P) (g : Plane ≃ₜ Plane)
    (hfrontier : g '' frontier P = frontier P) : g '' P = P := by
  obtain ⟨J, hJ⟩ := exists_polygonalCircle_of_isPLBall_two hP
  have hcompact : IsCompact (g '' P) := hP.isPolyhedron.isCompact.image g.continuous
  have hboundary : frontier (g '' P) = J.carrier := by
    rw [← g.image_frontier, hfrontier, ← hJ, J.frontier_closedRegion]
  have hinterior : (interior (g '' P)).Nonempty := by
    rw [← g.image_interior]
    exact hP.interior_nonempty.image g
  exact (J.eq_closedRegion_of_isCompact_frontier_eq hcompact hboundary hinterior).trans hJ

namespace TriangleMesh

theorem isPLBall_triangleCarrier (M : TriangleMesh) (T : M.Triangle) :
    IsPLBall 2 (M.triangleCarrier T.1) := by
  apply isPLBall_two_of_isTriangle
  refine ⟨M.position ∘ M.orderedVertex T, M.orderedVertex_affineIndependent T, ?_⟩
  rw [Set.range_comp, M.range_orderedVertex T]
  rfl

theorem image_support_eq_eraseTriangle_of_restrictTriangles
    (M : TriangleMesh) (p : Finset M.Vertex → Prop) [DecidablePred p]
    (t : Finset M.Vertex) (hpt : p t) (f : Plane → Plane)
    (hlocal : f '' (M.restrictTriangles p).toPlaneComplex.support =
      ((M.restrictTriangles p).eraseTriangle t).toPlaneComplex.support)
    (houtside : ∀ u ∈ M.triangles, ¬p u → f '' M.triangleCarrier u = M.triangleCarrier u) :
    f '' M.toPlaneComplex.support = (M.eraseTriangle t).toPlaneComplex.support := by
  let N := M.restrictTriangles p
  let L := M.restrictTriangles fun u => ¬p u
  have hsupport : M.toPlaneComplex.support = N.toPlaneComplex.support ∪ L.toPlaneComplex.support :=
      by
    rw [M.toPlaneComplex_support, N.toPlaneComplex_support, L.toPlaneComplex_support]
    change (⋃ u ∈ M.triangles, M.triangleCarrier u) =
      (⋃ u ∈ M.triangles.filter p, M.triangleCarrier u) ∪
        ⋃ u ∈ M.triangles.filter (fun v => ¬p v), M.triangleCarrier u
    ext x
    simp only [mem_iUnion, Finset.mem_filter, mem_union]
    constructor
    · rintro ⟨u, hu, hxu⟩
      by_cases hpu : p u
      · exact Or.inl ⟨u, ⟨hu, hpu⟩, hxu⟩
      · exact Or.inr ⟨u, ⟨hu, hpu⟩, hxu⟩
    · rintro (⟨u, ⟨hu, _⟩, hxu⟩ | ⟨u, ⟨hu, _⟩, hxu⟩)
      · exact ⟨u, hu, hxu⟩
      · exact ⟨u, hu, hxu⟩
  have herase : (M.eraseTriangle t).toPlaneComplex.support =
      (N.eraseTriangle t).toPlaneComplex.support ∪ L.toPlaneComplex.support := by
    rw [(M.eraseTriangle t).toPlaneComplex_support,
      (N.eraseTriangle t).toPlaneComplex_support, L.toPlaneComplex_support]
    change (⋃ u ∈ M.triangles.erase t, M.triangleCarrier u) =
      (⋃ u ∈ (M.triangles.filter p).erase t, M.triangleCarrier u) ∪
        ⋃ u ∈ M.triangles.filter (fun v => ¬p v), M.triangleCarrier u
    ext x
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_erase, mem_union]
    constructor
    · rintro ⟨u, ⟨hut, hu⟩, hxu⟩
      by_cases hpu : p u
      · exact Or.inl ⟨u, ⟨hut, hu, hpu⟩, hxu⟩
      · exact Or.inr ⟨u, ⟨hu, hpu⟩, hxu⟩
    · rintro (⟨u, ⟨hut, hu, _⟩, hxu⟩ | ⟨u, ⟨hu, hpu⟩, hxu⟩)
      · exact ⟨u, ⟨hut, hu⟩, hxu⟩
      · exact ⟨u, ⟨fun h => hpu (h ▸ hpt), hu⟩, hxu⟩
  have hL : f '' L.toPlaneComplex.support = L.toPlaneComplex.support := by
    rw [L.toPlaneComplex_support, image_iUnion]
    apply iUnion_congr
    intro u
    rw [image_iUnion]
    apply iUnion_congr
    intro hu
    have huData := (M.mem_restrictTriangles_triangles (fun u => ¬p u)).mp hu
    exact houtside u huData.1 huData.2
  rw [hsupport, image_union, hlocal, hL, herase]

private theorem card_inter_le_one_of_subset_edge (M : TriangleMesh)
    (u t e : Finset M.Vertex) (he : e.card = 2) (hsub : u ∩ t ⊆ e) (hnot : ¬e ⊆ u) :
    (u ∩ t).card ≤ 1 := by
  by_contra h
  have heq : u ∩ t = e := Finset.eq_of_subset_of_card_le hsub (by rw [he]; omega)
  apply hnot
  rw [← heq]
  exact Finset.inter_subset_left

theorem inter_subset_freeTriangleBaseEdge_of_oneEdgeFree
    (M : TriangleMesh) (T : M.Triangle) (k : Fin 3)
    (hfree : M.IsOneEdgeFreeTriangle T k) {u : Finset M.Vertex} (hu : u ∈ M.triangles)
    (hapex : M.orderedVertex T k ∉ u) :
    u ∩ T.1 ⊆ M.freeTriangleBaseEdge T k ∧ (u ∩ T.1).card ≤ 1 := by
  have hsub : u ∩ T.1 ⊆ M.freeTriangleBaseEdge T k := by
    intro v hv
    have hvT : v ∈ Set.range (M.orderedVertex T) := by
      rw [M.range_orderedVertex T]
      exact (Finset.mem_inter.mp hv).2
    obtain ⟨i, rfl⟩ := hvT
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
    intro hik
    exact hapex (hik ▸ (Finset.mem_inter.mp hv).1)
  have hnot : ¬M.freeTriangleBaseEdge T k ⊆ u := by
    intro hbase
    have hboundary := M.isBoundaryEdge_freeTriangleBaseEdge_of_oneEdgeFree T k hfree
    have huInc : u ∈ M.incidentTriangles (M.freeTriangleBaseEdge T k) :=
      M.mem_incidentTriangles_iff.mpr ⟨hu, hbase⟩
    have hTInc : T.1 ∈ M.incidentTriangles (M.freeTriangleBaseEdge T k) :=
      M.mem_incidentTriangles_iff.mpr ⟨T.2, M.freeTriangleBaseEdge_subset T k⟩
    have huT : u = T.1 := Finset.card_le_one.mp hboundary.2.le u huInc T.1 hTInc
    exact hapex (huT ▸ M.orderedVertex_mem T k)
  exact ⟨hsub, card_inter_le_one_of_subset_edge M u T.1 (M.freeTriangleBaseEdge T k)
    (M.freeTriangleBaseEdge_card T k) hsub hnot⟩

theorem inter_subset_freeTriangleBaseEdge_of_twoEdgeFree
    (M : TriangleMesh) (hM : IsPLBall 2 M.toPlaneComplex.support)
    (T : M.Triangle) (k : Fin 3) (hfree : M.IsTwoEdgeFreeTriangle T k)
    {u : Finset M.Vertex} (hu : u ∈ M.triangles) (hbase : ¬M.freeTriangleBaseEdge T k ⊆ u) :
    u ∩ T.1 ⊆ M.freeTriangleBaseEdge T k ∧ (u ∩ T.1).card ≤ 1 := by
  have huT : u ≠ T.1 := fun h => hbase (h ▸ M.freeTriangleBaseEdge_subset T k)
  obtain ⟨J, hJ⟩ := exists_polygonalCircle_of_isPLBall_two hM
  obtain ⟨J', hregion, hinter⟩ :=
    M.exists_polygonalDisk_eraseTriangle_of_twoEdgeFree J hJ.symm T k hfree
  have hsub : u ∩ T.1 ⊆ M.freeTriangleBaseEdge T k := by
    intro v hv
    obtain ⟨hvu, hvT⟩ := Finset.mem_inter.mp hv
    apply M.vertex_mem_edge_of_position_mem_edgeCarrier T.2 hvT
      (M.freeTriangleBaseEdge_mem_edges T k)
    rw [M.freeTriangleBaseEdge_carrier T k, ← hinter, ← hregion]
    refine ⟨?_, subset_convexHull ℝ _ ⟨v, hvT, rfl⟩⟩
    rw [(M.eraseTriangle T.1).toPlaneComplex_support]
    exact mem_iUnion₂.mpr ⟨u, Finset.mem_erase.mpr ⟨huT, hu⟩,
      subset_convexHull ℝ _ ⟨v, hvu, rfl⟩⟩
  exact ⟨hsub, card_inter_le_one_of_subset_edge M u T.1 (M.freeTriangleBaseEdge T k)
    (M.freeTriangleBaseEdge_card T k) hsub hbase⟩

theorem exists_isPLHomeomorphOn_eraseTriangle_restrictTriangles
    (M : TriangleMesh) (p : Finset M.Vertex → Prop) [DecidablePred p]
    (T : (M.restrictTriangles p).Triangle) (k : Fin 3)
    (hM : IsPLBall 2 (M.restrictTriangles p).toPlaneComplex.support)
    (hfree : (M.restrictTriangles p).IsOneEdgeFreeTriangle T k ∨
      (M.restrictTriangles p).IsTwoEdgeFreeTriangle T k)
    (hmore : 1 < (M.restrictTriangles p).triangles.card)
    (hcommon : ∀ u ∈ M.triangles, ¬p u →
      u ∩ T.1 ⊆ (M.restrictTriangles p).freeTriangleBaseEdge T k)
    (hcard : ∀ u ∈ M.triangles, ¬p u → (u ∩ T.1).card ≤ 1)
    {U : Set Plane} (hU : IsOpen U) (hTU : M.triangleCarrier T.1 ⊆ U) :
    ∃ g : Plane ≃ₜ Plane, IsPLHomeomorphOn g univ univ ∧ EqOn g id Uᶜ ∧
      EqOn g id (frontier (M.restrictTriangles p).toPlaneComplex.support \ M.triangleCarrier T.1) ∧
      (∀ u ∈ M.triangles, ¬p u → g '' M.triangleCarrier u = M.triangleCarrier u) ∧
      g '' M.toPlaneComplex.support = (M.eraseTriangle T.1).toPlaneComplex.support ∧
      g '' (M.restrictTriangles p).toPlaneComplex.support =
        ((M.restrictTriangles p).eraseTriangle T.1).toPlaneComplex.support ∧
      IsPLBall 2 ((M.restrictTriangles p).eraseTriangle T.1).toPlaneComplex.support := by
  let N := M.restrictTriangles p
  have hT : T.1 ∈ M.triangles ∧ p T.1 := (M.mem_restrictTriangles_triangles p).mp T.2
  let T' : M.Triangle := ⟨T.1, hT.1⟩
  let I := {e : Finset M.Vertex // e ∈ M.edges ∧ ∃ u ∈ M.triangles, ¬p u ∧ e ⊆ u}
  let A : I → Set Plane := fun e => convexHull ℝ (M.position '' (e.1 : Set M.Vertex))
  have hA : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      transportedThinKitePatch (N.freeTriangleAffineEquiv T k) δ ∩ A i ⊆
        {N.freeTriangleOrder T k 0, N.freeTriangleOrder T k 1} := by
    intro e
    obtain ⟨u, hu, hpu, heu⟩ := e.2.2
    have hinter : e.1 ∩ T.1 ⊆ u ∩ T.1 := Finset.inter_subset_inter heu subset_rfl
    exact exists_eventually_transportedThinKitePatch_inter_edge_subset_baseEndpoints
      M T' k e.1 e.2.1 (hinter.trans (hcommon u hu hpu))
      ((Finset.card_le_card hinter).trans (hcard u hu hpu))
  obtain ⟨J, hJ⟩ := exists_polygonalCircle_of_isPLBall_two hM
  obtain ⟨g, J', hg, hfix, hboundary, hfamily, hfront, hregion⟩ :
      ∃ (g : Plane ≃ₜ Plane) (J' : PolygonalCircle),
        IsPLHomeomorphOn g univ univ ∧ EqOn g id Uᶜ ∧
        EqOn g id (frontier N.toPlaneComplex.support \ N.triangleCarrier T.1) ∧
        EqOn g id (⋃ i, A i) ∧
        g '' frontier N.toPlaneComplex.support =
          frontier (N.eraseTriangle T.1).toPlaneComplex.support ∧
        (N.eraseTriangle T.1).toPlaneComplex.support = J'.closedRegion := by
    rcases hfree with hfree | hfree
    · exact exists_isPLHomeomorphOn_remove_oneEdgeFree_triangle_fixing_frontier_and_family
        N J hJ.symm T k hfree hmore A hA U hU hTU
    · exact exists_isPLHomeomorphOn_remove_twoEdgeFree_triangle_fixing_frontier_and_family
        N J hJ.symm T k hfree A hA U hU hTU
  have houtside : ∀ u ∈ M.triangles, ¬p u →
      g '' M.triangleCarrier u = M.triangleCarrier u := by
    intro u hu hpu
    apply (isPLBall_triangleCarrier M ⟨u, hu⟩).image_eq_of_image_frontier_eq g
    have hfixu : EqOn g id (frontier (M.triangleCarrier u)) := by
      intro x hx
      obtain ⟨e, hecard, heu, hxe⟩ := M.exists_edge_of_mem_frontier_triangle hu hx
      have he : e ∈ M.edges := Finset.mem_biUnion.mpr
        ⟨u, hu, Finset.mem_powersetCard.mpr ⟨heu, hecard⟩⟩
      exact hfamily (mem_iUnion.mpr ⟨⟨e, he, u, hu, hpu, heu⟩, hxe⟩)
    calc
      g '' frontier (M.triangleCarrier u) = id '' frontier (M.triangleCarrier u) := hfixu.image_eq
      _ = frontier (M.triangleCarrier u) := image_id _
  have hlocal := PolygonalCircle.TriangleMesh.image_support_eq_of_polygonalDisk_frontier
    N J' ⟨T.1, T.2⟩ g (N.eraseTriangle T.1) hfront hregion
  refine ⟨g, hg, hfix, hboundary, houtside,
    image_support_eq_eraseTriangle_of_restrictTriangles M p T.1 hT.2 g hlocal houtside,
    hlocal, ?_⟩
  rw [hregion]
  exact isPLBall_two_closedRegion J'

end TriangleMesh

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarRelativeDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarFreeFace.lean ======
section


open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem iUnion_convexHull_erase_singleton_triangle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (q : Fin 3 → E) (hq : Function.Injective q) :
    ⋃ v ∈ ({q 2} : Finset E),
        convexHull ℝ ((((Finset.univ.image q).erase v : Finset E) : Set E)) =
      segment ℝ (q 0) (q 1) := by
  have h01 : q 0 ≠ q 1 := hq.ne (by decide)
  have h02 : q 0 ≠ q 2 := hq.ne (by decide)
  have h12 : q 1 ≠ q 2 := hq.ne (by decide)
  rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  have himage : Finset.image q ({0, 1, 2} : Finset (Fin 3)) = {q 0, q 1, q 2} := by
    simp
  have herase : ({q 0, q 1, q 2} : Finset E).erase (q 2) = {q 0, q 1} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx2, hx0 | hx1 | hx2'⟩
      · exact Or.inl hx0
      · exact Or.inr hx1
      · exact (hx2 hx2').elim
    · rintro (hx0 | hx1)
      · exact ⟨fun hx2 => h02 (hx0.symm.trans hx2), Or.inl hx0⟩
      · exact ⟨fun hx2 => h12 (hx1.symm.trans hx2), Or.inr (Or.inl hx1)⟩
  rw [himage]
  calc
    (⋃ v ∈ ({q 2} : Finset E),
        convexHull ℝ (((({q 0, q 1, q 2} : Finset E).erase v : Finset E) : Set E))) =
        convexHull ℝ (((({q 0, q 1, q 2} : Finset E).erase (q 2) : Finset E) : Set E)) := by
      simp
    _ = segment ℝ (q 0) (q 1) := by rw [herase, Finset.coe_pair, convexHull_pair]

open Classical in
theorem iUnion_convexHull_erase_pair_triangle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (q : Fin 3 → E) (hq : Function.Injective q) :
    ⋃ v ∈ ({q 0, q 1} : Finset E),
        convexHull ℝ ((((Finset.univ.image q).erase v : Finset E) : Set E)) =
      segment ℝ (q 0) (q 2) ∪ segment ℝ (q 1) (q 2) := by
  have h01 : q 0 ≠ q 1 := hq.ne (by decide)
  have h02 : q 0 ≠ q 2 := hq.ne (by decide)
  have h12 : q 1 ≠ q 2 := hq.ne (by decide)
  rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  have himage : Finset.image q ({0, 1, 2} : Finset (Fin 3)) = {q 0, q 1, q 2} := by
    simp
  have herase0 : ({q 0, q 1, q 2} : Finset E).erase (q 0) = {q 1, q 2} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx0, hx0' | hx1 | hx2⟩
      · exact (hx0 hx0').elim
      · exact Or.inl hx1
      · exact Or.inr hx2
    · rintro (hx1 | hx2)
      · exact ⟨fun hx0 => h01 (hx0.symm.trans hx1), Or.inr (Or.inl hx1)⟩
      · exact ⟨fun hx0 => h02 (hx0.symm.trans hx2), Or.inr (Or.inr hx2)⟩
  have herase1 : ({q 0, q 1, q 2} : Finset E).erase (q 1) = {q 0, q 2} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx1, hx0 | hx1' | hx2⟩
      · exact Or.inl hx0
      · exact (hx1 hx1').elim
      · exact Or.inr hx2
    · rintro (hx0 | hx2)
      · exact ⟨fun hx1 => h01 (hx0.symm.trans hx1), Or.inl hx0⟩
      · exact ⟨fun hx1 => h12 (hx1.symm.trans hx2), Or.inr (Or.inr hx2)⟩
  rw [himage]
  calc
    (⋃ v ∈ ({q 0, q 1} : Finset E),
        convexHull ℝ (((({q 0, q 1, q 2} : Finset E).erase v : Finset E) : Set E))) =
        convexHull ℝ (((({q 0, q 1, q 2} : Finset E).erase (q 0) : Finset E) : Set E)) ∪
          convexHull ℝ (((({q 0, q 1, q 2} : Finset E).erase (q 1) : Finset E) : Set E)) := by
      simp
    _ = segment ℝ (q 0) (q 2) ∪ segment ℝ (q 1) (q 2) := by
      rw [herase0, herase1, Finset.coe_pair, Finset.coe_pair, convexHull_pair,
        convexHull_pair, union_comm]

private theorem mem_planeComplex_cells' (K : PlaneComplex) {s : Finset K.Vertex}
    (hs : s ∈ K.simplexes) (hcard : s.card = 3) : s ∈ K.cells :=
  Finset.mem_filter.mpr ⟨hs, hcard⟩

open Classical in
theorem planeComplexOfSimplicialComplex_eraseTriangle_support
    (K : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces] (t : Finset K.vertices) :
    (((planeComplexOfSimplicialComplex K).toTriangleMesh).eraseTriangle t).toPlaneComplex.support =
      (eraseTriangleComplex K (t.map ⟨Subtype.val, Subtype.val_injective⟩)).space := by
  have hvertices : K.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite K.faces)
  let _ : Fintype K.vertices := hvertices.fintype
  let e : K.vertices ↪ Plane := ⟨Subtype.val, Subtype.val_injective⟩
  let M := (planeComplexOfSimplicialComplex K).toTriangleMesh
  have hmem (u : Finset K.vertices) :
      u ∈ M.triangles ↔ u.map e ∈ K.faces ∧ u.card = 3 := by
    change u ∈ (Finset.univ.filter (fun r : Finset K.vertices => r.map e ∈ K.faces)).filter
      (fun r => r.card = 3) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hcarrier (u : Finset K.vertices) :
      convexHull ℝ ((M.eraseTriangle t).position '' (u : Set K.vertices)) =
        convexHull ℝ ((u.map e : Finset Plane) : Set Plane) := by
    rw [Finset.coe_map]
    rfl
  change (M.eraseTriangle t).toPlaneComplex.support = (eraseTriangleComplex K (t.map e)).space
  rw [TriangleMesh.toPlaneComplex_support, eraseTriangleComplex_space]
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
    have hu' : u ≠ t ∧ u ∈ M.triangles := Finset.mem_erase.mp hu
    have huK := (hmem u).mp hu'.2
    refine mem_iUnion₂.mpr ⟨u.map e, ⟨huK.1, ?_, ?_⟩, ?_⟩
    · exact (Finset.card_map e (s := (u : Finset K.vertices))).trans huK.2
    · exact fun h => hu'.1 (Finset.map_injective e h)
    · exact (hcarrier u) ▸ hxu
  · intro hx
    obtain ⟨u, ⟨huK, hucard, hut⟩, hxu⟩ := mem_iUnion₂.mp hx
    let r := u.subtype (fun v => v ∈ K.vertices)
    have hr : r.map e = u := Finset.subtype_map_of_mem fun v hv =>
      K.down_closed huK (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    have hrmem : r ∈ M.triangles := (hmem r).mpr ⟨hr.symm ▸ huK, by
      rw [← Finset.card_map e, hr, hucard]⟩
    have hrne : r ≠ t := fun h => hut (hr.symm.trans (congrArg (Finset.map e) h))
    refine mem_iUnion₂.mpr ⟨r, Finset.mem_erase.mpr ⟨hrne, hrmem⟩, ?_⟩
    exact (hcarrier r).symm ▸ (show x ∈ convexHull ℝ ((r.map e : Finset Plane) : Set Plane) from
        hr.symm ▸ hxu)

theorem one_lt_triangles_card_of_support_ne_triangleCarrier (M : TriangleMesh)
    (T : M.Triangle) (hne : M.toPlaneComplex.support ≠ M.triangleCarrier T.1) :
    1 < M.triangles.card := by
  have hnonempty : M.triangles.Nonempty := ⟨T.1, T.2⟩
  have hpos : 0 < M.triangles.card := Finset.card_pos.mpr hnonempty
  by_contra h
  have hcard : M.triangles.card = 1 := by omega
  have hsingleton : M.triangles = {T.1} :=
    (Finset.card_eq_one.mp hcard).elim fun t ht => by
      have hT : T.1 = t := Finset.mem_singleton.mp (ht ▸ T.2)
      rwa [← hT] at ht
  apply hne
  simp only [M.toPlaneComplex_support, hsingleton, Finset.mem_singleton,
    iUnion_iUnion_eq_left]
  rfl

open Classical in
theorem exists_isPLHomeomorphOn_eraseTriangleComplex_of_frontier_inter
    (K : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces]
    (hK : IsPLBall 2 K.space) {t s : Finset Plane} (ht : t ∈ K.faces)
    (htcard : t.card = 3) (hst : s ⊆ t) (hscard : s.card = 1 ∨ s.card = 2)
    (htrace : frontier K.space ∩ convexHull ℝ (t : Set Plane) =
      ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset Plane) : Set Plane))
    (hne : K.space ≠ convexHull ℝ (t : Set Plane))
    {U : Set Plane} (hU : IsOpen U) (htU : convexHull ℝ (t : Set Plane) ⊆ U) :
    ∃ g : Plane ≃ₜ Plane, IsPLHomeomorphOn g univ univ ∧ EqOn g id Uᶜ ∧
      EqOn g id (frontier K.space \ convexHull ℝ (t : Set Plane)) ∧
      g '' K.space = (eraseTriangleComplex K t).space ∧
      IsPLBall 2 (eraseTriangleComplex K t).space := by
  have hvertices : K.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite K.faces)
  let _ : Fintype K.vertices := hvertices.fintype
  let e : K.vertices ↪ Plane := ⟨Subtype.val, Subtype.val_injective⟩
  let r := t.subtype (fun v => v ∈ K.vertices)
  have hr : r.map e = t := Finset.subtype_map_of_mem fun v hv =>
    K.down_closed ht (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hrmem : r ∈ (planeComplexOfSimplicialComplex K).simplexes := by
    change r ∈ Finset.univ.filter (fun u => u.map e ∈ K.faces)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.symm ▸ ht⟩
  have hrcard : r.card = 3 := by rw [← Finset.card_map e, hr, htcard]
  let M := (planeComplexOfSimplicialComplex K).toTriangleMesh
  let T : M.Triangle := ⟨r, mem_planeComplex_cells' _ hrmem hrcard⟩
  have hsupport : M.toPlaneComplex.support = K.space :=
    planeComplexOfSimplicialComplex_toTriangleMesh_support K hK
  have hposition : M.position '' (T.1 : Set M.Vertex) = (t : Set Plane) := by
    change ((fun x : K.vertices => (x : Plane)) '' (r : Set K.vertices)) = (t : Set Plane)
    rw [← hr, Finset.coe_map]
    rfl
  have hcarrier : M.triangleCarrier T.1 = convexHull ℝ (t : Set Plane) :=
    congrArg (convexHull ℝ) hposition
  have hmore : 1 < M.triangles.card :=
    one_lt_triangles_card_of_support_ne_triangleCarrier M T (by rwa [hsupport, hcarrier])
  obtain ⟨p, hp, hs⟩ : ∃ p ∈ t, s = {p} ∨ s = t.erase p := by
    rcases hscard with hscard | hscard
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hscard
      exact ⟨p, hst (Finset.mem_singleton_self p), Or.inl rfl⟩
    · obtain ⟨p, hpt, hps⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : s.card < t.card)
      refine ⟨p, hpt, Or.inr (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
      · exact fun v hv => Finset.mem_erase.mpr ⟨fun hvp => hps (hvp ▸ hv), hst hv⟩
      · rw [Finset.card_erase_of_mem hpt, htcard, hscard]
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, M.position (M.orderedVertex T k) = p := by
    have hp' : p ∈ M.position '' (T.1 : Set M.Vertex) := hposition.symm ▸ hp
    rwa [← M.range_orderedVertex T, ← range_comp] at hp'
  let q := M.freeTriangleOrder T k
  have hq : Function.Injective q := (M.freeTriangleOrder_affineIndependent T k).injective
  have hq2 : q 2 = p := by simpa [q, TriangleMesh.freeTriangleOrder] using hk
  have htq : t = Finset.univ.image q := by
    apply Finset.coe_injective
    calc
      (t : Set Plane) = M.position '' (T.1 : Set M.Vertex) := hposition.symm
      _ = Set.range q := (M.range_freeTriangleOrder T k).symm
      _ = (Finset.univ.image q : Finset Plane) := by ext x; simp
  have hfree : M.IsGeometricallyFreeTriangle T := by
    refine ⟨k, ?_⟩
    rcases hs with hs | hs
    · left
      change frontier M.toPlaneComplex.support ∩ M.triangleCarrier T.1 = _
      rw [hsupport, hcarrier, htrace, hs, ← hq2, htq]
      exact iUnion_convexHull_erase_singleton_triangle q hq
    · right
      have hs' : s = {q 0, q 1} := by
        rw [hs, ← hq2, htq, ← Finset.image_erase hq]
        rw [show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide]
        simp
      change frontier M.toPlaneComplex.support ∩ M.triangleCarrier T.1 = _
      rw [hsupport, hcarrier, htrace, hs', htq]
      exact iUnion_convexHull_erase_pair_triangle q hq
  have herase : (M.eraseTriangle T.1).toPlaneComplex.support =
      (eraseTriangleComplex K t).space := by
    have h := planeComplexOfSimplicialComplex_eraseTriangle_support K r
    exact h.trans (congrArg (fun u => (eraseTriangleComplex K u).space) hr)
  obtain ⟨g, hg, hfix, hboundary, himage, hball⟩ :=
    exists_isPLHomeomorphOn_remove_geometricallyFree_triangle_fixing_frontier
      M (hsupport.symm ▸ hK) T hfree hmore hU (hcarrier.trans_le htU)
  exact ⟨g, hg, hfix, by rwa [hsupport, hcarrier] at hboundary,
    by rwa [hsupport, herase] at himage, herase ▸ hball⟩

open Classical in
theorem exists_isPLBall_eraseTriangleComplex_with_intersections
    (K : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces]
    (hK : IsPLBall 2 K.space) {t₀ : Finset Plane} (ht₀ : t₀ ∈ K.faces)
    (ht₀card : t₀.card = 3) (hne : K.space ≠ convexHull ℝ (t₀ : Set Plane)) :
    ∃ t s : Finset Plane, t ∈ K.faces ∧ t.card = 3 ∧ t ≠ t₀ ∧
      s ∈ K.faces ∧ s ⊆ t ∧ (s.card = 1 ∨ s.card = 2) ∧
      frontier K.space ∩ convexHull ℝ (t : Set Plane) =
        ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset Plane) : Set Plane) ∧
      (∀ u ∈ K.faces, u.card = 3 → ¬s ⊆ u →
        (u ∩ t).card ≤ 1 ∧ (s.card = 2 → u ∩ t ⊆ s)) ∧
      IsPLBall 2 (eraseTriangleComplex K t).space ∧
      ∀ U : Set Plane, IsOpen U → convexHull ℝ (t : Set Plane) ⊆ U →
        ∃ g : Plane ≃ₜ Plane, IsPLHomeomorphOn g univ univ ∧ EqOn g id Uᶜ ∧
          EqOn g id (frontier K.space \ convexHull ℝ (t : Set Plane)) ∧
          g '' K.space = (eraseTriangleComplex K t).space := by
  have hvertices : K.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite K.faces)
  let _ : Fintype K.vertices := hvertices.fintype
  let e : K.vertices ↪ Plane := ⟨Subtype.val, Subtype.val_injective⟩
  let t₀' := t₀.subtype (fun v => v ∈ K.vertices)
  have ht₀map : t₀'.map e = t₀ := Finset.subtype_map_of_mem fun v hv =>
    K.down_closed ht₀ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have ht₀mem : t₀' ∈ (planeComplexOfSimplicialComplex K).simplexes := by
    change t₀' ∈ Finset.univ.filter (fun r => r.map e ∈ K.faces)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀map.symm ▸ ht₀⟩
  have ht₀card' : t₀'.card = 3 := by rw [← Finset.card_map e, ht₀map, ht₀card]
  let M := (planeComplexOfSimplicialComplex K).toTriangleMesh
  let T₀ : M.Triangle := ⟨t₀', mem_planeComplex_cells' _ ht₀mem ht₀card'⟩
  have hsupport : M.toPlaneComplex.support = K.space :=
    planeComplexOfSimplicialComplex_toTriangleMesh_support K hK
  have hcarrier₀ : M.triangleCarrier T₀.1 = convexHull ℝ (t₀ : Set Plane) := by
    change (planeComplexOfSimplicialComplex K).cellCarrier t₀' = _
    rw [planeComplexOfSimplicialComplex_cellCarrier, ht₀map]
  have hmore : 1 < M.triangles.card :=
    one_lt_triangles_card_of_support_ne_triangleCarrier M T₀ (by rwa [hsupport, hcarrier₀])
  obtain ⟨J, hJ⟩ := exists_polygonalCircle_of_isPLBall_two (hsupport.symm ▸ hK)
  obtain ⟨T₁, T₂, hT₁T₂, hT₁free, hT₂free⟩ :=
    M.exists_two_geometricallyFreeTriangles_of_polygonalDisk J hJ.symm hmore
  obtain ⟨T, hTT₀, hTfree⟩ : ∃ T : M.Triangle,
      T.1 ≠ T₀.1 ∧ M.IsGeometricallyFreeTriangle T := by
    by_cases hT₁ : T₁.1 = T₀.1
    · exact ⟨T₂, fun hT₂ => hT₁T₂ (hT₁.trans hT₂.symm), hT₂free⟩
    · exact ⟨T₁, hT₁, hT₁free⟩
  let r : Finset K.vertices := T.1
  let t := r.map e
  have hTsimplex : T.1 ∈ (planeComplexOfSimplicialComplex K).simplexes :=
    (planeComplexOfSimplicialComplex K).mem_simplexes_of_mem_cells T.2
  have htK : t ∈ K.faces := by
    change r.map e ∈ K.faces
    simpa only [r] using (Finset.mem_filter.mp hTsimplex).2
  have htcard : t.card = 3 := by
    calc
      t.card = r.card := Finset.card_map e
      _ = T.1.card := by rfl
      _ = 3 := M.card_triangle T.1 T.2
  have htt₀ : t ≠ t₀ := by
    intro h
    apply hTT₀
    have hr : r = t₀' := by
      apply Finset.map_injective e
      rw [ht₀map]
      exact h
    exact hr
  have hposition : M.position '' (T.1 : Set M.Vertex) = (t : Set Plane) := by
    change ((fun x : K.vertices => (x : Plane)) '' (r : Set K.vertices)) =
      ((r.map e : Finset Plane) : Set Plane)
    rw [Finset.coe_map]
    rfl
  let q := M.freeTriangleOrder T hTfree.choose
  have hq : Function.Injective q := (M.freeTriangleOrder_affineIndependent T
      hTfree.choose).injective
  have htq : t = Finset.univ.image q := by
    apply Finset.coe_injective
    calc
      (t : Set Plane) = M.position '' (T.1 : Set M.Vertex) := hposition.symm
      _ = Set.range q := by
        simpa only [q] using (M.range_freeTriangleOrder T hTfree.choose).symm
      _ = (Finset.univ.image q : Finset Plane) := by
        ext x
        simp
  have hcarrier : M.triangleCarrier T.1 = convexHull ℝ (t : Set Plane) := by
    exact congrArg (convexHull ℝ) hposition
  have herase : (M.eraseTriangle T.1).toPlaneComplex.support =
      (eraseTriangleComplex K t).space :=
    planeComplexOfSimplicialComplex_eraseTriangle_support K r
  have hremove (U : Set Plane) (hU : IsOpen U)
      (htU : convexHull ℝ (t : Set Plane) ⊆ U) :
      ∃ g : Plane ≃ₜ Plane, IsPLHomeomorphOn g univ univ ∧ EqOn g id Uᶜ ∧
        EqOn g id (frontier K.space \ convexHull ℝ (t : Set Plane)) ∧
        g '' K.space = (eraseTriangleComplex K t).space := by
    obtain ⟨g, hg, hfix, hboundary, himage, -⟩ :=
      exists_isPLHomeomorphOn_remove_geometricallyFree_triangle_fixing_frontier
        M (hsupport.symm ▸ hK) T hTfree hmore hU (hcarrier.trans_le htU)
    exact ⟨g, hg, hfix, by rwa [hsupport, hcarrier] at hboundary,
      by rwa [hsupport, herase] at himage⟩
  have hball : IsPLBall 2 (eraseTriangleComplex K t).space := by
    obtain ⟨g, hg, -, -, himage⟩ := hremove univ isOpen_univ (subset_univ _)
    exact himage ▸ hK.of_isPLHomeomorphOn (hg.restrict hK.isPolyhedron (subset_univ _))
  have hother (u : Finset Plane) (hu : u ∈ K.faces) (hucard : u.card = 3) :
      ∃ R : M.Triangle, R.1.map e = u := by
    let r' := u.subtype (fun v => v ∈ K.vertices)
    have hr' : r'.map e = u := Finset.subtype_map_of_mem fun v hv =>
      K.down_closed hu (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    have hr'simplex : r' ∈ (planeComplexOfSimplicialComplex K).simplexes := by
      change r' ∈ Finset.univ.filter (fun r => r.map e ∈ K.faces)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'.symm ▸ hu⟩
    have hr'card : r'.card = 3 := by rw [← Finset.card_map e, hr', hucard]
    exact ⟨⟨r', mem_planeComplex_cells' _ hr'simplex hr'card⟩, hr'⟩
  let eM : M.Vertex ↪ Plane := ⟨M.position, M.position_injective⟩
  have hintercard (R : M.Triangle) :
      ((R.1.map e) ∩ t).card = (R.1 ∩ T.1).card := by
    change ((R.1.map eM) ∩ (T.1.map eM)).card = _
    rw [← Finset.map_inter, Finset.card_map]
  have hbaseImage : (M.freeTriangleBaseEdge T hTfree.choose).map e = {q 0, q 1} := by
    let b : Finset M.Vertex := M.freeTriangleBaseEdge T hTfree.choose
    change b.map eM = {q 0, q 1}
    apply Finset.coe_injective
    rw [Finset.coe_map, Finset.coe_pair]
    exact M.image_freeTriangleBaseEdge T hTfree.choose
  rcases hTfree.choose_spec with hone | htwo
  · let s : Finset Plane := {q 2}
    have hsSub : s ⊆ t := by
      rw [htq]
      intro x hx
      simp only [s, Finset.mem_singleton] at hx
      subst x
      exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    have hsK : s ∈ K.faces :=
      K.down_closed htK hsSub (Finset.singleton_nonempty (q 2))
    refine ⟨t, s, htK, htcard, htt₀, hsK, hsSub, Or.inl (Finset.card_singleton _),
      ?_, ?_, hball, hremove⟩
    · rw [← hsupport, ← hcarrier, hone]
      simpa only [s, htq] using iUnion_convexHull_erase_singleton_triangle q hq |>.symm
    · intro u hu hucard hsu
      obtain ⟨R, hRu⟩ := hother u hu hucard
      have hapex : M.orderedVertex T hTfree.choose ∉ R.1 := by
        intro hv
        apply hsu
        apply Finset.singleton_subset_iff.mpr
        have hq2 : q 2 = M.position (M.orderedVertex T hTfree.choose) := by
          simp only [q, TriangleMesh.freeTriangleOrder, Equiv.swap_apply_left]
        rw [hq2, ← hRu]
        exact Finset.mem_map.mpr ⟨M.orderedVertex T hTfree.choose, hv, rfl⟩
      have hi := TriangleMesh.inter_subset_freeTriangleBaseEdge_of_oneEdgeFree
        M T hTfree.choose hone R.2 hapex
      refine ⟨?_, ?_⟩
      · rw [← hRu, hintercard]
        exact hi.2
      · intro hscard
        have hsone : s.card = 1 := Finset.card_singleton _
        omega
  · let s : Finset Plane := {q 0, q 1}
    have hsSub : s ⊆ t := by
      rw [htq]
      intro x hx
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    have hsne : s.Nonempty := ⟨q 0, Finset.mem_insert_self _ _⟩
    have hsK : s ∈ K.faces := K.down_closed htK hsSub hsne
    refine ⟨t, s, htK, htcard, htt₀, hsK, hsSub,
      Or.inr (Finset.card_pair (hq.ne (by decide))), ?_, ?_, hball, hremove⟩
    · rw [← hsupport, ← hcarrier, htwo]
      simpa only [s, htq] using iUnion_convexHull_erase_pair_triangle q hq |>.symm
    · intro u hu hucard hsu
      obtain ⟨R, hRu⟩ := hother u hu hucard
      have hbase : ¬M.freeTriangleBaseEdge T hTfree.choose ⊆ R.1 := by
        intro hbase
        apply hsu
        change {q 0, q 1} ⊆ u
        rw [← hbaseImage, ← hRu]
        exact Finset.map_subset_map.mpr hbase
      have hi := TriangleMesh.inter_subset_freeTriangleBaseEdge_of_twoEdgeFree
        M (hsupport.symm ▸ hK) T hTfree.choose htwo R.2 hbase
      refine ⟨?_, fun _ => ?_⟩
      · rw [← hRu, hintercard]
        exact hi.2
      · change u ∩ t ⊆ {q 0, q 1}
        rw [← hRu, ← hbaseImage]
        change R.1.map eM ∩ T.1.map eM ⊆ (M.freeTriangleBaseEdge T hTfree.choose).map eM
        rw [← Finset.map_inter]
        exact Finset.map_subset_map.mpr hi.1

open Classical in
theorem exists_isPLBall_eraseTriangleComplex_of_isPLBall_two
    (K : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces]
    (hK : IsPLBall 2 K.space) {t₀ : Finset Plane} (ht₀ : t₀ ∈ K.faces)
    (ht₀card : t₀.card = 3) (hne : K.space ≠ convexHull ℝ (t₀ : Set Plane)) :
    ∃ t s : Finset Plane, t ∈ K.faces ∧ t.card = 3 ∧ t ≠ t₀ ∧
      s ∈ K.faces ∧ s ⊆ t ∧ (s.card = 1 ∨ s.card = 2) ∧
      frontier K.space ∩ convexHull ℝ (t : Set Plane) =
        ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset Plane) : Set Plane) ∧
      IsPLBall 2 (eraseTriangleComplex K t).space ∧
      ∀ U : Set Plane, IsOpen U → convexHull ℝ (t : Set Plane) ⊆ U →
        ∃ g : Plane ≃ₜ Plane, IsPLHomeomorphOn g univ univ ∧ EqOn g id Uᶜ ∧
          EqOn g id (frontier K.space \ convexHull ℝ (t : Set Plane)) ∧
          g '' K.space = (eraseTriangleComplex K t).space := by
  obtain ⟨t, s, ht, htc, htt, hs, hst, hsc, htrace, -, hball, hremove⟩ :=
    exists_isPLBall_eraseTriangleComplex_with_intersections K hK ht₀ ht₀card hne
  exact ⟨t, s, ht, htc, htt, hs, hst, hsc, htrace, hball, hremove⟩

open Classical in
theorem exists_faceStar_center_of_isPLBall_two
    (K : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces]
    (hK : IsPLBall 2 K.space) {t₀ : Finset Plane} (ht₀ : t₀ ∈ K.faces)
    (ht₀card : t₀.card = 3) (hne : K.space ≠ convexHull ℝ (t₀ : Set Plane)) :
    ∃ t s : Finset Plane, t ∈ K.faces ∧ t.card = 3 ∧ t ≠ t₀ ∧
      s ∈ K.faces ∧ s ⊆ t ∧
      frontier K.space ∩ convexHull ℝ (t : Set Plane) =
        ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset Plane) : Set Plane) := by
  obtain ⟨t, s, ht, htc, htt, hs, hst, -, htrace, -, -⟩ :=
    exists_isPLBall_eraseTriangleComplex_of_isPLBall_two K hK ht₀ ht₀card hne
  exact ⟨t, s, ht, htc, htt, hs, hst, htrace⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarFreeFace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarSubcomplex.lean ======
section


open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane TriangleMesh)

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
noncomputable def triangleMeshOfSubcomplex
    (K L : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces] : TriangleMesh :=
  (planeComplexOfSimplicialComplex K).toTriangleMesh.restrictTriangles
    fun u : Finset K.vertices => u.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ L.faces

open Classical in
theorem mem_triangleMeshOfSubcomplex_triangles
    {K L : Geometry.SimplicialComplex ℝ Plane} [Finite K.faces]
    (hLK : L.faces ⊆ K.faces) {u : Finset K.vertices} :
    u ∈ (triangleMeshOfSubcomplex K L).triangles ↔
      u.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ L.faces ∧ u.card = 3 := by
  have hvertices : K.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite K.faces)
  let _ : Fintype K.vertices := hvertices.fintype
  let e : K.vertices ↪ Plane := ⟨Subtype.val, Subtype.val_injective⟩
  change u ∈ ((Finset.univ.filter (fun r : Finset K.vertices => r.map e ∈ K.faces)).filter
    (fun r => r.card = 3)).filter (fun r => r.map e ∈ L.faces) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hLK h.1, h.2⟩, h.1⟩⟩

open Classical in
theorem triangleMeshOfSubcomplex_support
    {K L : Geometry.SimplicialComplex ℝ Plane} [Finite K.faces]
    (hLK : L.faces ⊆ K.faces)
    (hpure : ∀ s ∈ L.faces, ∃ t ∈ L.faces, s ⊆ t ∧ t.card = 3) :
    (triangleMeshOfSubcomplex K L).toPlaneComplex.support = L.space := by
  let N := triangleMeshOfSubcomplex K L
  let e : K.vertices ↪ Plane := ⟨Subtype.val, Subtype.val_injective⟩
  have hcarrier (u : Finset K.vertices) :
      convexHull ℝ (N.position '' (u : Set K.vertices)) =
        convexHull ℝ ((u.map e : Finset Plane) : Set Plane) := by
    rw [Finset.coe_map]
    rfl
  rw [N.toPlaneComplex_support]
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
    have huL := (mem_triangleMeshOfSubcomplex_triangles hLK).mp hu
    exact L.convexHull_subset_space huL.1 (hcarrier u ▸ hxu)
  · intro hx
    obtain ⟨s, hs, hxs⟩ := L.mem_space_iff.mp hx
    obtain ⟨t, ht, hst, htcard⟩ := hpure s hs
    let r := t.subtype (fun v => v ∈ K.vertices)
    have hr : r.map e = t := Finset.subtype_map_of_mem fun v hv =>
      K.down_closed (hLK ht) (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    have hrmem : r ∈ N.triangles := (mem_triangleMeshOfSubcomplex_triangles hLK).mpr
      ⟨hr.symm ▸ ht, by rw [← Finset.card_map e, hr, htcard]⟩
    refine mem_iUnion₂.mpr ⟨r, hrmem, ?_⟩
    have hxr : x ∈ convexHull ℝ ((r.map e : Finset Plane) : Set Plane) := by
      rw [hr]
      exact convexHull_mono (Finset.coe_subset.mpr hst) hxs
    exact (hcarrier r).symm ▸ hxr

open Classical in
theorem triangleMeshOfSubcomplex_eraseTriangle_support
    {K L : Geometry.SimplicialComplex ℝ Plane} [Finite K.faces]
    (hLK : L.faces ⊆ K.faces) (t : Finset K.vertices) :
    ((triangleMeshOfSubcomplex K L).eraseTriangle t).toPlaneComplex.support =
      (eraseTriangleComplex L (t.map ⟨Subtype.val, Subtype.val_injective⟩)).space := by
  let N := triangleMeshOfSubcomplex K L
  let e : K.vertices ↪ Plane := ⟨Subtype.val, Subtype.val_injective⟩
  have hcarrier (u : Finset K.vertices) :
      convexHull ℝ ((N.eraseTriangle t).position '' (u : Set K.vertices)) =
        convexHull ℝ ((u.map e : Finset Plane) : Set Plane) := by
    rw [Finset.coe_map]
    rfl
  rw [(N.eraseTriangle t).toPlaneComplex_support, eraseTriangleComplex_space]
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
    have huData : u ≠ t ∧ u ∈ N.triangles := Finset.mem_erase.mp hu
    have huL := (mem_triangleMeshOfSubcomplex_triangles hLK).mp huData.2
    refine mem_iUnion₂.mpr ⟨u.map e, ⟨huL.1, ?_, ?_⟩, hcarrier u ▸ hxu⟩
    · exact (Finset.card_map e).trans huL.2
    · exact fun heq => huData.1 (Finset.map_injective e heq)
  · intro hx
    obtain ⟨u, ⟨huL, hucard, hut⟩, hxu⟩ := mem_iUnion₂.mp hx
    let r := u.subtype (fun v => v ∈ K.vertices)
    have hr : r.map e = u := Finset.subtype_map_of_mem fun v hv =>
      K.down_closed (hLK huL) (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    have hrmem : r ∈ N.triangles := (mem_triangleMeshOfSubcomplex_triangles hLK).mpr
      ⟨hr.symm ▸ huL, by rw [← Finset.card_map e, hr, hucard]⟩
    have hrne : r ≠ t := fun heq => hut (hr.symm.trans (congrArg (Finset.map e) heq))
    refine mem_iUnion₂.mpr ⟨r, Finset.mem_erase.mpr ⟨hrne, hrmem⟩, ?_⟩
    have hxr : x ∈ convexHull ℝ ((r.map e : Finset Plane) : Set Plane) := by
      rw [hr]
      exact hxu
    exact (hcarrier r).symm ▸ hxr

open Classical in
theorem triangleMeshOfSubcomplex_restrict
    (K L P : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces] (hPL : P.faces ⊆ L.faces) :
    (triangleMeshOfSubcomplex K L).restrictTriangles
        (fun u : Finset K.vertices => u.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ P.faces) =
      triangleMeshOfSubcomplex K P := by
  let M := (planeComplexOfSimplicialComplex K).toTriangleMesh
  let e : M.Vertex ↪ Plane := ⟨M.position, M.position_injective⟩
  let q (Q : Geometry.SimplicialComplex ℝ Plane) : Finset M.Vertex → Prop :=
    fun u => u.map e ∈ Q.faces
  have hfilter : (M.triangles.filter (q L)).filter (q P) = M.triangles.filter (q P) := by
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hPL h.2⟩, h.2⟩⟩
  change (M.restrictTriangles (q L)).restrictTriangles (q P) = M.restrictTriangles (q P)
  unfold LeanEval.Topology.ClassificationOfSurfaces.Moise.TriangleMesh.restrictTriangles
  congr 1

open Classical in
theorem triangleMeshOfSubcomplex_restrict_eraseTriangle
    (K L P : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces] (hPL : P.faces ⊆ L.faces)
    (t : Finset K.vertices) :
    ((triangleMeshOfSubcomplex K L).restrictTriangles
        (fun u : Finset K.vertices => u.map ⟨Subtype.val, Subtype.val_injective⟩ ∈
            P.faces)).eraseTriangle t =
      (triangleMeshOfSubcomplex K P).eraseTriangle t := by
  let M := (planeComplexOfSimplicialComplex K).toTriangleMesh
  let e : M.Vertex ↪ Plane := ⟨M.position, M.position_injective⟩
  let q (Q : Geometry.SimplicialComplex ℝ Plane) : Finset M.Vertex → Prop :=
    fun u => u.map e ∈ Q.faces
  have hfilter : (M.triangles.filter (q L)).filter (q P) = M.triangles.filter (q P) := by
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hPL h.2⟩, h.2⟩⟩
  change ((M.restrictTriangles (q L)).restrictTriangles (q P)).eraseTriangle t =
    (M.restrictTriangles (q P)).eraseTriangle t
  unfold LeanEval.Topology.ClassificationOfSurfaces.Moise.TriangleMesh.eraseTriangle
    LeanEval.Topology.ClassificationOfSurfaces.Moise.TriangleMesh.restrictTriangles
  congr 1
  exact congrArg (fun u : Finset (Finset M.Vertex) => u.erase t) hfilter

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarSubcomplex.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarRelativeSubcomplex.lean ======
section


open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem exists_isPLHomeomorphOn_eraseTriangleComplex_subcomplex
    (K L : Geometry.SimplicialComplex ℝ Plane) [Finite K.faces]
    (hLK : L.faces ⊆ K.faces)
    (hpure : ∀ u ∈ K.faces, ∃ v ∈ K.faces, u ⊆ v ∧ v.card = 3)
    (hL : IsPLBall 2 L.space) {t s : Finset Plane} (ht : t ∈ L.faces)
    (htcard : t.card = 3) (hst : s ⊆ t) (hscard : s.card = 1 ∨ s.card = 2)
    (htrace : frontier L.space ∩ convexHull ℝ (t : Set Plane) =
      ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset Plane) : Set Plane))
    (hne : L.space ≠ convexHull ℝ (t : Set Plane))
    (hstar : ∀ u ∈ K.faces, u.card = 3 → s ⊆ u → u ∈ L.faces)
    (hinter : ∀ u ∈ K.faces, u.card = 3 → u ∉ L.faces →
      (u ∩ t).card ≤ 1 ∧ (s.card = 2 → u ∩ t ⊆ s))
    {U : Set Plane} (hU : IsOpen U) (htU : convexHull ℝ (t : Set Plane) ⊆ U) :
    ∃ g : Plane ≃ₜ Plane, IsPLHomeomorphOn g univ univ ∧ EqOn g id Uᶜ ∧
      EqOn g id (frontier L.space \ convexHull ℝ (t : Set Plane)) ∧
      g '' K.space = (eraseTriangleComplex K t).space ∧
      g '' L.space = (eraseTriangleComplex L t).space ∧
      IsPLBall 2 (eraseTriangleComplex L t).space := by
  let _ : Finite L.faces := ((Set.toFinite K.faces).subset hLK).to_subtype
  let M := triangleMeshOfSubcomplex K K
  let e : K.vertices ↪ Plane := ⟨Subtype.val, Subtype.val_injective⟩
  let p : Finset M.Vertex → Prop := fun u => u.map e ∈ L.faces
  let N := M.restrictTriangles p
  have hNN : N = triangleMeshOfSubcomplex K L := triangleMeshOfSubcomplex_restrict K K L hLK
  have hMspace : M.toPlaneComplex.support = K.space :=
    triangleMeshOfSubcomplex_support (Subset.refl _) hpure
  have hNspace : N.toPlaneComplex.support = L.space := by
    rw [hNN]
    exact triangleMeshOfSubcomplex_support hLK
      (fun u hu => exists_face_superset_card_eq_of_isPLBall L hL hu)
  let r := t.subtype (fun v => v ∈ K.vertices)
  have hr : r.map e = t := Finset.subtype_map_of_mem fun v hv =>
    K.down_closed (hLK ht) (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hrcard : r.card = 3 := by rw [← Finset.card_map e, hr, htcard]
  have hrM : r ∈ M.triangles := (mem_triangleMeshOfSubcomplex_triangles (Subset.refl K.faces)).mpr
    ⟨hr.symm ▸ hLK ht, hrcard⟩
  have hrN : r ∈ N.triangles := (M.mem_restrictTriangles_triangles p).mpr
    ⟨hrM, by change r.map e ∈ L.faces; rw [hr]; exact ht⟩
  let T : N.Triangle := ⟨r, hrN⟩
  have hposition : N.position '' (T.1 : Set N.Vertex) = (t : Set Plane) := by
    change ((fun x : K.vertices => (x : Plane)) '' (r : Set K.vertices)) = (t : Set Plane)
    rw [← hr, Finset.coe_map]
    rfl
  have hcarrier : N.triangleCarrier T.1 = convexHull ℝ (t : Set Plane) :=
    congrArg (convexHull ℝ) hposition
  have hmore : 1 < N.triangles.card :=
    one_lt_triangles_card_of_support_ne_triangleCarrier N T (by rwa [hNspace, hcarrier])
  obtain ⟨a, ha, hs⟩ : ∃ a ∈ t, s = {a} ∨ s = t.erase a := by
    rcases hscard with hscard | hscard
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hscard
      exact ⟨a, hst (Finset.mem_singleton_self a), Or.inl rfl⟩
    · obtain ⟨a, hat, has⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : s.card < t.card)
      refine ⟨a, hat, Or.inr (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
      · exact fun v hv => Finset.mem_erase.mpr ⟨fun hva => has (hva ▸ hv), hst hv⟩
      · rw [Finset.card_erase_of_mem hat, htcard, hscard]
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, N.position (N.orderedVertex T k) = a := by
    have ha' : a ∈ N.position '' (T.1 : Set N.Vertex) := hposition.symm ▸ ha
    rwa [← N.range_orderedVertex T, ← range_comp] at ha'
  let q := N.freeTriangleOrder T k
  have hq : Function.Injective q := (N.freeTriangleOrder_affineIndependent T k).injective
  have hq2 : q 2 = a := by simpa [q, TriangleMesh.freeTriangleOrder] using hk
  have htq : t = Finset.univ.image q := by
    apply Finset.coe_injective
    calc
      (t : Set Plane) = N.position '' (T.1 : Set N.Vertex) := hposition.symm
      _ = range q := (N.range_freeTriangleOrder T k).symm
      _ = (Finset.univ.image q : Finset Plane) := by ext x; simp
  have hspair (hs' : s = t.erase a) : s = {q 0, q 1} := by
    rw [hs', ← hq2, htq, ← Finset.image_erase hq]
    rw [show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide]
    simp
  have hfree : N.IsOneEdgeFreeTriangle T k ∨ N.IsTwoEdgeFreeTriangle T k := by
    rcases hs with hs | hs
    · left
      change frontier N.toPlaneComplex.support ∩ N.triangleCarrier T.1 = _
      rw [hNspace, hcarrier, htrace, hs, ← hq2, htq]
      exact iUnion_convexHull_erase_singleton_triangle q hq
    · right
      change frontier N.toPlaneComplex.support ∩ N.triangleCarrier T.1 = _
      rw [hNspace, hcarrier, htrace, hspair hs, htq]
      exact iUnion_convexHull_erase_pair_triangle q hq
  let eM : M.Vertex ↪ Plane := ⟨M.position, M.position_injective⟩
  let eN : N.Vertex ↪ Plane := ⟨N.position, N.position_injective⟩
  have hbaseImage : (N.freeTriangleBaseEdge T k).map eM = {q 0, q 1} := by
    change (N.freeTriangleBaseEdge T k).map eN = _
    apply Finset.coe_injective
    rw [Finset.coe_map, Finset.coe_pair]
    exact N.image_freeTriangleBaseEdge T k
  have hother (u : Finset M.Vertex) (hu : u ∈ M.triangles) (hpu : ¬p u) :
      u ∩ T.1 ⊆ N.freeTriangleBaseEdge T k ∧ (u ∩ T.1).card ≤ 1 := by
    have huK : u.map e ∈ K.faces ∧ u.card = 3 :=
      (mem_triangleMeshOfSubcomplex_triangles (Subset.refl K.faces)).mp hu
    have hucard : (u.map e : Finset Plane).card = 3 := (Finset.card_map e).trans huK.2
    have hcentre : ¬s ⊆ u.map e := fun hsub => hpu (hstar _ huK.1 hucard hsub)
    have hi := hinter (u.map e) huK.1 hucard hpu
    have himap : (u ∩ T.1).map eM = u.map e ∩ t := by
      exact (Finset.map_inter (f := eM) u r).trans
        (congrArg (fun v : Finset Plane => u.map e ∩ v) hr)
    have hicard : (u ∩ T.1).card ≤ 1 := by
      rw [← Finset.card_map eM, himap]
      exact hi.1
    refine ⟨?_, hicard⟩
    rcases hs with hs | hs
    · intro v hv
      have hvT : v ∈ range (N.orderedVertex T) := by
        rw [N.range_orderedVertex T]
        exact (Finset.mem_inter.mp hv).2
      obtain ⟨i, rfl⟩ := hvT
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      intro hik
      apply hcentre
      rw [hs, Finset.singleton_subset_iff, ← hk]
      exact Finset.mem_map.mpr ⟨N.orderedVertex T k, hik ▸ (Finset.mem_inter.mp hv).1, rfl⟩
    · have hsc : s.card = 2 := by rw [hs, Finset.card_erase_of_mem ha, htcard]
      have hm : (u ∩ T.1).map eM ⊆ (N.freeTriangleBaseEdge T k).map eM := by
        rw [himap, hbaseImage, ← hspair hs]
        exact hi.2 hsc
      exact Finset.map_subset_map.mp hm
  have hMerase : (M.eraseTriangle T.1).toPlaneComplex.support =
      (eraseTriangleComplex K t).space := by
    have he := triangleMeshOfSubcomplex_eraseTriangle_support (Subset.refl K.faces) r
    change (M.eraseTriangle r).toPlaneComplex.support =
      (eraseTriangleComplex K (r.map e)).space at he
    rw [hr] at he
    exact he
  have hNerase : (N.eraseTriangle T.1).toPlaneComplex.support =
      (eraseTriangleComplex L t).space := by
    have he := triangleMeshOfSubcomplex_eraseTriangle_support hLK r
    change ((triangleMeshOfSubcomplex K L).eraseTriangle r).toPlaneComplex.support =
      (eraseTriangleComplex L (r.map e)).space at he
    rw [hr] at he
    exact (congrArg (fun Q : TriangleMesh => Q.toPlaneComplex.support)
      (triangleMeshOfSubcomplex_restrict_eraseTriangle K K L hLK r)).trans he
  obtain ⟨g, hg, hfix, hboundary, -, hMimage, hNimage, hNball⟩ :=
    TriangleMesh.exists_isPLHomeomorphOn_eraseTriangle_restrictTriangles M p T k
      (hNspace.symm ▸ hL) hfree hmore (fun u hu hpu => (hother u hu hpu).1)
      (fun u hu hpu => (hother u hu hpu).2) hU (hcarrier.trans_le htU)
  refine ⟨g, hg, hfix, ?_, ?_, ?_, hNerase ▸ hNball⟩
  · change EqOn g id (frontier N.toPlaneComplex.support \ N.triangleCarrier T.1) at hboundary
    simpa only [hNspace, hcarrier] using hboundary
  · simpa only [hMspace, hMerase] using hMimage
  · change g '' N.toPlaneComplex.support = (N.eraseTriangle T.1).toPlaneComplex.support at hNimage
    simpa only [hNspace, hNerase] using hNimage

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarRelativeSubcomplex.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarChartDeletion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [dE : DecidableEq E]

open Classical in
theorem exists_isPLHomeomorphOn_eraseTriangleComplex_in_planar_chart
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hpure : ∀ u ∈ K.faces, ∃ v ∈ K.faces, u ⊆ v ∧ v.card = 3)
    {t s : Finset E} (ht : t ∈ K.faces) (htcard : t.card = 3)
    (hs : s ∈ K.faces) (hst : s ⊆ t) (hscard : s.card = 1 ∨ s.card = 2)
    (hP : IsPLBall 2 (faceStarComplex K s).space)
    (htrace : (boundaryComplex 2 (faceStarComplex K s)).space ∩ convexHull ℝ (t : Set E) =
      ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset E) : Set E))
    (hne : (faceStarComplex K s).space ≠ convexHull ℝ (t : Set E))
    (hinter : ∀ u ∈ K.faces, u.card = 3 → ¬s ⊆ u →
      (u ∩ t).card ≤ 1 ∧ (s.card = 2 → u ∩ t ⊆ s))
    {f : E → EuclideanSpace ℝ (Fin 2)}
    (hAff : ∀ u ∈ K.faces, ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      EqOn f A (convexHull ℝ (u : Set E))) (hinj : InjOn f K.space)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (htU : f '' convexHull ℝ (t : Set E) ⊆ U) :
    ∃ g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      IsPLHomeomorphOn g univ univ ∧ EqOn g id Uᶜ ∧
      g '' (f '' K.space) = f '' (eraseTriangleComplex K t).space := by
  have hdE : dE = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dE
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  obtain ⟨M, ψ, hMfin, hMspace, hIso, -, hsm, -⟩ := exists_isGlueIso_of_affineOn_faces K hAff hinj
  let _ : Finite M.faces := hMfin.to_subtype
  let P := faceStarComplex K s
  let N := faceStarComplex M (s.image f)
  let _ : Finite P.faces := (faceStarComplex_faces_finite K s).to_subtype
  let _ : Finite N.faces := (faceStarComplex_faces_finite M (s.image f)).to_subtype
  have hPN : IsGlueIso P N f ψ := hIso.faceStarComplex hs
  have hN : IsPLBall 2 N.space := hP.of_isPLHomeomorphOn hPN.isPLHomeomorphOn
  have htP : t ∈ P.faces := mem_faceStarComplex_faces_of_subset K ht hst
  have htN := hPN.image₁ _ htP
  have htM := hIso.image₁ _ ht
  have htMcard : (t.image f).card = 3 := (hIso.card_image_left ht).trans htcard
  have hstM := Finset.image_mono f hst
  have hsMcard : (s.image f).card = 1 ∨ (s.image f).card = 2 := by
    rwa [hIso.card_image_left hs]
  have hpureM : ∀ u ∈ M.faces, ∃ v ∈ M.faces, u ⊆ v ∧ v.card = 3 := by
    intro u hu
    obtain ⟨v, hv, huv, hvcard⟩ := hpure (u.image ψ) (hIso.image₂ u hu)
    refine ⟨v.image f, hIso.image₁ _ hv, ?_, (hIso.card_image_left hv).trans hvcard⟩
    have himage := Finset.image_mono f huv
    rwa [hIso.image_image_right hu] at himage
  have htraceN : frontier N.space ∩ convexHull ℝ ((t.image f : Finset _) : Set _) =
      ⋃ v ∈ s.image f, convexHull ℝ (((t.image f).erase v : Finset _) : Set _) := by
    rw [frontier_space_eq_boundaryComplex_space hN.isCombinatorialManifoldWithBoundary]
    exact hPN.boundaryComplex_inter_convexHull_image
      hP.isCombinatorialManifoldWithBoundary htP hst (by omega) htrace
  have hneN : N.space ≠ convexHull ℝ ((t.image f : Finset _) : Set _) := by
    intro heq
    apply hne
    rw [← hPN.symm.image_left, heq]
    simpa only [hIso.image_image_left ht] using hPN.symm.image_convexHull htN
  have hinterM : ∀ u ∈ M.faces, u.card = 3 → u ∉ N.faces →
      (u ∩ t.image f).card ≤ 1 ∧ ((s.image f).card = 2 → u ∩ t.image f ⊆ s.image f) := by
    intro u hu hucard hun
    have huK := hIso.image₂ _ hu
    have hnot : ¬s ⊆ u.image ψ := by
      intro hsub
      apply hun
      apply mem_faceStarComplex_faces_of_subset M hu
      have himage := Finset.image_mono f hsub
      rwa [hIso.image_image_right hu] at himage
    have hi := hinter (u.image ψ) huK ((hIso.card_image_right hu).trans hucard) hnot
    have hcard := hIso.card_inter_image_left huK ht
    rw [hIso.image_image_right hu] at hcard
    refine ⟨?_, fun hsc => ?_⟩
    · rw [hcard]
      exact hi.1
    · have himage := Finset.image_mono f (hi.2 ((hIso.card_image_left hs).symm.trans hsc))
      rw [hIso.image_inter_left huK ht, hIso.image_image_right hu] at himage
      exact himage
  have htImage : f '' convexHull ℝ (t : Set E) =
      convexHull ℝ ((t.image f : Finset _) : Set _) :=
    ((hsm.mono (K.convexHull_subset_space ht)).image_eq).symm.trans (hIso.image_convexHull ht)
  have htU' : convexHull ℝ ((t.image f : Finset _) : Set _) ⊆ U := htImage ▸ htU
  have herase : f '' (eraseTriangleComplex K t).space =
      (eraseTriangleComplex M (t.image f)).space := by
    have hsm' := simplicialMap_eq_of_forall_affineOn (eraseTriangleComplex K t) f
      (fun u hu => hAff u (eraseTriangleComplex_faces_subset K t hu))
    exact hsm'.image_eq.symm.trans (hIso.eraseTriangleComplex ht).image_left
  obtain ⟨g, hg, hfix, -, hMimage, -, -⟩ :=
    exists_isPLHomeomorphOn_eraseTriangleComplex_subcomplex M N
      (faceStarComplex_faces_subset M (s.image f)) hpureM hN htN htMcard hstM hsMcard
      (by simpa only [Finset.coe_erase] using htraceN) hneN
      (fun u hu _ hsub => mem_faceStarComplex_faces_of_subset M hu hsub)
      (by
        intro u hu hucard hun
        have hi := hinterM u hu hucard hun
        constructor
        · convert hi.1 using 2
          ext v
          simp only [Finset.mem_inter]
        · intro hsc
          simpa only [Finset.subset_iff, Finset.mem_inter] using hi.2 hsc) hU htU'
  refine ⟨g, hg, hfix, ?_⟩
  rwa [hMspace, ← herase] at hMimage

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarChartDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SimplexDiskDeletion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [dE : DecidableEq E]

open Classical in
theorem exists_isPLHomeomorphOn_eraseTriangleComplex_on_simplexBoundary
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : T.card = 4) (hspan : affineSpan ℝ (T : Set E) = ⊤)
    (R K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hR : IsSubdivision R (simplexBoundary T hT)) (hKR : K.faces ⊆ R.faces)
    (hK : IsPLBall 2 K.space) {t s : Finset E}
    (ht : t ∈ K.faces) (htcard : t.card = 3) (hs : s ∈ K.faces)
    (hst : s ⊆ t) (hscard : s.card = 1 ∨ s.card = 2)
    (htrace : (boundaryComplex 2 (faceStarComplex K s)).space ∩ convexHull ℝ (t : Set E) =
      ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset E) : Set E))
    (hne : (faceStarComplex K s).space ≠ convexHull ℝ (t : Set E))
    (hinter : ∀ u ∈ K.faces, u.card = 3 → ¬s ⊆ u →
      (u ∩ t).card ≤ 1 ∧ (s.card = 2 → u ∩ t ⊆ s))
    {a : E} (ha : a ∈ T)
    (hPstar : (faceStarComplex K s).space ⊆ openStar (simplexBoundary T hT) a)
    {U : Set E} (hU : IsOpen U) (hTU : convexHull ℝ (T : Set E) ⊆ U) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧
      h '' convexHull ℝ (T : Set E) = convexHull ℝ (T : Set E) ∧
      h '' K.space = (eraseTriangleComplex K t).space ∧ EqOn h id Uᶜ := by
  have hdE : dE = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dE
  let B := simplexBoundary T hT
  let V := starComplex B a
  let O := convexHull ℝ ((T.erase a : Finset E) : Set E)
  let P := faceStarComplex K s
  let J := triangleSubcomplexIn K V.space
  let _ : Finite P.faces := (faceStarComplex_faces_finite K s).to_subtype
  let _ : Finite J.faces := (triangleSubcomplexIn_faces_finite K V.space).to_subtype
  have hP : IsPLBall 2 P.space := hK.isCombinatorialManifoldWithBoundary.isPLBall_faceStarComplex K
      hs
  have hPV : P.space ⊆ V.space := by
    intro x hx
    have hx' := hPstar hx
    rw [openStar_simplexBoundary_eq_sdiff_boundary T hT (by omega) ha] at hx'
    exact hx'.1
  have htP : t ∈ P.faces := mem_faceStarComplex_faces_of_subset K ht hst
  have htV : convexHull ℝ (t : Set E) ⊆ V.space := (P.convexHull_subset_space htP).trans hPV
  have htJ : t ∈ J.faces := (mem_triangleSubcomplexIn_triangle_iff K V.space htcard).mpr ⟨ht, htV⟩
  have hsJ : s ∈ J.faces := J.down_closed htJ hst (K.nonempty_of_mem_faces hs)
  have hJP : faceStarComplex J s = P := faceStarComplex_triangleSubcomplexIn_eq K V.space s
    (fun u hu => exists_face_superset_card_eq_of_isPLBall P hP hu) hPV
  have hJsub := triangleSubcomplexIn_faces_subset K V.space
  have hJV : J.space ⊆ V.space := triangleSubcomplexIn_space_subset K V.space
  have hcover : ∀ u ∈ K.faces, u.card = 3 →
      convexHull ℝ (u : Set E) ⊆ V.space ∨ convexHull ℝ (u : Set E) ⊆ O := by
    intro u hu _
    obtain ⟨v, hv, huv⟩ := hR.exists_face_subset (hKR hu)
    by_cases hav : a ∈ v
    · exact Or.inl (huv.trans (V.convexHull_subset_space
        ⟨hv, by rwa [Finset.insert_eq_of_mem hav]⟩))
    · exact Or.inr (huv.trans (convexHull_mono
        (Finset.coe_subset.mpr (Finset.subset_erase.mpr ⟨hv.1, hav⟩))))
  have htO : Disjoint (convexHull ℝ (t : Set E)) O := by
    apply Set.disjoint_left.mpr
    intro x hxt hxO
    have hx := hPstar (P.convexHull_subset_space htP hxt)
    exact hx.2 ((avoidingUnion_simplexBoundary_eq_convexHull_erase T hT (by omega) ha).symm ▸ hxO)
  obtain ⟨S, f, hS, -, hf, hAff, hB, hopen⟩ :=
    exists_isPLHomeomorphOn_simplex_vertex_star_euclidean T hT (n := 1) hcard ha
  let Q := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
  have hQ : IsPolyhedron Q := (isHPolytope_convexHull_of_affineIndependent S hS).isPolyhedron
  have hJAff : ∀ u ∈ J.faces, ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      EqOn f A (convexHull ℝ (u : Set E)) := by
    intro u hu
    have huR : u ∈ (restrict R V.space).faces :=
      ⟨hKR (hJsub hu), (J.convexHull_subset_space hu).trans hJV⟩
    obtain ⟨v, hv, huv⟩ := (hR.restrict V (starComplex_faces_subset B a)).exists_face_subset huR
    obtain ⟨A, hA⟩ := hAff v hv
    exact ⟨A, hA.mono huv⟩
  have htQ : f '' convexHull ℝ (t : Set E) ⊆ interior Q := by
    rw [← hopen]
    exact image_mono ((P.convexHull_subset_space htP).trans hPstar)
  obtain ⟨g, hg, hgfix, hgJ⟩ :=
    exists_isPLHomeomorphOn_eraseTriangleComplex_in_planar_chart J
      (fun u hu => exists_face_superset_card_eq_triangleSubcomplexIn K V.space hu)
      htJ htcard hsJ hst hscard (hJP.symm ▸ hP)
      (by simpa only [hJP] using htrace) (by simpa only [hJP] using hne)
      (fun u hu => hinter u (hJsub hu)) hJAff (hf.bijOn.injOn.mono hJV) isOpen_interior htQ
  have hgfixQ : EqOn g id Qᶜ := hgfix.mono (compl_subset_compl.mpr interior_subset)
  have hgQbij : BijOn g Q Q := by
    have h := ((bijOn_id Qᶜ).congr hgfixQ.symm).compl g.bijective
    simpa only [compl_compl] using h
  have hgQ : IsPLHomeomorphOn g Q Q := by
    have h := hg.restrict hQ (subset_univ Q)
    rwa [hgQbij.image_eq] at h
  have hgB : ∀ x ∈ (simplexBoundary (T.erase a)
      (affineIndependent_of_subset hT (Finset.erase_subset a T))).space, g (f x) = f x := by
    intro x hx
    have hxB : f x ∈ frontier Q := hB ▸ (show f x ∈ f '' _ from ⟨x, hx, rfl⟩)
    exact hgfix hxB.2
  obtain ⟨h, hh, hC, hhf, hhO, hhU, -⟩ :=
    exists_isPLHomeomorphOn_extension_simplex_vertex_star_of_chart T hT (by omega) hspan ha
      hf hgQ hgB hU hTU
  have hJimage : h '' J.space = (eraseTriangleComplex J t).space := by
    have hErV : (eraseTriangleComplex J t).space ⊆ V.space :=
      (space_mono_of_faces_subset (eraseTriangleComplex_faces_subset J t)).trans hJV
    have hinv : EqOn (Function.invFunOn f V.space ∘ f) id (eraseTriangleComplex J t).space :=
      fun x hx => hf.bijOn.invOn_invFunOn.1 (hErV hx)
    calc
      h '' J.space = Function.invFunOn f V.space '' (g '' (f '' J.space)) := by
        rw [(hhf.mono hJV).image_eq]
        simp only [image_image, Function.comp_def, V, B]
      _ = Function.invFunOn f V.space '' (f '' (eraseTriangleComplex J t).space) := by rw [hgJ]
      _ = (eraseTriangleComplex J t).space := by
        rw [image_image]
        exact hinv.image_eq.trans (image_id _)
  have hOimage : h '' (K.space ∩ O) = K.space ∩ O := by
    rw [(hhO.mono inter_subset_right).image_eq, image_id]
  have hpure : ∀ u ∈ K.faces, ∃ v ∈ K.faces, u ⊆ v ∧ v.card = 3 :=
    fun u hu => exists_face_superset_card_eq_of_isPLBall K hK hu
  refine ⟨h, hh, hC, ?_, hhU⟩
  calc
    h '' K.space = h '' (J.space ∪ (K.space ∩ O)) :=
      congrArg (Set.image h) (space_eq_triangleSubcomplexIn_union K V.space O hpure hcover)
    _ = (eraseTriangleComplex J t).space ∪ (K.space ∩ O) := by rw [image_union, hJimage, hOimage]
    _ = (eraseTriangleComplex K t).space :=
      (eraseTriangleComplex_space_eq_triangleSubcomplexIn_union K V.space O hpure hcover htO).symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SimplexDiskDeletion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FreeFaceTransport.lean ======
section


open Set
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [dE : DecidableEq E] [dP : DecidableEq Plane]

open Classical in
theorem exists_isPLBall_eraseTriangleComplex_of_isGlueIso_planar
    (K : Geometry.SimplicialComplex ℝ E) (L : Geometry.SimplicialComplex ℝ Plane)
    [Finite K.faces] [Finite L.faces] {φ : E → Plane} {ψ : Plane → E}
    (h : IsGlueIso K L φ ψ) (hL : IsPLBall 2 L.space)
    {t₀ : Finset E} (ht₀ : t₀ ∈ K.faces) (ht₀card : t₀.card = 3)
    (hne : K.space ≠ convexHull ℝ (t₀ : Set E)) :
    ∃ t s : Finset E, t ∈ K.faces ∧ t.card = 3 ∧ t ≠ t₀ ∧
      s ∈ K.faces ∧ s ⊆ t ∧ (s.card = 1 ∨ s.card = 2) ∧
      (boundaryComplex 2 K).space ∩ convexHull ℝ (t : Set E) =
        ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset E) : Set E) ∧
      (∀ u ∈ K.faces, u.card = 3 → ¬s ⊆ u →
        (u ∩ t).card ≤ 1 ∧ (s.card = 2 → u ∩ t ⊆ s)) ∧
      IsPLBall 2 (eraseTriangleComplex K t).space := by
  have hdE : dE = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hdP : dP = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dE
  subst dP
  let _ : DecidableEq Plane := Classical.decEq _
  have hf := h.isPLHomeomorphOn
  have hneL : L.space ≠ convexHull ℝ ((t₀.image φ : Finset Plane) : Set Plane) := by
    intro heq
    apply hne
    apply Subset.antisymm ?_ (K.convexHull_subset_space ht₀)
    intro x hx
    have hy : simplicialMap K φ x ∈ simplicialMap K φ '' convexHull ℝ (t₀ : Set E) := by
      rw [h.image_convexHull ht₀, ← heq]
      exact hf.bijOn.mapsTo hx
    obtain ⟨y, hy, heqxy⟩ := hy
    exact (hf.bijOn.injOn (K.convexHull_subset_space ht₀ hy) hx heqxy) ▸ hy
  obtain ⟨t', s', ht', ht'card, ht't₀, hs', hs't', hs'card, htrace, hinter, hball, -⟩ :=
    exists_isPLBall_eraseTriangleComplex_with_intersections L hL (h.image₁ _ ht₀)
      ((h.card_image_left ht₀).trans ht₀card) hneL
  let t := t'.image ψ
  let s := s'.image ψ
  have ht : t ∈ K.faces := h.image₂ t' ht'
  have hs : s ∈ K.faces := h.image₂ s' hs'
  have htback : t.image φ = t' := h.image_image_right ht'
  have hsback : s.image φ = s' := h.image_image_right hs'
  have htcard : t.card = 3 := (h.card_image_right ht').trans ht'card
  have hscard : s.card = s'.card := h.card_image_right hs'
  have htt₀ : t ≠ t₀ := by
    intro heq
    apply ht't₀
    exact htback.symm.trans (congrArg (Finset.image φ) heq)
  have htrace' : (boundaryComplex 2 L).space ∩ convexHull ℝ (t' : Set Plane) =
      ⋃ v ∈ s', convexHull ℝ ((t'.erase v : Finset Plane) : Set Plane) := by
    rw [← frontier_space_eq_boundaryComplex_space hL.isCombinatorialManifoldWithBoundary]
    simpa only [Finset.coe_erase] using htrace
  have htraceK := h.symm.boundaryComplex_inter_convexHull_image
    hL.isCombinatorialManifoldWithBoundary ht' hs't' (by omega) htrace'
  have hinterK : ∀ u ∈ K.faces, u.card = 3 → ¬s ⊆ u →
      (u ∩ t).card ≤ 1 ∧ (s.card = 2 → u ∩ t ⊆ s) := by
    intro u hu hucard hsu
    have hnot : ¬s' ⊆ u.image φ := by
      intro hsub
      apply hsu
      have hback := Finset.image_mono ψ hsub
      rwa [h.image_image_left hu] at hback
    have hi := hinter (u.image φ) (h.image₁ u hu)
      ((h.card_image_left hu).trans hucard) hnot
    have hi' : (u.image φ ∩ t.image φ).card ≤ 1 ∧
        (s'.card = 2 → u.image φ ∩ t.image φ ⊆ s.image φ) := by
      constructor
      · rw [htback]
        convert hi.1 using 2
        ext v
        simp only [Finset.mem_inter]
      · intro hsc
        simpa only [htback, hsback, Finset.subset_iff, Finset.mem_inter] using hi.2 hsc
    refine ⟨?_, fun hsc => ?_⟩
    · have hiCard := hi'.1
      rwa [h.card_inter_image_left hu ht] at hiCard
    · have hiSub := hi'.2 (hscard ▸ hsc)
      rw [← h.image_inter_left hu ht] at hiSub
      have hback := Finset.image_mono ψ hiSub
      have hcancel : ((u ∩ t).image φ).image ψ = u ∩ t := by
        rw [Finset.image_image]
        calc
          (u ∩ t).image (ψ ∘ φ) = (u ∩ t).image id :=
            Finset.image_congr fun v hv => h.left u hu v (Finset.mem_inter.mp hv).1
          _ = u ∩ t := Finset.image_id
      rwa [hcancel, h.image_image_left hs] at hback
  let _ : Finite (eraseTriangleComplex L t').faces :=
    (eraseTriangleComplex_faces_finite L t').to_subtype
  let _ : Finite (eraseTriangleComplex K t).faces :=
    (eraseTriangleComplex_faces_finite K t).to_subtype
  have herase := (h.symm.eraseTriangleComplex ht').isPLHomeomorphOn
  refine ⟨t, s, ht, htcard, htt₀, hs, Finset.image_mono ψ hs't', ?_, htraceK, hinterK,
    hball.of_isPLHomeomorphOn herase⟩
  rcases hs'card with hc | hc
  · exact Or.inl (hscard.trans hc)
  · exact Or.inr (hscard.trans hc)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FreeFaceTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/FaceStarTrace.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [dE : DecidableEq E] [dP : DecidableEq (EuclideanSpace ℝ (Fin 2))]

open Classical in
theorem boundaryComplex_faceStarComplex_inter_convexHull_of_isGlueIso_planar
    {K : Geometry.SimplicialComplex ℝ E}
    {L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    [Finite K.faces] [Finite L.faces]
    {φ : E → EuclideanSpace ℝ (Fin 2)} {ψ : EuclideanSpace ℝ (Fin 2) → E}
    (h : IsGlueIso K L φ ψ) (hL : IsPLBall 2 L.space)
    {t s : Finset E} (ht : t ∈ K.faces) (htcard : t.card = 3)
    (hs : s ∈ K.faces) (hst : s ⊆ t) (hscard : s.card = 1 ∨ s.card = 2)
    (htrace : (boundaryComplex 2 K).space ∩ convexHull ℝ (t : Set E) =
      ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset E) : Set E)) :
    (boundaryComplex 2 (faceStarComplex K s)).space ∩ convexHull ℝ (t : Set E) =
        ⋃ v ∈ s, convexHull ℝ ((t.erase v : Finset E) : Set E) ∧
      (faceStarComplex K s).space ≠ convexHull ℝ (t : Set E) := by
  have hdE : dE = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hdP : dP = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dE
  subst dP
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  let P := faceStarComplex K s
  let Q := faceStarComplex L (s.image φ)
  let _ : Finite P.faces := (faceStarComplex_faces_finite K s).to_subtype
  let _ : Finite Q.faces := (faceStarComplex_faces_finite L (s.image φ)).to_subtype
  have hK := hL.of_isPLHomeomorphOn h.symm.isPLHomeomorphOn
  have hQ : IsPLBall 2 Q.space :=
    hL.isCombinatorialManifoldWithBoundary.isPLBall_faceStarComplex L (h.image₁ _ hs)
  have htL := h.image₁ _ ht
  have hsL := h.image₁ _ hs
  have hstL := Finset.image_mono φ hst
  have htLcard : (t.image φ).card = 3 := (h.card_image_left ht).trans htcard
  have hsLcard : (s.image φ).card = 1 ∨ (s.image φ).card = 2 := by
    rwa [h.card_image_left hs]
  have htQ : t.image φ ∈ Q.faces := mem_faceStarComplex_faces_of_subset L htL hstL
  have htraceL := h.boundaryComplex_inter_convexHull_image
    hK.isCombinatorialManifoldWithBoundary ht hst (by omega) htrace
  rw [← frontier_space_eq_boundaryComplex_space hL.isCombinatorialManifoldWithBoundary] at htraceL
  have htraceQ : frontier Q.space ∩ convexHull ℝ ((t.image φ : Finset _) : Set _) =
      ⋃ v ∈ s.image φ, convexHull ℝ (((t.image φ).erase v : Finset _) : Set _) := by
    simpa only [Q, Finset.coe_erase] using
      frontier_faceStarComplex_inter_convexHull L htL hstL
        (by simpa only [Finset.coe_erase] using htraceL)
  have hPQ : IsGlueIso P Q φ ψ := h.faceStarComplex hs
  have hneQ : Q.space ≠ convexHull ℝ ((t.image φ : Finset _) : Set _) := by
    intro heq
    let x := (s.image φ).centroid ℝ id
    have hx : x ∈ openSimplex (s.image φ) := centroid_mem_openSimplex (L.nonempty_of_mem_faces hsL)
    have hxint := openSimplex_subset_interior_of_frontier_inter_eq Q htQ hstL
      (by simpa only [Finset.coe_erase] using htraceQ) hx
    have hxfront : x ∈ frontier (convexHull ℝ ((t.image φ : Finset _) : Set _)) := by
      rw [frontier_convexHull_eq_simplexBoundary (L.indep htL) (by simpa using htLcard)]
      apply (simplexBoundary (t.image φ) (L.indep htL)).convexHull_subset_space
        ⟨hstL, L.nonempty_of_mem_faces hsL, ?_⟩ (openSimplex_subset_convexHull (s.image φ) hx)
      intro heq'
      have hc := congrArg Finset.card heq'
      rcases hsLcard with hc' | hc' <;> omega
    exact hxfront.2 (heq ▸ hxint)
  constructor
  · have htraceQ' : (boundaryComplex 2 Q).space ∩ convexHull ℝ ((t.image φ : Finset _) : Set _) =
        ⋃ v ∈ s.image φ, convexHull ℝ (((t.image φ).erase v : Finset _) : Set _) := by
      rw [← frontier_space_eq_boundaryComplex_space hQ.isCombinatorialManifoldWithBoundary]
      exact htraceQ
    have hback := hPQ.symm.boundaryComplex_inter_convexHull_image
      hQ.isCombinatorialManifoldWithBoundary htQ hstL (by omega) htraceQ'
    simpa only [h.image_image_left ht, h.image_image_left hs] using hback
  · intro heq
    apply hneQ
    rw [← hPQ.image_left, heq]
    exact hPQ.image_convexHull (mem_faceStarComplex_faces_of_subset K ht hst)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/FaceStarTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SimplexDiskStraightening.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [dE : DecidableEq E] [dP : DecidableEq (EuclideanSpace ℝ (Fin 2))]

open Classical in
theorem exists_isPLHomeomorphOn_eraseTriangleComplex_ne_face_on_simplexBoundary
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : T.card = 4) (hspan : affineSpan ℝ (T : Set E) = ⊤)
    (R K : Geometry.SimplicialComplex ℝ E)
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    [Finite K.faces] [Finite L.faces]
    (hR : IsSubdivision R (simplexBoundary T hT)) (hKR : K.faces ⊆ R.faces)
    {φ : E → EuclideanSpace ℝ (Fin 2)} {ψ : EuclideanSpace ℝ (Fin 2) → E}
    (hL : IsPLBall 2 L.space) (hIso : IsGlueIso K L φ ψ)
    (hstars : ∀ u ∈ R.faces, ∃ a ∈ (simplexBoundary T hT).vertices,
      (⋃ v ∈ u, closedStar R v) ⊆ openStar (simplexBoundary T hT) a)
    {t₀ : Finset E} (ht₀ : t₀ ∈ K.faces) (ht₀card : t₀.card = 3)
    (hne : K.space ≠ convexHull ℝ (t₀ : Set E))
    {U : Set E} (hU : IsOpen U) (hTU : convexHull ℝ (T : Set E) ⊆ U) :
    ∃ t : Finset E, t ∈ K.faces ∧ t.card = 3 ∧ t ≠ t₀ ∧
      IsPLBall 2 (eraseTriangleComplex K t).space ∧
      ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧
        h '' convexHull ℝ (T : Set E) = convexHull ℝ (T : Set E) ∧
        h '' K.space = (eraseTriangleComplex K t).space ∧ EqOn h id Uᶜ := by
  have hdE : dE = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hdP : dP = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dE
  subst dP
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 2)) := Classical.decEq _
  have hK := hL.of_isPLHomeomorphOn hIso.symm.isPLHomeomorphOn
  obtain ⟨t, s, ht, htcard, htt₀, hs, hst, hscard, htrace, hinter, hball⟩ :=
    exists_isPLBall_eraseTriangleComplex_of_isGlueIso_planar K L hIso hL ht₀ ht₀card hne
  obtain ⟨hPtrace, hPne⟩ := boundaryComplex_faceStarComplex_inter_convexHull_of_isGlueIso_planar
    hIso hL ht htcard hs hst hscard htrace
  obtain ⟨a, ha, hstar⟩ := hstars t (hKR ht)
  have haT : a ∈ T := ha.1 (Finset.mem_singleton_self a)
  have hPstar : (faceStarComplex K s).space ⊆ openStar (simplexBoundary T hT) a := by
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    intro x hx
    obtain ⟨u, hu, hxu⟩ := (faceStarComplex K s).mem_space_iff.mp hx
    apply hstar
    refine mem_iUnion₂.mpr ⟨v, hst hv, mem_iUnion₂.mpr ⟨u ∪ s, ⟨hKR hu.2, ?_⟩, ?_⟩⟩
    · exact subset_convexHull ℝ _ (Finset.mem_union_right _ hv)
    · exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) hxu
  obtain ⟨h, hh, hC, hD, hfix⟩ := exists_isPLHomeomorphOn_eraseTriangleComplex_on_simplexBoundary
    T hT hcard hspan R K hR hKR hK ht htcard hs hst hscard hPtrace hPne hinter haT hPstar hU hTU
  exact ⟨t, ht, htcard, htt₀, hball, h, hh, hC, hD, hfix⟩

open Classical in
theorem exists_isPLHomeomorphOn_straighten_to_face_on_simplexBoundary
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : T.card = 4) (hspan : affineSpan ℝ (T : Set E) = ⊤)
    (R K : Geometry.SimplicialComplex ℝ E)
    (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    [Finite K.faces] [Finite L.faces]
    (hR : IsSubdivision R (simplexBoundary T hT)) (hKR : K.faces ⊆ R.faces)
    {φ : E → EuclideanSpace ℝ (Fin 2)} {ψ : EuclideanSpace ℝ (Fin 2) → E}
    (hL : IsPLBall 2 L.space) (hIso : IsGlueIso K L φ ψ)
    (hstars : ∀ u ∈ R.faces, ∃ a ∈ (simplexBoundary T hT).vertices,
      (⋃ v ∈ u, closedStar R v) ⊆ openStar (simplexBoundary T hT) a)
    {t₀ : Finset E} (ht₀ : t₀ ∈ K.faces) (ht₀card : t₀.card = 3)
    {U : Set E} (hU : IsOpen U) (hTU : convexHull ℝ (T : Set E) ⊆ U) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧
      h '' convexHull ℝ (T : Set E) = convexHull ℝ (T : Set E) ∧
      h '' K.space = convexHull ℝ (t₀ : Set E) ∧ EqOn h id Uᶜ := by
  have hK := hL.of_isPLHomeomorphOn hIso.symm.isPLHomeomorphOn
  by_cases heq : K.space = convexHull ℝ (t₀ : Set E)
  · refine ⟨Homeomorph.refl E, ?_, image_id _, (image_id _).trans heq, fun _ _ => rfl⟩
    exact ⟨bijOn_id univ, isPiecewiseAffineOn_id isOpen_univ,
      (isPiecewiseAffineOn_id isOpen_univ).congr fun _ hx => (bijOn_id univ).invOn_invFunOn.1 hx⟩
  · obtain ⟨t, ht, htcard, htt₀, hball, g, hg, hgC, hgK, hgfix⟩ :=
      exists_isPLHomeomorphOn_eraseTriangleComplex_ne_face_on_simplexBoundary
        T hT hcard hspan R K L hR hKR hL hIso hstars ht₀ ht₀card heq hU hTU
    let K' := eraseTriangleComplex K t
    let L' := eraseTriangleComplex L (t.image φ)
    let _ : Finite K'.faces := (eraseTriangleComplex_faces_finite K t).to_subtype
    let _ : Finite L'.faces := (eraseTriangleComplex_faces_finite L (t.image φ)).to_subtype
    have hK'R : K'.faces ⊆ R.faces := (eraseTriangleComplex_faces_subset K t).trans hKR
    have hIso' : IsGlueIso K' L' φ ψ := hIso.eraseTriangleComplex ht
    have hL' : IsPLBall 2 L'.space := hball.of_isPLHomeomorphOn hIso'.isPLHomeomorphOn
    have ht₀' : t₀ ∈ K'.faces :=
      (mem_eraseTriangleComplex_triangle_iff K t
        (fun u hu => card_le_of_isPLBall K hK hu) ht₀card).mpr ⟨ht₀, htt₀.symm⟩
    obtain ⟨H, hH, hHC, hHK, hHfix⟩ := exists_isPLHomeomorphOn_straighten_to_face_on_simplexBoundary
      T hT hcard hspan R K' L' hR hK'R hL' hIso' hstars ht₀' ht₀card hU hTU
    refine ⟨g.trans H, hg.trans hH, ?_, ?_, ?_⟩
    · change (fun x => H (g x)) '' convexHull ℝ (T : Set E) = _
      rw [← image_image H g, hgC, hHC]
    · change (fun x => H (g x)) '' K.space = _
      rw [← image_image H g, hgK]
      exact hHK
    · intro x hx
      change H (g x) = x
      rw [hgfix hx, id_eq]
      exact hHfix hx
termination_by {u ∈ K.faces | u.card = 3}.ncard
decreasing_by
  exact ncard_triangles_eraseTriangleComplex_lt K t ht htcard (fun u hu => card_le_of_isPLBall K hK
      hu)

omit [DecidableEq (EuclideanSpace ℝ (Fin 2))] in
open Classical in
theorem exists_isPLHomeomorphOn_straighten_disk_on_simplexBoundary
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : T.card = 4) (hspan : affineSpan ℝ (T : Set E) = ⊤)
    {D : Set E} (hD : IsPLBall 2 D) (hDB : D ⊆ (simplexBoundary T hT).space)
    {U : Set E} (hU : IsOpen U) (hTU : convexHull ℝ (T : Set E) ⊆ U) :
    ∃ a ∈ T, ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧
      h '' convexHull ℝ (T : Set E) = convexHull ℝ (T : Set E) ∧
      h '' D = convexHull ℝ ((T.erase a : Finset E) : Set E) ∧ EqOn h id Uᶜ := by
  have hdE : dE = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst dE
  let B := simplexBoundary T hT
  let _ : Finite B.faces := (simplexBoundary_faces_finite T hT).to_subtype
  obtain ⟨R, K, L, φ, ψ, hR, hRfin, hKR, hKfin, hKD, hLfin, hL, hIso, hstars⟩ :=
    exists_isSubdivision_subcomplex_isGlueIso_planar B hD hDB
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite K.faces := hKfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  have hK : IsPLBall 2 K.space := hKD.symm ▸ hD
  obtain ⟨x, hx⟩ := hK.nonempty
  obtain ⟨u, hu, -⟩ := K.mem_space_iff.mp hx
  obtain ⟨t₀, ht₀, -, ht₀card⟩ := exists_face_superset_card_eq_of_isPLBall K hK hu
  obtain ⟨g, hg, hgC, hgK, hgfix⟩ := exists_isPLHomeomorphOn_straighten_to_face_on_simplexBoundary
    T hT hcard hspan R K L hR hKR hL hIso hstars ht₀ ht₀card hU hTU
  obtain ⟨v, hv, ht₀v⟩ := hR.exists_face_subset (hKR ht₀)
  have hnot : ¬T ⊆ v := fun h => hv.2.2 (Finset.Subset.antisymm hv.1 h)
  obtain ⟨a, ha, hav⟩ := Finset.not_subset.mp hnot
  let F := T.erase a
  have hF : AffineIndependent ℝ ((↑) : F → E) := affineIndependent_of_subset hT (Finset.erase_subset
      a T)
  have hFcard : F.card = 3 := by rw [Finset.card_erase_of_mem ha, hcard]
  have hFface : F ∈ B.faces := erase_mem_simplexBoundary_faces hT (by omega) ha
  have ht₀F : convexHull ℝ (t₀ : Set E) ⊆ convexHull ℝ (F : Set E) :=
    ht₀v.trans (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_erase.mpr ⟨hv.1, hav⟩)))
  let J := restrict R (convexHull ℝ (F : Set E))
  let _ : Finite J.faces := (restrict_faces_finite R _).to_subtype
  have hJspace : J.space = convexHull ℝ (F : Set E) :=
    restrict_space_of_eq_biUnion R _ (hR.convexHull_eq_biUnion hFface)
  have hJ : IsPLBall 2 J.space := hJspace.symm ▸ isPLBall_convexHull_of_affineIndependent F hF
      hFcard
  have ht₀J : t₀ ∈ J.faces := ⟨hKR ht₀, ht₀F⟩
  obtain ⟨S, hS, hScard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
    (n := 1) (by simp) (0 : EuclideanSpace ℝ (Fin 2)) Filter.univ_mem
  obtain ⟨A, hA⟩ := exists_isPLHomeomorphOn_affine_of_card_eq hF hS (hFcard.trans hScard.symm)
  have hJAff : ∀ w ∈ J.faces, ∃ C : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      EqOn A C (convexHull ℝ (w : Set E)) := fun _ _ => ⟨A, fun _ _ => rfl⟩
  have hAinj : InjOn A J.space := hJspace.symm ▸ hA.bijOn.injOn
  obtain ⟨L', ψ', hL'fin, -, hIso', hA', -, -⟩ := exists_isGlueIso_of_affineOn_faces J hJAff hAinj
  let _ : Finite L'.faces := hL'fin.to_subtype
  have hL' : IsPLBall 2 L'.space := hJ.of_isPLHomeomorphOn hA'
  obtain ⟨H, hH, hHC, hHJ, hHfix⟩ := exists_isPLHomeomorphOn_straighten_to_face_on_simplexBoundary
    T hT hcard hspan R J L' hR (restrict_faces_subset R _) hL' hIso' hstars ht₀J ht₀card hU hTU
  have hHinvC : H.symm '' convexHull ℝ (T : Set E) = convexHull ℝ (T : Set E) := by
    calc
      H.symm '' convexHull ℝ (T : Set E) = H.symm '' (H '' convexHull ℝ (T : Set E)) :=
        congrArg (Set.image H.symm) hHC.symm
      _ = _ := by rw [H.image_symm, H.injective.preimage_image]
  have hHinvD : H.symm '' convexHull ℝ (t₀ : Set E) = convexHull ℝ (F : Set E) := by
    calc
      H.symm '' convexHull ℝ (t₀ : Set E) = H.symm '' (H '' J.space) :=
        congrArg (Set.image H.symm) hHJ.symm
      _ = J.space := by rw [H.image_symm, H.injective.preimage_image]
      _ = _ := hJspace
  refine ⟨a, ha, g.trans H.symm, hg.trans hH.homeomorph_symm, ?_, ?_, ?_⟩
  · change (fun x => H.symm (g x)) '' convexHull ℝ (T : Set E) = _
    rw [← image_image H.symm g, hgC, hHinvC]
  · change (fun x => H.symm (g x)) '' D = _
    rw [← image_image H.symm g, ← hKD, hgK, hHinvD]
  · intro y hy
    change H.symm (g y) = y
    rw [hgfix hy, id_eq]
    have heq := congrArg H.symm (hHfix hy)
    simpa only [Homeomorph.symm_apply_apply, id_eq] using heq.symm

omit dP in
open Classical in
theorem exists_isPLHomeomorphOn_straighten_disk_in_tetrahedron
    (T : Finset (EuclideanSpace ℝ (Fin 3)))
    (hT : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 3))) (hcard : T.card = 4)
    {D : Set (EuclideanSpace ℝ (Fin 3))} (hD : IsPLBall 2 D)
    (hDC : D ⊆ frontier (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3)))))
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hTU : convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) ⊆ U) :
    ∃ a ∈ T, ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn h univ univ ∧
      h '' convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) =
        convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) ∧
      h '' D = convexHull ℝ ((T.erase a : Finset (EuclideanSpace ℝ (Fin 3))) : Set _) ∧
      EqOn h id Uᶜ := by
  have hspan : affineSpan ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ := by
    have h := hT.affineSpan_eq_top_iff_card_eq_finrank_add_one
    rw [Subtype.range_coe] at h
    exact h.mpr (by simpa using hcard)
  have hDB : D ⊆ (simplexBoundary T hT).space := by
    rwa [frontier_convexHull_eq_simplexBoundary hT (by simpa using hcard)] at hDC
  exact exists_isPLHomeomorphOn_straighten_disk_on_simplexBoundary T hT hcard hspan hD hDB hU hTU

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SimplexDiskStraightening.lean ======
