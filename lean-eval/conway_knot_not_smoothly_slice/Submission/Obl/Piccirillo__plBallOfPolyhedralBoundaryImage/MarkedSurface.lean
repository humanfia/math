-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/MarkedSurface.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SurfaceImage
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SphereMesh
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SetCharts
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.LevelDisks

/-! Triangulation and regular cuts of a marked PL sphere before choosing a filling. -/

open Set LeanEval.KnotTheory Geometry
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

theorem extend_surface_chart {P Q : Set R3} (pc : IsClosed P) (u : P ≃ₜ Q) :
    ∃ f : C(R3,R3), ∀ x : P, f x.val = (u x).val := by
  let v : C(P,R3) := ⟨fun x => (u x).val, continuous_subtype_val.comp u.continuous⟩
  obtain ⟨f,hf⟩ := ContinuousMap.exists_restrict_eq pc v
  exact ⟨f,fun x => DFunLike.congr_fun hf x⟩

/-- Every finitely affine intrinsic marking of a tetrahedral sphere gives an image
mesh with exactly the original incidence and an inverse with finitely many formulas. -/
theorem marked_sphere_mesh (b : AffineBasis (Fin 4) ℝ R3) {S : Set R3}
    (u : frontier (solid b) ≃ₜ S) (uf : ChartFormulas u) :
    ∃ J : Mesh, J.faces.Finite ∧ J.space = S ∧ SurfaceTriangles J ∧ ChartFormulas u.symm := by
  classical
  let T := solid b
  have cT : IsCompact T := (finite_range b).isCompact_convexHull ℝ
  have rT : closure (interior T) = T := ((convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
    ⟨_,b.centroid_mem_interior_convexHull⟩).trans cT.isClosed.closure_eq
  let _ : CompactSpace (frontier T) := isCompact_iff_compactSpace.mp
    (cT.of_isClosed_subset isClosed_frontier cT.isClosed.frontier_subset)
  have cs : IsCompact S := isCompact_iff_compactSpace.mpr u.compactSpace
  obtain ⟨f,hf⟩ := extend_surface_chart isClosed_frontier u
  obtain ⟨g,hg⟩ := extend_surface_chart cs.isClosed u.symm
  obtain ⟨F,hF⟩ := uf
  have hlocal (x) (hx : x ∈ frontier T) : ∃ L ∈ F, f x = L x := by
    rw [hf ⟨x,hx⟩]
    exact hF ⟨x,hx⟩
  obtain ⟨_,K,_,_,_,hK,hks,hkl⟩ := triangulate_tetrahedron_trace b.ind f.continuous F hlocal
  have inv (x) (hx : x ∈ K.space) : g (f x) = x := by
    let w : frontier T := ⟨x,hks ▸ hx⟩
    rw [hf w,hg (u w),u.symm_apply_apply]
  have inj : InjOn f K.space := fun x hx y hy h => by rw [← inv x hx,← inv y hy,h]
  obtain ⟨J,hj,hjs,hjT⟩ := embedded_image_surface K (surfaceTriangles_of_frontier rT K hK hks) inj hkl
  have hJ : J.faces.Finite := hj ▸ hK.image _
  have hspace : J.space = S := by
    rw [hjs,hks]
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (hf ⟨x,hx⟩).symm ▸ (u ⟨x,hx⟩).2
    · intro y hy
      let v : S := ⟨y,hy⟩
      exact ⟨(u.symm v).val,(u.symm v).2,(hf (u.symm v)).trans (congrArg Subtype.val (u.apply_symm_apply v))⟩
  obtain ⟨G,hG⟩ : ∃ G : Finset (R3 →ᵃ[ℝ] R3),
      ∀ x ∈ J.space, ∃ L ∈ G, g x = L x := by
    let _ := hJ.to_subtype
    let _ := Fintype.ofFinite J.faces
    choose L hL using (fun s : J.faces => inverse_on_image_faces hJ hj hkl inv s.val s.2)
    refine ⟨Finset.univ.image L,fun x hx => ?_⟩
    obtain ⟨s,hs,hx⟩ := SimplicialComplex.mem_space_iff.mp hx
    let i : J.faces := ⟨s,hs⟩
    exact ⟨L i,Finset.mem_image_of_mem L (Finset.mem_univ i),hL i hx⟩
  exact ⟨J,hJ,hspace,hjT,G,fun x => by rw [← hg x]; exact hG x.val (hspace.symm ▸ x.2)⟩

/-- The innermost plane disk for a marked polyhedral surface is available without
a prior ambient homeomorphism or an already constructed bounded chamber. -/
theorem regular_mesh_disk (B : Mesh) (hB : B.faces.Finite) (hT : SurfaceTriangles B)
    [ChartedSpace SlicePlane B.space] (q : Frame) (c : ℝ) (hr : Regular B (height q) c)
    (hne : ((level q c) ⁻¹' B.space).Nonempty) :
    ∃ J : PolygonalCircle, J.closedRegion ∩ (level q c) ⁻¹' B.space = J.carrier := by
  obtain ⟨ι,hfin,C,hd,he⟩ := regular_mesh_polygons B hB hT q c hr
  let _ := hfin
  have : Nonempty ι := by
    obtain ⟨z,hz⟩ := hne
    obtain ⟨i,_⟩ := mem_iUnion.mp (he ▸ hz)
    exact ⟨i⟩
  obtain ⟨i,hi,_⟩ := innermost_polygon C hd
  refine ⟨C i,Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hz,hS⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (he ▸ hS)
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact (disjoint_left.mp (hi j hji) hz hj).elim
  · intro z hz
    exact ⟨(C i).closedRegion_eq_union ▸ Or.inr hz,he.symm ▸ mem_iUnion.mpr ⟨i,hz⟩⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
