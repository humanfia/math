-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/DiskMarkings.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SurfaceDisks
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SetCharts
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.AffineInverse
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Coning
import LeanPool.ClassificationOfSurfaces.Moise.ConeExtension

noncomputable section
open Set Topology LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open LeanEval.Topology.ClassificationOfSurfaces.Moise (IsTriangle)

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- Coning between plane triangles preserves the prescribed map on their boundaries.
The inverse on the solid triangle has finite affine formulas as well. -/
theorem mark_triangle {C T : Set DiskPlane} (hC : IsTriangle C) (hT : IsTriangle T)
    (u : frontier C ≃ₜ frontier T) (hu : ChartFormulas u) :
    ∃ d : C ≃ₜ T, (∀ (x : C) (hx : x.val ∈ frontier C), (d x).val = (u ⟨x.val,hx⟩).val) ∧
      ChartFormulas d ∧ ChartFormulas d.symm := by
  obtain ⟨s,hs,rfl⟩ := hC
  let B : AffineBasis (Fin 3) ℝ DiskPlane := ⟨s,hs,
    hs.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩
  obtain ⟨a,ha⟩ := hT.infinite_interior.nonempty
  obtain ⟨F,hF⟩ := hu
  obtain ⟨d,hd,G,hG⟩ := cone_basis_of_star_center B hT.isCompact (radialCenter_of_convex hT.convex ha) u F hF
  have hc := (finite_range B).isCompact_convexHull ℝ
  have hr := ((convex_convexHull ℝ (range B)).closure_interior_eq_closure_of_nonempty_interior
    ⟨_, B.centroid_mem_interior_convexHull⟩).trans hc.isClosed.closure_eq
  exact ⟨d,hd,⟨G,hG⟩,inverse_formulas_of_regular_source d hc hr G hG⟩

/-- A PL marking of a polygonal rim by a triangle boundary extends over the closed
polygonal region, with finite affine formulas in both directions. -/
theorem mark_plane_polygon (J : Moise.PolygonalCircle) {T : Set DiskPlane} (hT : IsTriangle T)
    (f : DiskPlane → DiskPlane) (hf : ContinuousOn f J.carrier) (hi : InjOn f J.carrier)
    (himage : f '' J.carrier = frontier T) (F : Finset (DiskPlane →ᵃ[ℝ] DiskPlane))
    (hF : ∀ x ∈ J.carrier, ∃ A ∈ F, f x = A x) :
    ∃ d : J.closedRegion ≃ₜ T, (∀ (x : J.closedRegion), x.val ∈ J.carrier → (d x).val = f x.val) ∧
      ChartFormulas d ∧ ChartFormulas d.symm := by
  obtain ⟨s,hs,⟨C,hC,hsr,hsC⟩,_⟩ := J.polygonal_schoenflies_rel univ isOpen_univ (subset_univ _)
  let g := f ∘ s.symm
  have hback : s.symm '' frontier C = J.carrier := by rw [← hsr,image_image]; simp
  have hmaps : MapsTo s.symm (frontier C) J.carrier := image_subset_iff.mp hback.subset
  have him : g '' frontier C = frontier T := by rw [image_comp,hback,himage]
  let w := compactImageChart (hC.isCompact.of_isClosed_subset isClosed_frontier hC.isCompact.isClosed.frontier_subset) g
    (hf.comp s.symm.continuous.continuousOn hmaps) (hi.comp s.symm.injective.injOn hmaps) him
  have hfw : ChartFormulas w := by
    classical
    obtain ⟨G,hG⟩ := hs.backward
    refine ⟨Finset.image₂ AffineMap.comp F G,fun x => ?_⟩
    obtain ⟨A,hA,ha⟩ := hG x.val
    obtain ⟨L,hL,hl⟩ := hF _ (hmaps x.2)
    exact ⟨L.comp A,Finset.mem_image₂.mpr ⟨L,hL,A,hA,rfl⟩,hl.trans (congrArg L ha)⟩
  obtain ⟨d,hd,hdf,hdi⟩ := mark_triangle hC hT w hfw
  let m := (s.image J.closedRegion).trans (Homeomorph.setCongr hsC)
  have hm : ChartFormulas m := .of_ambient hs.forward (fun _ => rfl)
  have hmi : ChartFormulas m.symm := .of_ambient hs.backward (fun _ => rfl)
  refine ⟨m.trans d,fun x hx => ?_,hm.trans hdf,hdi.trans hmi⟩
  have hy : (m x).val ∈ frontier C := hsr ▸ mem_image_of_mem s hx
  exact (hd (m x) hy).trans (congrArg f (s.symm_apply_apply x.val))

/-- Fill a specified polygonal parametrization of the rim of a compact part of the
tetrahedral sphere. In particular, two disks sharing a parametrized rim can be
parametrized independently with exact agreement along it. -/
theorem mark_surface_disk (b : AffineBasis (Fin 4) ℝ R3) {K : Set R3}
    (hc : IsCompact K) (hK : K ⊆ frontier (solid b)) (hp : ¬ frontier (solid b) ⊆ K)
    (hne : (interior (Subtype.val ⁻¹' K : Set (frontier (solid b)))).Nonempty)
    (J : Moise.PolygonalCircle) (u : DiskPlane → R3) (hu : ContinuousOn u J.carrier)
    (hi : InjOn u J.carrier)
    (hrim : u '' J.carrier = Subtype.val '' frontier (Subtype.val ⁻¹' K : Set (frontier (solid b))))
    (F : Finset (DiskPlane →ᵃ[ℝ] R3)) (hF : ∀ x ∈ J.carrier, ∃ A ∈ F, u x = A x) :
    ∃ d : J.closedRegion ≃ₜ K, (∀ (x : J.closedRegion), x.val ∈ J.carrier → (d x).val = u x.val) ∧
      ChartFormulas d ∧ ChartFormulas d.symm := by
  classical
  obtain ⟨e,C,hC,hKs,him,hr⟩ := recognize_surface_disk b hc hK hp hne J u hu hi hrim F hF
  have hmap : MapsTo u J.carrier K := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hrim ▸ mem_image_of_mem u hx
    exact he ▸ (hc.isClosed.preimage continuous_subtype_val).frontier_subset hy
  obtain ⟨G,hG⟩ := e.forward_formulas
  have hGF (x) (hx : x ∈ J.carrier) : ∃ L ∈ Finset.image₂ AffineMap.comp G F,
      (e.toFun ∘ u) x = L x := by
    obtain ⟨A,hA,ha⟩ := hF x hx
    obtain ⟨M,hM,hm⟩ := hG (u x)
    exact ⟨M.comp A,Finset.mem_image₂.mpr ⟨M,hM,A,hA,rfl⟩,hm.trans (congrArg M ha)⟩
  obtain ⟨d,hd,hdf,hdi⟩ := mark_plane_polygon J hC (e.toFun ∘ u)
    (e.continuous_forward.comp_continuousOn hu) (e.toPartialEquiv.injOn.comp hi (hmap.mono_right hKs)) hr _ hGF
  let m := compactImageChart hc e.toFun e.continuous_forward.continuousOn (e.toPartialEquiv.injOn.mono hKs) him
  have hf : ChartFormulas m := .of_ambient e.forward_formulas (fun _ => rfl)
  have hmi (y : C) : (m.symm y).val = e.invFun y.val :=
    (e.left_inv' (hKs (m.symm y).2)).symm.trans (congrArg e.invFun (congrArg Subtype.val (m.apply_symm_apply y)))
  have hmf : ChartFormulas m.symm := .of_ambient e.backward_formulas hmi
  refine ⟨d.trans m.symm,fun x hx => ?_,hdf.trans hmf,hf.trans hdi⟩
  exact (hmi (d x)).trans ((congrArg e.invFun (hd x hx)).trans (e.left_inv' (hKs (hmap hx))))

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
