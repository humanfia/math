import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.MarkedResolution
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Meridian.ResolveMarkings
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TrianglePolygon

/-! Localized repair in the given triangle parameters of each disk in the tower. -/

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory
open DiskDescent.Source
open Piccirillo__plBallOfPolyhedralBoundaryImage (trianglePolygon trianglePolygon_region)
open Meridian (SheetTube resolve_marking)
open Meridian.CapAttachments (PhysicalFormulas)

noncomputable section

namespace PlacedSpan

variable {D B U : Set R3} {h : R3 ≃ₜ R3} {A : PreparedMeridian D B U h}
    {L : LiftedDisk (A.flatDisk.restrict D)} {S : DoubleCoverStep L} {W : Set L.ambient}
    (P : PlacedSpan S W) (H : MeridianFrame D B)

theorem plane_formulas : PhysicalFormulas L.projection (H.triangle.domRestrict (P.planeMap H)) := by
  classical
  let := P.finite.fintype
  choose formula mark using fun s : P.mesh.faces => P.affine s.val s.property
  refine ⟨Finset.univ.image (fun s => (formula s).comp H.lift),?_⟩
  intro x
  have hd : H.lift x.val ∈ P.mesh.space := P.space.symm.subset (H.carrier.subset (mem_image_of_mem _ x.property))
  obtain ⟨s,hs,here⟩ := P.mesh.mem_space_iff.mp hd
  let t : P.mesh.faces := ⟨s,hs⟩
  refine ⟨(formula t).comp H.lift,Finset.mem_image_of_mem _ (Finset.mem_univ t),?_⟩
  change S.next.projection (P.lift (H.lift x.val)) = formula t (H.lift x.val)
  exact mark t here

/-- Every circle in the original, un-reindexed marking lies in the chosen
side of the lower neighborhood, away from the physical wall. -/
theorem marked_safe (C : MarkedPolygons (CrossingDiagram.planeDomain (P.coords H)) (P.planeMap H))
    (i : C.Index) : P.planeMap H '' (C.circle i).carrier ⊆ P.safeRegion := by
  rintro _ ⟨x,hx,rfl⟩
  let a : (C.circle i).carrier := ⟨x,hx⟩
  let b := C.partner i a
  exact P.double_safe H ((P.plane_domain H).subset (C.carrier_in i hx))
    ((P.plane_domain H).subset (C.carrier_in _ b.property))
    (fun e => disjoint_left.mp (C.disjoint (C.distinct i).symm) (e ▸ hx) b.property) (C.partner_value i a)

/-- The finite marked circles and the actual unsigned sheet tubes on the
placed projected disk give its required pointwise marked resolution. -/
theorem resolution_of_sheet_tubes (opened : IsOpen W) (hd : IsCompact D)
    (R : P.diagram.CurveRealization (P.coords H))
    (tubes : ∀ i, Nonempty (SheetTube L.projection (P.planeMap H) (R.circle i) (R.circle (P.diagram.componentExchange i)))) :
    P.HasResolution H := by
  classical
  let := L.hausdorff
  have fin := (P.curves H).1
  let N : PairedDiagram (P.coords H) P.lower L.projection :=
    ⟨P.diagram,R,fin,P.exchange_free H,P.inside_source H,P.two,P.physical_faces,fun e => ⟨P.diagram.dis e,P.general e⟩⟩
  let D₀ := CrossingDiagram.planeDomain (P.coords H)
  have domain : D₀ = H.triangle := P.plane_domain H
  have convex : Convex ℝ D₀ := domain.symm ▸ convex_convexHull ..
  let C := N.marking P.finite (P.regular H) convex
  have form : PhysicalFormulas L.projection (D₀.domRestrict (P.planeMap H)) := domain.symm ▸ P.plane_formulas H
  have trace (i : C.Index) : Nonempty (SheetTube L.projection (P.planeMap H) (C.circle i) (C.circle (C.mate i))) := tubes i
  let O := trianglePolygon H.basis
  have region : O.closedRegion = D₀ := (trianglePolygon_region H.basis).trans domain.symm
  have cont : ContinuousOn (P.lower ∘ (P.coords H).lift) D₀ := by
    change ContinuousOn (P.planeMap H) D₀
    rw [domain]
    exact P.plane_continuous H
  obtain ⟨g,cg,ig,fixed,within,fml⟩ := resolve_marking C O region L.localProjection
    cont form trace (P.open_safeRegion opened hd) (P.marked_safe H C)
  change ∃ g : DiskPlane → L.ambient, ContinuousOn g H.triangle ∧ InjOn g H.triangle ∧
    EqOn g (P.planeMap H) (frontier H.triangle) ∧
    g '' H.triangle ⊆ P.planeMap H '' H.triangle ∪ P.safeRegion ∧
    ∃ F : Finset (DiskPlane →ᵃ[ℝ] R3), ∀ x ∈ H.triangle, ∃ M ∈ F, L.projection (g x) = M x
  obtain ⟨F,hF⟩ := fml
  refine ⟨g,domain ▸ cg,domain ▸ ig,domain ▸ fixed,domain ▸ within,F,?_⟩
  intro x hx
  exact hF ⟨x,domain.symm.subset hx⟩

end PlacedSpan
end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
