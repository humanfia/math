-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/PolyhedralCap.lean.
-- Adapted from o150/x0392 at 715ed45, PolyhedralCap.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.SphericalCap
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.SheetComponents
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.RegionSheets

open Set Function Topology LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- On a finite-sheet surface with spherical components every marked polygon
bounds a disk with a finite physical presentation and its exact boundary values. -/
theorem marked_cap_of_spherical_components {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} (hq : IsLocallyInjective q) {B : Set Y} (surface : HasSheetPresentation q B)
    (sphere : ∀ y : B, Nonempty (connectedComponent y ≃ₜ RimSphere))
    (J : PolygonalCircle) (f : C(J.carrier,B)) (fi : Injective f)
    (rim : HasSheetPresentation q (range (fun x => (f x).val))) :
    ∃ b : C(Plane,Y), Injective b ∧ MapsTo b J.closedRegion B ∧
      (∀ x : J.carrier, b x.val = (f x).val) ∧ HasSheetPresentation q (b '' J.closedRegion) := by
  let x : J.carrier := ⟨J.vertex 0,J.vertex_mem_carrier 0⟩
  let M := connectedComponent (f x)
  let _ : PreconnectedSpace J.carrier := isPreconnected_iff_preconnectedSpace.mp J.isConnected_carrier.isPreconnected
  have sub : range f ⊆ M := (isPreconnected_range f.continuous).subset_connectedComponent (mem_range_self x)
  let v : C(J.carrier,M) := ⟨fun z => ⟨f z,sub (mem_range_self z)⟩,f.continuous.subtype_mk _⟩
  obtain ⟨s⟩ := sphere (f x)
  obtain ⟨k,ke,hk,_⟩ := cap_on_spherical_component s J v (fun _ _ h => fi (congrArg Subtype.val h))
  let g := (ContinuousMap.subtypeVal M).comp k
  have ge : IsOpenEmbedding g := (surface.open_component (f x)).isOpenEmbedding_subtypeVal.comp ke
  let b := (ContinuousMap.subtypeVal B).comp g
  have agrees (z : J.carrier) : b z.val = (f z).val :=
    congrArg (fun u : M => u.val.val) (hk z)
  refine ⟨b,Subtype.val_injective.comp ge.injective,fun z _ => (g z).property,agrees,?_⟩
  let C := b '' J.closedRegion
  have cl : IsClosed C := (J.isCompact_closedRegion.image b.continuous).isClosed
  have bc : J.carrier ⊆ J.closedRegion := J.closedRegion_eq_union ▸ subset_union_right
  have cut : (Subtype.val ⁻¹' C : Set B) = g '' J.closedRegion := by
    ext z
    constructor
    · rintro ⟨w,hw,we⟩
      exact ⟨w,hw,Subtype.ext we⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w,hw,rfl⟩
  apply sheets_of_marked_relative_frontier hq surface rim cl (fun _ ⟨z,_,eq⟩ => eq ▸ (g z).property)
  · rintro _ ⟨_,z,rfl⟩
    exact ⟨z.val,bc z.property,agrees z⟩
  · intro z hz
    rw [cut,frontier_of_open_polygon_chart J ge] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    exact ⟨⟨w,hw⟩,(agrees ⟨w,hw⟩).symm⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
