-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalDisk.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalDisk.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolyhedralCap
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OuterSheets
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.AnnulusCap
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalTrim

open Set Function Topology LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- A topologically marked terminal disk whose physical image is polyhedral.
The original outer annulus is retained exactly up to a polygon, and the whole
replacement cap lies in the specified open target. -/
theorem terminal_marked_disk {Y : Type} [TopologicalSpace Y] [T2Space Y]
    {q : Y → R3} (hq : IsLocalHomeomorph q) {S U : Set Y}
    (sheets : HasSheetPresentation q S) (op : IsOpen U) (su : S ⊆ U)
    (split : ∀ N : CollaredNeighborhood S U, DoubleCoverSections N.carrier)
    (spheres : ∀ N : CollaredNeighborhood S U, HasHalfSpaceCharts N.carrier →
      HasSheetPresentation q N.carrier → HasSheetPresentation q (frontier N.carrier) →
      DoubleCoverSections N.carrier → ∀ y : frontier N.carrier,
        Nonempty (connectedComponent y ≃ₜ RimSphere))
    {D A : Set Plane} [ContractibleSpace D] (dc : IsCompact D) (ac : IsCompact A)
    (din : D ⊆ interior (D ∪ A)) (a : C(A,Y)) (ai : Injective a)
    (ann : HasSheetPresentation q (range a)) (seam : ∀ z : A, a z ∈ S ↔ z.val ∈ D)
    (sc : IsPathConnected (Subtype.val ⁻¹' D : Set A))
    (forms : Finset (Plane →ᵃ[ℝ] R3)) (aff : ∀ z : A, ∃ L ∈ forms, q (a z) = L z.val) :
    ∃ (J : PolygonalCircle) (g : C((D ∪ A : Set Plane),Y)), Injective g ∧
      HasSheetPresentation q (range g) ∧ HasSheetPresentation q (g '' (Subtype.val ⁻¹' J.closedRegion)) ∧
      D ⊆ J.interiorRegion ∧
      J.closedRegion ⊆ interior (D ∪ A) ∧
      (∀ x, x.val ∈ J.closedRegion → g x ∈ U) ∧
      ∀ z : A, z.val ∉ J.interiorRegion → g ⟨z.val,Or.inr z.property⟩ = a z := by
  obtain ⟨N,J,flat,solid,bd,_,cut,core,inside⟩ :=
    polygonal_cut_of_clean_collar hq sheets op su ac dc din a ai ann seam sc forms aff
  have ca : J.carrier ⊆ A := by
    rintro y hy
    obtain ⟨z,_,rfl⟩ := cut.ge hy
    exact z.property
  let j := ContinuousMap.inclusion ca
  have cb (x : J.carrier) : a (j x) ∈ frontier N.carrier := by
    obtain ⟨z,hz,eq⟩ := cut.ge x.property
    have same : z = j x := Subtype.ext eq
    exact same ▸ hz
  let f : C(J.carrier,frontier N.carrier) :=
    ⟨fun x => ⟨a (j x),cb x⟩,(a.continuous.comp j.continuous).subtype_mk _⟩
  have fi : Injective f := fun x y eq => (inclusion_injective ca) (ai (congrArg Subtype.val eq))
  have trace : range (fun z => (f z).val) = a '' (Subtype.val ⁻¹' J.carrier) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨j x,x.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z.val,hz⟩,rfl⟩
  obtain ⟨rims,outer⟩ := sheets_of_cut_annulus hq.isLocallyInjective ac a ai ann bd J cut
  obtain ⟨b,bi,caps,marks,poly⟩ := marked_cap_of_spherical_components hq.isLocallyInjective bd
    (spheres N flat solid bd (split N)) J f fi (trace.symm ▸ rims)
  have agree (z : A) (hz : z.val ∈ J.carrier) : b z.val = a z := marks ⟨z.val,hz⟩
  obtain ⟨g,gi,inner,annulus,full⟩ := attach_marked_polygon_cap ac a ai J core
    (inside.trans interior_subset) cut b bi caps agree
  have cap_image : g '' (Subtype.val ⁻¹' J.closedRegion) = b '' J.closedRegion := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,hz,(inner z hz).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,interior_subset (inside hz)⟩,hz,inner _ hz⟩
  refine ⟨J,g,gi,full.symm ▸ poly.union outer,cap_image.symm ▸ poly,core,inside,fun z hz => ?_,annulus⟩
  rw [inner z hz]
  exact N.within (N.compact.isClosed.frontier_subset (caps hz))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
