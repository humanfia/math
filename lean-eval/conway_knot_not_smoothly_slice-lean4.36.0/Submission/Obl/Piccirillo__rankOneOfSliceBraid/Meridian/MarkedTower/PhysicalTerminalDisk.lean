-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/PhysicalTerminalDisk.lean.
-- Adapted from o150/x0392 at 715ed45, PhysicalTerminalDisk.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalDisk
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.RepairCapChart

open Set Function Topology LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- The terminal disk is physically piecewise affine, with its original
exterior parameters and an entire replacement cap in the chosen open set. -/
theorem terminal_physical_disk {Y : Type} [TopologicalSpace Y] [T2Space Y]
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
    ∃ (J : PolygonalCircle) (k : C((D ∪ A : Set Plane),Y)), Injective k ∧
      D ⊆ J.interiorRegion ∧ J.closedRegion ⊆ interior (D ∪ A) ∧
      (∀ z, z.val ∈ J.closedRegion → k z ∈ U) ∧
      (∀ z : A, z.val ∉ J.interiorRegion → k ⟨z.val,Or.inr z.property⟩ = a z) ∧
      ∃ G : Finset (Plane →ᵃ[ℝ] R3), ∀ z : (D ∪ A : Set Plane), ∃ L ∈ G, q (k z) = L z.val := by
  obtain ⟨J,g,gi,_,cap,core,inside,small,annulus⟩ :=
    terminal_marked_disk hq sheets op su split spheres dc ac din a ai ann seam sc forms aff
  have outer (z : (D ∪ A : Set Plane)) (hz : z.val ∉ J.interiorRegion) :
      ∃ L ∈ forms, q (g z) = L z.val := by
    have za : z.val ∈ A := z.property.resolve_left (fun hd => hz (core hd))
    obtain ⟨L,hL,eq⟩ := aff ⟨z.val,za⟩
    exact ⟨L,hL,(congrArg q (annulus ⟨z.val,za⟩ hz)).trans eq⟩
  obtain ⟨k,ki,_,ex,inc,G,mark⟩ :=
    repair_sheet_cap_chart hq (dc.union ac) g gi J (inside.trans interior_subset) cap forms outer
  refine ⟨J,k,ki,core,inside,fun z hz => ?_,fun z hz => (ex _ hz).trans (annulus z hz),G,mark⟩
  obtain ⟨w,hw,eq⟩ := inc z hz
  exact eq ▸ small w hw

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
