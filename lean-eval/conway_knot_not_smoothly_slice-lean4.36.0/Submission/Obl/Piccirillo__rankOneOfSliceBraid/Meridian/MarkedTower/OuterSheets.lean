-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/OuterSheets.lean.
-- Adapted from o150/x0392 at 715ed45, OuterSheets.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.RegionSheets
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PlanarRegion

open Set Function Topology LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- The polygon cut and the retained exterior annulus both have finite
physical sheets, as intersections and regions of the original lifted annulus. -/
theorem sheets_of_cut_annulus {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → R3}
    (hq : IsLocallyInjective q) {A : Set Plane} (ac : IsCompact A)
    (a : C(A,Y)) (ai : Injective a) (ann : HasSheetPresentation q (range a))
    {B : Set Y} (surface : HasSheetPresentation q B) (J : PolygonalCircle)
    (cut : Subtype.val '' (a ⁻¹' B) = J.carrier) :
    HasSheetPresentation q (a '' (Subtype.val ⁻¹' J.carrier)) ∧
    HasSheetPresentation q (a '' (Subtype.val ⁻¹' J.interiorRegionᶜ)) := by
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp ac
  have precut : (Subtype.val ⁻¹' J.carrier : Set A) = a ⁻¹' B := by
    rw [← cut,preimage_image_eq _ Subtype.val_injective]
  have marked : HasSheetPresentation q (a '' (Subtype.val ⁻¹' J.carrier)) := by
    rw [precut,image_preimage_eq_inter_range]
    exact surface.inter hq ann
  refine ⟨marked,?_⟩
  let O := (Subtype.val ⁻¹' J.interiorRegionᶜ : Set A)
  let C := a '' O
  have oc : IsClosed O := J.isOpen_interiorRegion.isClosed_compl.preimage continuous_subtype_val
  have cl : IsClosed C := (oc.isCompact.image a.continuous).isClosed
  let e := (a.continuous.isClosedEmbedding ai).isEmbedding.toHomeomorph
  have er (z : A) : (e z).val = a z := rfl
  let K := (Subtype.val ⁻¹' C : Set (range a))
  have eq : e ⁻¹' K = O := by
    change a ⁻¹' (a '' O) = O
    exact preimage_image_eq _ ai
  have rim : J.carrier ⊆ J.interiorRegionᶜ := by
    rw [← J.frontier_interiorRegion]
    exact fun z hz => fun hi => hz.2 (J.isOpen_interiorRegion.interior_eq.symm ▸ hi)
  apply sheets_of_marked_relative_frontier hq ann marked cl (image_subset_range ..)
  · exact fun _ h => image_mono (preimage_mono rim) h.2
  · intro z hz
    obtain ⟨w,rfl⟩ := e.surjective z
    have wh : w ∈ e ⁻¹' frontier K := hz
    rw [e.preimage_frontier,eq] at wh
    have wt := continuous_subtype_val.frontier_preimage_subset J.interiorRegionᶜ wh
    rw [frontier_compl,J.frontier_interiorRegion] at wt
    exact ⟨w,wt,(er w).symm⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
