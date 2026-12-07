import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O154.ProperLineRegion

noncomputable section

variable [planeFacts : Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.JordanTheorems]
include planeFacts

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_surface_crossing_empty_bigon
open Set Topology Schoenflies
open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_crossing_empty_bigon.jordanRegion_compl, obligation o154, Submission/Obl/hs_surface_crossing_empty_bigon/RegionNesting.lean:10-13, lib 73afa41051ce.
theorem jordanRegion_compl (C : Set Plane) : (jordanRegion C)ᶜ = outside C := by
  ext x
  simp only [jordanRegion, mem_compl_iff, mem_union, inside, outside, mem_ofPred_eq]
  tauto

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_crossing_empty_bigon.jordanRegion_mono, obligation o154, Submission/Obl/hs_surface_crossing_empty_bigon/RegionNesting.lean:15-28, lib 73afa41051ce.
/-- A Jordan curve contained in a closed Jordan disk bounds a subdisk. -/
theorem jordanRegion_mono {C D : Set Plane} (hC : IsJordanCurve C)
    (hDC : D ⊆ jordanRegion C) : jordanRegion D ⊆ jordanRegion C := by
  have hsep := jordan_curve_isSeparating hC
  have hdis : Disjoint (outside C) (inside D) :=
    disjoint_inside_of_unbounded_preconnected hsep.isConnected_outside.isPreconnected
      hsep.not_isBounded_outside (fun x hx hxD => by
        have hxnot : x ∉ jordanRegion C := by rwa [← jordanRegion_compl] at hx
        exact hxnot (hDC hxD))
  rintro x (hxD | hxI)
  · exact hDC hxD
  · by_contra hx
    have hxo : x ∈ outside C := by rwa [← jordanRegion_compl]
    exact disjoint_left.mp hdis hxo hxI

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_crossing_empty_bigon.interior_jordanRegion, obligation o154, Submission/Obl/hs_surface_crossing_empty_bigon/RegionNesting.lean:30-46, lib 73afa41051ce.
/-- The interior of a Jordan disk is precisely the bounded complementary
component of its boundary. -/
theorem interior_jordanRegion {C : Set Plane} (hC : IsJordanCurve C) :
    interior (jordanRegion C) = inside C := by
  have hsep := jordan_curve_isSeparating hC
  apply Subset.antisymm
  · intro x hx
    rcases interior_subset hx with hxC | hxI
    · have hxc : x ∈ closure (outside C) := by
        rw [← hsep.frontier_outside] at hxC
        exact frontier_subset_closure hxC
      have hN := isOpen_interior.mem_nhds hx
      obtain ⟨z, hzI, hzO⟩ := mem_closure_iff_nhds.mp hxc _ hN
      have hznot : z ∉ jordanRegion C := by rwa [← jordanRegion_compl] at hzO
      exact (hznot (interior_subset hzI)).elim
    · exact hxI
  · exact hsep.isOpen_inside.subset_interior_iff.mpr subset_union_right

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_crossing_empty_bigon.inside_subset_inside_of_curve_subset, obligation o154, Submission/Obl/hs_surface_crossing_empty_bigon/RegionNesting.lean:48-52, lib 73afa41051ce.
theorem inside_subset_inside_of_curve_subset {C D : Set Plane}
    (hC : IsJordanCurve C) (hD : IsJordanCurve D) (hDC : D ⊆ jordanRegion C) :
    inside D ⊆ inside C := by
  rw [← interior_jordanRegion hC, ← interior_jordanRegion hD]
  exact interior_mono (jordanRegion_mono hC hDC)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_crossing_empty_bigon.jordanRegion_inter_curve_subset, obligation o154, Submission/Obl/hs_surface_crossing_empty_bigon/RegionNesting.lean:54-60, lib 73afa41051ce.
/-- A subdisk can meet the original boundary only along its own boundary. -/
theorem jordanRegion_inter_curve_subset {C D : Set Plane}
    (hC : IsJordanCurve C) (hD : IsJordanCurve D) (hDC : D ⊆ jordanRegion C) :
    jordanRegion D ∩ C ⊆ D := by
  rintro x ⟨hxD | hxI, hxC⟩
  · exact hxD
  · exact ((inside_subset_inside_of_curve_subset hC hD hDC hxI).1 hxC).elim

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_surface_crossing_empty_bigon
end
end
