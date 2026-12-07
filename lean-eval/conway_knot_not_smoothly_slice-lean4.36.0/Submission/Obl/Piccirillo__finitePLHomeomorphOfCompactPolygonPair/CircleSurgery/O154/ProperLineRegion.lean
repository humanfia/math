import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry

noncomputable section

variable [planeFacts : Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.JordanTheorems]
include planeFacts

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_surface_crossing_empty_bigon
open Set Topology Bornology Schoenflies
open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_crossing_empty_bigon.disjoint_inside_of_unbounded_preconnected, obligation o154, Submission/Obl/hs_surface_crossing_empty_bigon/ProperLineRegion.lean:14-21, lib 73afa41051ce.
/-- An unbounded connected subset of the complement lies outside all bounded
complementary components. -/
theorem disjoint_inside_of_unbounded_preconnected {A C : Set Plane}
    (hA : IsPreconnected A) (hAu : ¬ IsBounded A) (hAC : A ⊆ Cᶜ) :
    Disjoint A (inside C) := by
  apply disjoint_left.mpr
  intro x hx hi
  exact hAu (hi.2.subset (hA.subset_connectedComponentIn hx hAC))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_surface_crossing_empty_bigon
end
end
