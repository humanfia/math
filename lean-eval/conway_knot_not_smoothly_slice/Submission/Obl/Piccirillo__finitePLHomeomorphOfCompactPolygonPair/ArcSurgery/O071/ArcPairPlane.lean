
import LeanPool.Schoenflies.Curve
import Mathlib
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.CrosscutCells
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.ModelCurve
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.ArcPair
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.Schoenflies

noncomputable section


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
open Set
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.exists_planeHomeomorph_arcPair, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/ArcPairPlane.lean:9-25, lib 73afa41051ce.
/-- The plane extension matches both arc parametrizations exactly. -/
theorem exists_planeHomeomorph_arcPair
    (a b a' b' : C(unitInterval, Plane))
    (ha : Function.Injective a) (hb : Function.Injective b)
    (ha' : Function.Injective a') (hb' : Function.Injective b')
    (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h0' : a' 0 = b' 0) (h1' : a' 1 = b' 1)
    (hcross : ∀ r s, a r = b s → r = 0 ∨ r = 1)
    (hcross' : ∀ r s, a' r = b' s → r = 0 ∨ r = 1) :
    ∃ F : Plane ≃ₜ Plane, (∀ r, F (a r) = a' r) ∧ (∀ r, F (b r) = b' r) := by
  obtain ⟨e, hea, heb⟩ := exists_homeomorph_arcPair a b a' b'
    ha hb ha' hb' h0 h1 h0' h1' hcross hcross'
  obtain ⟨F, hF⟩ := jordan_schoenflies_of_homeomorph
    (isJordanCurve_arcPair a b ha hb h0 h1 hcross)
    (isJordanCurve_arcPair a' b' ha' hb' h0' h1' hcross') e
  exact ⟨F, fun r => (hF ⟨a r, Or.inl (mem_range_self r)⟩).trans (hea r),
    fun r => (hF ⟨b r, Or.inr (mem_range_self r)⟩).trans (heb r)⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
end

end
