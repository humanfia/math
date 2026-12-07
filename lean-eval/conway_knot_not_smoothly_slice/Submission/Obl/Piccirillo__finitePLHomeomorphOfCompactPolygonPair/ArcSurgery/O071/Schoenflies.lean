import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.JordanSchoenflies
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.PolyArcRealize
import LeanPool.Schoenflies.Curve
import Mathlib
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.CrosscutCells
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.GeneralCrosscut
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.ModelCurve

noncomputable section


section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.jordan_curve_isSeparating, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/Schoenflies.lean:30-33, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     public import LeanPool.Schoenflies.CrosscutCells
--     public import LeanPool.Schoenflies.GeneralCrosscut
--     `LeanPool.Schoenflies` (Álvaro Begué), whose modules are copied module-privately under `SF/`
--     (see the comment at the top of each copied file for why).
/-- The Jordan curve theorem (lean-pool `_root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.forall_isSeparating_of_isJordanCurve`). -/
theorem jordan_curve_isSeparating {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.IsJordanCurve C) : _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.IsSeparating C :=
  _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.forall_isSeparating_of_isJordanCurve C hC

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.jordan_schoenflies_of_homeomorph, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/Schoenflies.lean:35-41, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     public import LeanPool.Schoenflies.CrosscutCells
--     public import LeanPool.Schoenflies.GeneralCrosscut
--     `LeanPool.Schoenflies` (Álvaro Begué), whose modules are copied module-privately under `SF/`
--     (see the comment at the top of each copied file for why).
/-- The Jordan–Schoenflies theorem (lean-pool `_root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.jordan_schoenflies_of_homeomorph`):
every homeomorphism between two Jordan curves in the plane extends to a self-homeomorphism of the
plane. -/
theorem jordan_schoenflies_of_homeomorph {C C' : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.IsJordanCurve C) (hC' : _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.IsJordanCurve C') (e : C ≃ₜ C') :
    ∃ F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2), ∀ z : C, F z = e z :=
  _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.jordan_schoenflies_of_homeomorph hC hC' e

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.polygonal_crosscut, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/Schoenflies.lean:43-56, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     public import LeanPool.Schoenflies.CrosscutCells
--     public import LeanPool.Schoenflies.GeneralCrosscut
--     `LeanPool.Schoenflies` (Álvaro Begué), whose modules are copied module-privately under `SF/`
--     (see the comment at the top of each copied file for why).
/-- The crosscut theorem for a polygonal crosscut (lean-pool `_root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.general_crosscut'`):
a polygonal arc `P` through the inside of a Jordan curve `C`, with endpoints `p ≠ q` on `C`,
splits the inside into the insides of the two Jordan curves `A₁ ∪ P` and `A₂ ∪ P`, where
`A₁, A₂` are the two arcs of `C` between `p` and `q`. -/
theorem polygonal_crosscut {C P A₁ A₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)}
    (h : _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.IsCrosscut C P p q) (hcut : _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.IsCutPair C p q A₁ A₂) :
    _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.inside C \ P = _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.inside (A₁ ∪ P) ∪ _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.inside (A₂ ∪ P) ∧
      Disjoint (_root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.inside (A₁ ∪ P)) (_root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.inside (A₂ ∪ P)) ∧
      closure (_root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.inside (A₁ ∪ P)) ∩ C = A₁ ∧
      closure (_root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.inside (A₂ ∪ P)) ∩ C = A₂ := by
  obtain ⟨h1, h2, -, -, -, -, -, -, h3, h4⟩ :=
    _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.general_crosscut _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.forall_isSeparating_of_isJordanCurve h hcut (_root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies.IsCrosscut.hasArcCollars h)
  exact ⟨h1, h2, h3, h4⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
end
end

end
