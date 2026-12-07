-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/SphereGraph/Schoenflies.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanSchoenflies

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

section
namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.jordan_curve_isSeparating, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Schoenflies.lean:29-32, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Schoenflies.lean.
--     public import LeanPool.Schoenflies.CrosscutCells
--     public import LeanPool.Schoenflies.GeneralCrosscut
--     `LeanPool.Schoenflies` (Álvaro Begué), whose modules are copied module-privately under `SF/`
--     (see the comment at the top of each copied file for why).
--   where it stands there: section | namespace Submission.Obl.hs_sphere_graph_isotopy
/-- The Jordan curve theorem (lean-pool `Schoenflies.forall_isSeparating_of_isJordanCurve`). -/
theorem jordan_curve_isSeparating {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : _root_.Schoenflies.IsJordanCurve C) : _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.IsSeparating C :=
  _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.forall_isSeparating_of_isJordanCurve C hC

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.jordan_schoenflies_of_homeomorph, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Schoenflies.lean:34-40, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Schoenflies.lean.
--     public import LeanPool.Schoenflies.CrosscutCells
--     public import LeanPool.Schoenflies.GeneralCrosscut
--     `LeanPool.Schoenflies` (Álvaro Begué), whose modules are copied module-privately under `SF/`
--     (see the comment at the top of each copied file for why).
--   where it stands there: section | namespace Submission.Obl.hs_sphere_graph_isotopy
/-- The Jordan–Schoenflies theorem (lean-pool `Schoenflies.jordan_schoenflies_of_homeomorph`):
every homeomorphism between two Jordan curves in the plane extends to a self-homeomorphism of the
plane. -/
theorem jordan_schoenflies_of_homeomorph {C C' : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : _root_.Schoenflies.IsJordanCurve C) (hC' : _root_.Schoenflies.IsJordanCurve C') (e : C ≃ₜ C') :
    ∃ F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2), ∀ z : C, F z = e z :=
  _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.jordan_schoenflies_of_homeomorph hC hC' e

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.polygonal_crosscut, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/Schoenflies.lean:42-55, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from same-tree o024/x0049, Submission/Obl/hs_surface_homotopy_to_isotopy/Schoenflies.lean.
--     public import LeanPool.Schoenflies.CrosscutCells
--     public import LeanPool.Schoenflies.GeneralCrosscut
--     `LeanPool.Schoenflies` (Álvaro Begué), whose modules are copied module-privately under `SF/`
--     (see the comment at the top of each copied file for why).
--   where it stands there: section | namespace Submission.Obl.hs_sphere_graph_isotopy
/-- The crosscut theorem for a polygonal crosscut (lean-pool `Schoenflies.general_crosscut'`):
a polygonal arc `P` through the inside of a Jordan curve `C`, with endpoints `p ≠ q` on `C`,
splits the inside into the insides of the two Jordan curves `A₁ ∪ P` and `A₂ ∪ P`, where
`A₁, A₂` are the two arcs of `C` between `p` and `q`. -/
theorem polygonal_crosscut {C P A₁ A₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)}
    (h : _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.IsCrosscut C P p q) (hcut : _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.IsCutPair C p q A₁ A₂) :
    _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.inside C \ P = _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.inside (A₁ ∪ P) ∪ _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.inside (A₂ ∪ P) ∧
      Disjoint (_root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.inside (A₁ ∪ P)) (_root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.inside (A₂ ∪ P)) ∧
      closure (_root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.inside (A₁ ∪ P)) ∩ C = A₁ ∧
      closure (_root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.inside (A₂ ∪ P)) ∩ C = A₂ := by
  obtain ⟨h1, h2, -, -, -, -, -, -, h3, h4⟩ :=
    _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.general_crosscut' _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.forall_isSeparating_of_isJordanCurve h hcut
  exact ⟨h1, h2, h3, h4⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
end

