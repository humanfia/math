-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/CirclePosition/Schoenflies.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanSchoenflies

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

section
namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.jordan_schoenflies_of_homeomorph, obligation o106, Submission/Obl/hs_surface_circle_finite_position/Schoenflies.lean:34-40, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     public import LeanPool.Schoenflies.CrosscutCells
--     public import LeanPool.Schoenflies.GeneralCrosscut
--     `LeanPool.Schoenflies` (Álvaro Begué), whose modules are copied module-privately under `SF/`
--     (see the comment at the top of each copied file for why).
--   where it stands there: section | namespace Submission.Obl.hs_surface_circle_finite_position
/-- The Jordan–Schoenflies theorem (lean-pool `Schoenflies.jordan_schoenflies_of_homeomorph`):
every homeomorphism between two Jordan curves in the plane extends to a self-homeomorphism of the
plane. -/
theorem jordan_schoenflies_of_homeomorph {C C' : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : _root_.Schoenflies.IsJordanCurve C) (hC' : _root_.Schoenflies.IsJordanCurve C') (e : C ≃ₜ C') :
    ∃ F : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2), ∀ z : C, F z = e z :=
  _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies.jordan_schoenflies_of_homeomorph hC hC' e

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition
end

