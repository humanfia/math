-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/CirclePosition/CrosscutRegions.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition.JordanDisk

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition
open Set
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.jordanRegion, obligation o106, Submission/Obl/hs_surface_circle_finite_position/CrosscutRegions.lean:9-10, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Set Schoenflies
/-- A Jordan curve together with its bounded complementary component. -/
def jordanRegion (C : Set Plane) : Set Plane := C ∪ inside C

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.image_jordanRegion, obligation o106, Submission/Obl/hs_surface_circle_finite_position/CrosscutRegions.lean:23-25, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Set Schoenflies
theorem image_jordanRegion (F : Plane ≃ₜ Plane) (C : Set Plane) :
    F '' jordanRegion C = jordanRegion (F '' C) := by
  rw [jordanRegion, image_union, image_inside, jordanRegion]

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition

