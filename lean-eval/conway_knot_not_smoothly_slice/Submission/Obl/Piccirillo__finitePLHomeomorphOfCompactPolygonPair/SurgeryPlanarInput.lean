import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.JordanSchoenflies
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Annular.CirclePosition.JordanDisk

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves

/-- The accepted planar separation and extension theorems give the five geometric
inputs to an interior circle surgery. -/
theorem circle_surgery_jordan_theorems : JordanTheorems where
  separates {C} jordan := by
    have h := Planar.Schoenflies.forall_isSeparating_of_isJordanCurve C jordan
    exact ⟨h.isConnected_inside,h.isConnected_outside,h.isOpen_inside,h.isOpen_outside,
      h.frontier_inside,h.frontier_outside,h.not_isBounded_outside⟩
  extend := Planar.Schoenflies.jordan_schoenflies_of_homeomorph
  inside_image := Annular.CirclePosition.image_inside
  unit_jordan := Annular.CirclePosition.isJordanCurve_sphere
  unit_inside := Annular.CirclePosition.inside_sphere

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
