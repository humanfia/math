import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularEndFaces
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.AngularExteriorGraph

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, AngularLimit.lean. -/

/-!
# Absolute Cartesian cutoff error for the powered angular comparison
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.AngularPairBoundary
open Submission.Lib.CubicalGraphStokes
open CylinderSector Filter Topology

noncomputable section

theorem angular_cutoff_error_tendsto_zero {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}
    (hA : Traces p A K) (hc : PairFormClosed A) {χ : ℕ → Coord 19 → ℝ} (hχ : CylinderCutoffSpec χ) :
    Tendsto (integralCutoffError (n := 18) openCylinder (cylinderGraphForm A cylinderEdge) χ) atTop (𝓝 0) := by
  obtain ⟨R,hR,hext⟩ := hA.exterior
  have hends : HasEscapeExtensions (fixedFamily p) A R := fun s _ _ af ↦ ⟨s.angularEscapeExtension af hA hR hext⟩
  exact cutoff_error_of_cover hA.smooth hc hχ (errorSupportCover_of_sectors (finiteSectorConditions_of_angular hA hc)
    hends (angularGraph_zero_two_outside hext) hχ)

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
