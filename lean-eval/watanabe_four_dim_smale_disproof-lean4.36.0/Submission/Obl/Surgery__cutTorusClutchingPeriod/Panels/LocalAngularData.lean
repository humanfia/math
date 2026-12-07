import Submission.Lib.AngularPairBoundary
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.ExteriorModel

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, LocalAngularData.lean. -/

/-! # Angular collision and square-side traces -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.AngularPairBoundary
open Set NormedSpace
open scoped ContDiff

noncomputable section

/-- Collision and square-side data for a cylinder whose far-field positions
may move independently of its fixed boundary loop. -/
structure LocalAngularTraces (p : SmoothLoop) (A : ThreeForm (ℝ × PolarChart)) (K : ThreeForm (ℝ × E)) : Prop where
  smooth : PolarFormSmooth A
  smooth_angular : ∀ a ∈ Icc (0 : ℝ) 1, ∀ u : E, ‖u‖ = 1 → ContDiffAt ℝ ∞ K (a,u)
  symmetric : PairFormSymmetric A
  collision : ∀ z : ℝ × PairChart, z.1 ∈ Icc 0 1 → z.2.1 ∈ square → z.2.2.2 ≠ 0 →
    pull (fun y : ℝ × PairChart ↦ (y.1,y.2.1,y.2.2.1,0,normalize y.2.2.2)) A z =
      angular K Prod.fst (fun y ↦ p.frame (y.2.1,y.2.2.1) y.2.2.2) z
  side : ∀ i : Fin 4, Side A K (ExteriorModel.sideCurve i) (ExteriorModel.sideMotion p i)

theorem LocalAngularTraces.ofTraces {p A K} (h : Traces p A K) : LocalAngularTraces p A K where
  smooth := h.smooth
  smooth_angular := h.smooth_angular
  symmetric := h.symmetric
  collision := h.collision
  side i := by
    fin_cases i
    · exact h.bottom
    · exact h.top
    · exact h.left
    · exact h.right

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
