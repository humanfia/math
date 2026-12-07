import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.MovingEndFaces
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PhysicalStokes

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, MovingComparison.lean. -/

/-! # Invariance of the tetrahedron integral under a change of exterior positions -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes
open CylinderSector Filter Topology MeasureTheory

noncomputable section

theorem positioned_cutoff_error_tendsto_zero {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}
    (hA : LocalAngularTraces p A K) (hc : PairFormClosed A) {V : ExteriorPosition} {r : ℝ} (hr : 1 < r)
    (he : V.Exterior A K r) {χ : ℕ → Coord 19 → ℝ} (hχ : CylinderCutoffSpec χ) :
    Tendsto (integralCutoffError (n := 18) openCylinder (cylinderGraphForm A cylinderEdge) χ) atTop (𝓝 0) := by
  obtain ⟨R,hrR,hbound⟩ := V.exists_bound r
  have he' := he.mono hrR
  have hends : HasEscapeExtensions (fixedFamily p) A R := fun s _ _ af ↦
    ⟨s.positionedEscapeExtension af hA (hr.trans_le hrR) he' (fun hx hg i ↦ s.positioned_residual_ne af hbound hx hg i)⟩
  exact cutoff_error_of_cover hA.smooth hc hχ (errorSupportCover_of_sectors (finiteSectorConditions_of_local hA hc)
    hends (positionedGraph_zero_two_outside he') hχ)

theorem integral_ends_equal_of_positions {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}
    (hA : LocalAngularTraces p A K) (hc : PairFormClosed A) {V : ExteriorPosition} {r : ℝ} (hr : 1 < r)
    (he : V.Exterior A K r) {B C : ThreeForm PolarChart} (h₀ : EndTrace A 0 B) (h₁ : EndTrace A 1 C)
    (hIB : IntegrableOn (density B) configurations) (hIC : IntegrableOn (density C) configurations) :
    (∫ z in configurations, density C z) = ∫ z in configurations, density B z :=
  integral_ends_equal_of_cutoff_error hA.smooth hc (GraphSideFlux.zeroSides_of_local hA)
    (positioned_cutoff_error_tendsto_zero hA hc hr he physicalWeight_spec) h₀ h₁ hIB hIC

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
