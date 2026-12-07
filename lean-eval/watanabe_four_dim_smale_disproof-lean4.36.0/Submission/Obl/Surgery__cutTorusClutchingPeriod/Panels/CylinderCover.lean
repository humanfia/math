import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderCover
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.FiniteFlux

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, CylinderCover.lean. -/

/-!
# Finite cylinder charts in the original configuration coordinates

Positive gap charts cover configurations with distinct vertices, including
when two projected gaps have the same length. Only the three physical
parameter faces are excluded by the open coordinate boxes.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open CylinderSector Set Function Filter Topology
open scoped ContDiff

noncomputable section

export Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
  (cylinderSpace cylinderPack cylinderPack_time cylinderSpace_pack cylinderPack_eta
   smooth_cylinderSpace smooth_cylinderPack cylinderRatioSlots coordinateSector_ratios
   cylinderChart smooth_cylinderChart cylinderChart_inj cylinderEdge smooth_cylinderEdge
   cylinderEdge_chart cylinderLower cylinderUpper cylinderLower_slot cylinderUpper_slot
   coordinateSector_valid openSquare openCylinder closed_base_of_open openBox_positive
   cylinderChart_open exists_chart_box_bound bounded_cylinder_cover cylinderScale cylinderScale_chart)

abbrev coordinateSector (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) :
    CylinderSector (Coord 19) :=
  Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.coordinateSector t π ρ

theorem cutoff_error_bounded_chart_of_traces {A : ThreeForm (ℝ × PolarChart)} (hA : FiniteSectorConditions A) (t : ℝ) (π : Equiv.Perm (Fin 4))
    (ρ : Equiv.Perm (Fin 3)) {D : ℝ} (hD : 0 < D) (χ : ℕ → Coord 19 → ℝ)
    (hχ : ∀ m x, x ∈ openCylinder → DifferentiableAt ℝ (χ m) x)
    (hcut : ∀ m x, x ∈ openCylinder → χ m x = ∏ k, Real.smoothTransition (m + Real.log (cylinderScale k x))) :
    Tendsto (integralCutoffError (n := 18) (cylinderChart t π ρ '' openBox (cylinderLower D) (cylinderUpper D))
      (cylinderGraphForm A cylinderEdge) χ) atTop (𝓝 0) := by
  refine (coordinateSector t π ρ).bounded_cutoff_error_of_traces hA cylinderRatioSlots (coordinateSector_ratios t π ρ)
    (cylinderLower_slot D) (fun k ↦ by simpa only [cylinderUpper_slot] using hD)
    (fun _ hx ↦ coordinateSector_valid t π ρ hx) (cylinderChart t π ρ)
    (fun _ _ ↦ (smooth_cylinderChart t π ρ).contDiffAt)
    ((cylinderChart_inj t π ρ).mono (fun _ hx ↦ openBox_positive (cylinderLower_slot D) hx))
    cylinderEdge (fun e _ ↦ (smooth_cylinderEdge e).contDiffAt) (cylinderEdge_chart t π ρ)
    χ (fun m _ hx ↦ hχ m _ (cylinderChart_open hx)) ?_
  intro m x hx
  simpa only [cylinderScale_chart] using hcut m _ (cylinderChart_open (t := t) (π := π) (ρ := ρ) hx)

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
