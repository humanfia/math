import Submission.Obl.Surgery__cutTorusClutchingPeriod.Cover
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Spoke

/-! The result of attaching the two copies of a cap, in radius and angle
coordinates on the first disk of the sphere. -/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod

open Submission.Lib TetrahedronIntegral TetrahedronTorus NormedSpace
open scoped ContDiff

noncomputable section

def endpointChord (c : Base × E → E) (z : PairChart) := c (z.1,z.2.2) - c (z.1,z.2.1)

/-- The collared frame, angular exterior chart and closed pair form on the
capped radial cylinder. The two radial end prescriptions are tangential. -/
structure RadialCylinder (T : CutTorus) where
  frame : Base × E → E →L[ℝ] E
  smooth_frame : ContDiff ℝ ∞ frame
  periodic_frame : ∀ s x, Function.Periodic (fun t ↦ frame ((s,t),x)) 1
  invertible : ∀ q ∈ square, ∀ x, Function.Bijective (frame (q,x))
  center_frame : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, frame ((0,t),x) = ContinuousLinearMap.id ℝ E
  rim_frame : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, frame ((1,t),x) = fderiv ℝ (T.clutch t) x
  collar : ∃ r < (1:ℝ), ∀ q ∈ square, ∀ x, r < ‖x‖ → frame (q,x) = ContinuousLinearMap.id ℝ E
  coord : Base × E → E
  smooth_coord : ContDiff ℝ ∞ coord
  periodic_coord : ∀ s x, Function.Periodic (fun t ↦ coord ((s,t),x)) 1
  center_coord : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, coord ((0,t),x) = x
  rim_coord : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, coord ((1,t),x) = T.clutch t x
  coord_fixed : ∃ r : ℝ, ∀ q ∈ square, ∀ x, r < ‖x‖ → coord (q,x) = x
  form : ThreeForm PolarChart
  periodic_form : ∀ s x r u, Function.Periodic (fun t ↦ form ((s,t),x,r,u)) 1
  smooth : ∀ z : PolarChart, z.1 ∈ square → 0 ≤ z.2.2.1 → ‖z.2.2.2‖ = 1 → ContDiffAt ℝ ∞ form z
  closed : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 → extDeriv (interior form) z = 0
  symmetric : ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    pull (fun w : PairChart ↦ (w.1,w.2.swap)) (interior form) z = interior form z
  collision : ∀ z : PairChart, z.1 ∈ square → z.2.2 ≠ 0 →
    pull (fun w : PairChart ↦ (w.1,w.2.1,0,normalize w.2.2)) form z =
      pull (fun w : PairChart ↦ frame (w.1,w.2.1) w.2.2) DiskAngular.normalizedAngular z
  exterior : ∃ R > (1:ℝ), ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    R < max ‖z.2.1‖ ‖z.2.2‖ → interior form z = pull (endpointChord coord) DiskAngular.normalizedAngular z
  center : SideTrace form (fun t ↦ (0,t)) Prod.snd
  rim : SideTrace form (fun t ↦ (1,t)) (fun z ↦ T.clutch z.1 z.2)

end
end Submission.Obl.Surgery__cutTorusClutchingPeriod
