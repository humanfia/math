import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.BackgroundConstruction
import Submission.Obl.Weinstein__framedPrimitivePairing.Stokes
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedVolume

noncomputable section

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__framedPrimitivePairing Submission.Obl.Weinstein__smallCurvaturePrimitive
open Estimates MeasureTheory Set Metric
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The spectral estimates use the measure and Stokes identity of the given frame. -/
theorem background_data : BackgroundData g := by
  let := framed_volume_finite g
  apply backgroundData_of_stokes g this (fun hp hq ↦ framed_stokes g hp hq)
  · simpa only [← box_ball] using c.covers
  · intro i
    rw [show unitBall = Submission.Lib.MonopoleVortices.box from box_ball.symm]
    exact framed_volume_in_chart g i
  · intro i P p hp
    exact pullOne_smoothAt P (c.smooth i p hp).2.1
  · intro i p hp
    obtain ⟨h₁,h₂,h₃⟩ := c.smooth i p (ball_subset_closedBall hp)
    obtain ⟨h,h'⟩ := chart_inverse_derivatives h₁ h₂ h₃
    exact .of_inverse h h'

end Submission.Obl.Weinstein__spinorCouplingGradingDifference
