import Mathlib
import Submission.Lib.TetrahedronDegree
import Submission.Lib.TetrahedronIntegral
import Submission.Obl.Configuration__poweredAngularComparison.PairStokes
import Submission.Obl.Configuration__poweredAngularComparison.GraphSides
import Submission.Obl.Configuration__poweredAngularComparison.RadialFaces

/-! A closed interpolation joins the powered angular pullback to the scaled propagator.
Its parameter and singular faces have zero tangential flux in ordered gap coordinates. -/

open Submission.Obl.Configuration__poweredAngularComparison
open Submission.Obl.Configuration__poweredAngularComparison.GapSector

theorem Submission.Configuration.poweredAngularComparison : ∀ (p : Submission.Lib.TetrahedronIntegral.SmoothLoop) (G : Submission.Lib.TetrahedronDegree.DirectionMap p) (w : Submission.Lib.TetrahedronIntegral.Propagator p), (G.degree : ℝ) ^ 6 * Submission.Lib.TetrahedronIntegral.Propagator.integral w = Submission.Lib.TetrahedronDegree.pullbackIntegral G := by
  intro p G w
  have H := physicalForm_traces G w
  apply comparison_of_ends G w
  refine comparison_of_chart_data (physicalForm G w) _ _ ?_ (physicalForm_start G w)
    (physicalForm_finish G w) (parameter_sides_zero H) ?_
  · intro z _ hb hn
    obtain ⟨hs,hc⟩ := physicalForm_regular G w (z := z) hb hn
    exact ⟨hs.of_le (by simp),hc⟩
  · intro O
    obtain ⟨B,hB⟩ := exists_chart_extension H.toSmoothExterior O
    exact ⟨B,hB,zero_radial_faces H O B hB⟩
