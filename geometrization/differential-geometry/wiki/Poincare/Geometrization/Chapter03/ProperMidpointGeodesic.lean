module

public import Poincare.Geometrization.Chapter03.ApproximateMidpointCriterion

@[expose] public section

/-!
# GC blueprint, Chapter 3: proper approximate-midpoint spaces are geodesic

This file formalizes MC23.  Properness supplies completeness, MC22 turns the
approximate-midpoint hypothesis into the length-space property, and metric
Hopf--Rinow supplies a constant-speed minimizing geodesic.
-/

namespace Poincare.Geometrization.Chapter03

noncomputable section

/-- **MC23, proper midpoint limits are geodesic.**

A proper metric space admitting arbitrarily accurate approximate midpoints is
a geodesic space in the blueprint's constant-speed sense. -/
theorem proper_approximate_midpoint_geodesic
    (Y : Type*) [MetricSpace Y] [ProperSpace Y]
    (hY : HasApproximateMidpoints Y) : IsMetricGeodesicSpace Y := by
  exact proper_lengthSpace_geodesic
    (isMetricLengthSpace_of_complete_of_approximate_midpoints Y hY)

/-- The path-level form of MC23, exposing the endpoint conditions and the
printed distance identity. -/
theorem exists_constantSpeedMinimizing_of_proper_of_approximateMidpoints
    (Y : Type*) [MetricSpace Y] [ProperSpace Y]
    (hY : HasApproximateMidpoints Y) (a b : Y) :
    ∃ γ : Curve 0 1 Y,
      Continuous γ ∧ γ.Joins a b ∧
        ∀ s t, dist (γ s) (γ t) = |(s : ℝ) - (t : ℝ)| * dist a b := by
  simpa only [IsConstantSpeedMinimizing] using
    proper_approximate_midpoint_geodesic Y hY a b

end

end Poincare.Geometrization.Chapter03
