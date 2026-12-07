import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.SectionalProfile
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
import Submission.Obl.SphereFlow__Geodesic__myers_length_bound

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open scoped Manifold ContDiff

/-- Choose a positive pinching parameter satisfying all the dimension-dependent smallness bounds. -/
theorem exists_pinching_parameter (n : ℕ) (hn : 3 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ 10 * (n : ℝ) ^ 6 * ε < 1 ∧ ε ≤ 1 / 4 ∧
      4 * (n : ℝ) ^ 2 * ε ≤ (n : ℝ) - 1 := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  let ε := min (1 / (20 * (n : ℝ) ^ 6)) (min (1 / 4) (((n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have h₁ : ε ≤ 1 / (20 * (n : ℝ) ^ 6) := min_le_left _ _
  have h₂ : ε ≤ min (1 / 4) (((n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) := min_le_right _ _
  have h₃ := (le_div_iff₀ (show 0 < 20 * (n : ℝ) ^ 6 by positivity)).mp h₁
  have h₄ := (le_div_iff₀ (show 0 < 4 * (n : ℝ) ^ 2 by positivity)).mp
    (h₂.trans (min_le_right _ _))
  exact ⟨ε, hε, by nlinarith only [h₃], h₂.trans (min_le_left _ _), by nlinarith only [h₄]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The minimizing-curve interface, discharged by the accepted existence theorem. -/
theorem minimizing_curve_available : GeodesicInterfaces.MinimizingCurveExists I M := by
  intro h hh x y hxy
  exact Submission.SphereFlow.Geodesic.minimizing_curve_exists h hh x y hxy

/-- The length-comparison interface, discharged by the accepted Myers theorem. -/
theorem myers_length_available : GeodesicInterfaces.MyersLengthBound I M := by
  intro hn h A hh htor hmet k L γ hk hL hγ hunit hmin hK
  exact Submission.SphereFlow.Geodesic.myers_length_bound hn h A hh htor hmet k L γ hk hL hγ hunit hmin hK

/-- The complete geometric extinction profile with all comparison hypotheses discharged. -/
theorem profile_of_power_pinching
    (hn : 3 ≤ Module.finrank ℝ E) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (hsmall : 4 * (Module.finrank ℝ E : ℝ) ^ 2 * ε ≤ (Module.finrank ℝ E : ℝ) - 1) :
    ProfileOfPowerPinching (I := I) (M := M) ε :=
  profile_of_power_pinching_of_geodesics minimizing_curve_available myers_length_available hn hε hε1 hsmall

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
