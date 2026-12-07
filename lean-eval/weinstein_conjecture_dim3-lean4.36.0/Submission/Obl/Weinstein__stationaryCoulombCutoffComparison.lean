import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.CoulombTrialData
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.OrbitComparison
set_option linter.unusedVariables false

/-!
# `Submission.Weinstein.stationaryCoulombCutoffComparison`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Weinstein__stationaryCoulombCutoffComparison/`
belong to this obligation.
-/

theorem Submission.Weinstein.stationaryCoulombCutoffComparison : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∀ (h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (r S τ : ℝ), 1 ≤ r → 0 ≤ S → 0 < τ → ∃ (η : ℝ) (N : ℝ → ℕ), 0 < η ∧ ∀ (R δ : ℝ) (k : ℕ), 0 ≤ R → 0 < δ → δ ≤ η → N R ≤ k → ∀ (u : Submission.Lib.FramedMonopole.Configuration I M) (z : ℤ), Submission.Lib.CoulombTrialData.StationaryTrial g h r S R δ k u z → Submission.Lib.CoulombTrialData.StationaryComparison g h r τ u z := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g contact h r S τ hr hS hτ
  have pos : 0 < r := zero_lt_one.trans_le hr
  exact Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.comparison_of_orbit g h pos hτ
    (Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.orbit_comparison g h pos)
