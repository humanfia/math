import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FloerStationaryApproximation
import Submission.Lib.FramedFloerTransport
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.Concentration

set_option linter.unusedVariables false

/-! # Concentration of stationary actions at a regular fiber -/

theorem Submission.Weinstein.stationaryWindowActionConcentration : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∀ h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _, ∀ (r : ℝ) (d e : ℤ), 1 < r → (e = 1 ∨ e = -1) → Submission.Lib.FramedFloerTransport.ReducibleMargin g h r e (e * d) → (∀ w : Submission.Lib.FramedMonopole.Configuration I M, Submission.Lib.FramedMonopole.Solves g h r w → w.spinor ≠ 0 → Submission.Lib.FramedMonopole.inGap g r w 1 0) → ∀ K η : ℝ, 0 ≤ K → 0 < η → ∃ δ : ℝ, 0 < δ ∧ Submission.Lib.FloerStationaryApproximation.approximateValues g h r d K δ ⊆ Metric.thickening η (Submission.Lib.FramedFloerTransport.criticalValues g h r d) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g ha h r d e hr he hm hreg K η hK hη
  exact Submission.Obl.Weinstein__stationaryWindowActionConcentration.concentration g h
    (zero_lt_one.trans hr) he hm hreg hη
