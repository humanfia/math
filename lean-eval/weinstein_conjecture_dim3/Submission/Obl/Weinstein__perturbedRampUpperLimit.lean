import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FloerContinuationData
import Submission.Lib.FramedFloerTransport
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__perturbedRampUpperLimit.NormalizeSequence
import Submission.Obl.Weinstein__perturbedRampUpperLimit.PhysicalLimit
set_option linter.unusedVariables false

/-!
# `Submission.Weinstein.perturbedRampUpperLimit`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Weinstein__perturbedRampUpperLimit`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Weinstein__perturbedRampUpperLimit/`
belong to this obligation.
-/

theorem Submission.Weinstein.perturbedRampUpperLimit : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∀ h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _, ∀ (p q : ℝ) (ρ : ℝ → ℝ), 1 < p → 1 < q → Submission.Lib.FloerContinuationData.UnitRamp p q ρ → ∀ K η : ℝ, 0 ≤ K → 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ Submission.Lib.FloerContinuationData.approximateGains g h ρ K δ, ∃ w ∈ Submission.Lib.FramedFloerTransport.rampGains g h p q, v ≤ w + η := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g _ h p q ρ _ _ hρ K η hK hη
  exact Submission.Obl.Weinstein__perturbedRampUpperLimit.upper_limit_of_compact g h ρ K hρ
    (Submission.Obl.Weinstein__perturbedRampUpperLimit.normalize_sequence g h hρ.1.continuous hK)
    (Submission.Obl.Weinstein__perturbedRampUpperLimit.compact_limit g h hρ K) hη
