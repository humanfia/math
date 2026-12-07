import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FiniteMorseApproximation
import Submission.Lib.FloerContinuationData
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabConclusion
set_option linter.unusedVariables false

/-!
# `Submission.Weinstein.expandingSlabGainApproximation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Weinstein__expandingSlabGainApproximation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Weinstein__expandingSlabGainApproximation/`
belong to this obligation.
-/

theorem Submission.Weinstein.expandingSlabGainApproximation : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∀ (h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (p q : ℝ) (ρ : ℝ → ℝ), Submission.Lib.FloerContinuationData.UnitRamp p q ρ → ∀ K γ τ : ℝ, 0 ≤ K → 0 < γ → 0 < τ → ∀ᶠ n : ℕ in Filter.atTop, ∀ b ∈ Submission.Lib.FiniteMorseApproximation.slabGains g h ρ K n, ∃ w ∈ Submission.Lib.FloerContinuationData.approximateGains g h ρ K γ, b ≤ w + τ := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g _ h p q ρ hρ K γ τ hK hγ hτ
  exact Submission.Obl.Weinstein__expandingSlabGainApproximation.SlabApproximation.upper g h hρ hK hγ hτ
