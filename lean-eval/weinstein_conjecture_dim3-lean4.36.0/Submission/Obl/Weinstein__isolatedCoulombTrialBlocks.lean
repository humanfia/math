import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.CoulombTrialData
import Submission.Lib.FiniteMorseApproximation
import Submission.Lib.FloerContinuationData
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CompleteMarkedFamily

set_option linter.unusedVariables false

/-!
# `Submission.Weinstein.isolatedCoulombTrialBlocks`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Weinstein__isolatedCoulombTrialBlocks/`
belong to this obligation.
-/

theorem Submission.Weinstein.isolatedCoulombTrialBlocks : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∃ ε : ℝ, 0 < ε ∧ ∀ h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _, Submission.Lib.FramedMonopole.Frame.Small g.frame h ε → ∀ F : Finset ℚ, (∀ q ∈ F, 1 < (q : ℝ)) → ∃ (S H₀ C : ℝ) (ρ : ↥F → ↥F → ℝ → ℝ), 0 ≤ S ∧ 0 ≤ H₀ ∧ 1 ≤ C ∧ (∀ p q : ↥F, Submission.Lib.FloerContinuationData.UnitRamp (p.val : ℝ) (q.val : ℝ) (ρ p q)) ∧ ∀ (L V δ : ℝ) (N : ℝ → ℕ), 0 < L → 0 < V → 0 < δ → δ ≤ 1 → ∃ (R : ℝ) (k : ℕ) (P : Submission.Lib.FiniteMorseApproximation.Family ↥F), 0 ≤ R ∧ N R ≤ k ∧ P.Isolated L C ∧ Submission.Lib.CoulombTrialData.BlockObservations g h ρ P L V H₀ C S R δ k := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g _
  refine ⟨1,zero_lt_one,?_⟩
  intro h _ F samples
  exact Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.CoulombMetric.complete_marked_family
    g h (F := F) (fun q => (samples q.val q.property).le)
