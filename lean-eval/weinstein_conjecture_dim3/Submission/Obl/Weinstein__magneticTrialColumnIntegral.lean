import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedHeatColumns
import Submission.Lib.FramedMonopole
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace.FrozenTrial

theorem Submission.Weinstein.magneticTrialColumnIntegral : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c) (L : Submission.Lib.FramedHeatColumns.Localization g.frame c) (U B : ℝ), 0 ≤ U → 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (P : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (F : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (s : ℝ), 1 ≤ r → s ∈ Set.Icc (0 : ℝ) 1 → Submission.Lib.ContactMonopole.PrimitiveBound I c P (U * r) → (∀ (x : M) (j : Fin 3), |g.frame.magnetic F x j| ≤ B * r) → |Submission.Lib.FramedHeatColumns.trialTrace g L ⟨fun x => s • P x, P.contMDiff.const_smul_section⟩ ⟨fun x => s • F x, F.contMDiff.const_smul_section⟩ P (r ^ (3 / 5 : ℝ)) - (2 * Real.pi ^ 2)⁻¹ * s * Submission.Lib.FramedMonopole.pairing g P F| ≤ C * r ^ (7 / 5 : ℝ) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a c g L U B hU hB
  exact Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace.magnetic_trial_bound g L U B hU hB
