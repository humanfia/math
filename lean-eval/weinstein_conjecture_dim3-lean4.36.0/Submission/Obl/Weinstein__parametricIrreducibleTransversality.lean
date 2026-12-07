import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedMonopole
import Submission.Lib.MonopoleCurve
import Submission.Obl.Weinstein__parametricIrreducibleTransversality.GlobalAtlas
import Submission.Obl.Weinstein__parametricIrreducibleTransversality.CoulombChart

set_option linter.unusedVariables false

theorem Submission.Weinstein.parametricIrreducibleTransversality : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → ∀ δ : ℝ, 0 < δ → ∃ h : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _, Submission.Lib.FramedMonopole.Frame.Small g.frame h δ ∧ (∀ (r : ℝ) (u : Submission.Lib.FramedMonopole.Configuration I M), 1 < r → Submission.Lib.MonopoleCurve.IrreducibleAt g h r u → Submission.Lib.MonopoleCurve.ParameterRegular g r u) ∧ Filter.Eventually (fun r : ℝ => 1 < r → ∀ u : Submission.Lib.FramedMonopole.Configuration I M, Submission.Lib.MonopoleCurve.IrreducibleAt g h r u → Submission.Lib.FramedMonopole.inGap g r u 1 0) (MeasureTheory.ae MeasureTheory.volume) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da c g _ δ hδ
  refine Submission.Obl.Weinstein__parametricIrreducibleTransversality.GlobalCoulomb.transverse_of_global_charts g ?_ hδ
  exact fun F detect =>
    Submission.Obl.Weinstein__parametricIrreducibleTransversality.LinearSlice.projection_chart F detect
