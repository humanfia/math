import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.FramedMonopole
import Submission.Lib.MonopoleCurve
import Submission.Lib.MonopoleProjection
import Submission.Lib.MonopoleSliceCover
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.ProjectionChart

theorem Submission.Weinstein.irreducibleSliceProjectionChart : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (c : Submission.Lib.ContactMonopole.BoxCover I M) (g : Submission.Lib.FramedMonopole.Background a c) (F : Submission.Lib.MonopoleProjection.CurlFamily g), (∀ (z : Submission.Lib.MonopoleSliceCover.Point F) (v : M → Submission.Lib.FramedMonopole.Variation), Submission.Lib.FramedMonopole.Eigen g z.coupling z.config 1 0 v → (∀ t : Submission.Lib.MonopoleProjection.Parameters, (∫ x, ∑ j, (v x).1 j * F.force t x j ∂g.vol) = 0) → v = 0) → ∀ o : Submission.Lib.MonopoleSliceCover.Point F, ∃ ε : ℝ, 0 < ε ∧ ∃ A : Submission.Lib.MonopoleProjection.Chart, ∀ z : Submission.Lib.MonopoleSliceCover.Point F, Submission.Lib.MonopoleSliceCover.Point.InSlice o z ε → ∃ x ∈ A.source, A.parameter x = z.parameter ∧ A.coupling x = z.coupling ∧ (Function.Surjective (fderiv ℝ A.parameter x) → Submission.Lib.MonopoleCurve.ParameterRegular g z.coupling z.config) ∧ (Function.Surjective (fderiv ℝ (fun y => (A.parameter y, A.coupling y)) x) → Submission.Lib.FramedMonopole.inGap g z.coupling z.config 1 0) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a c g F
  exact Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert.irreducible_slice_projection_chart F
