-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/CoverIntegration.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.Background

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.CoverIntegration

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices Submission.Lib.FramedMonopole
open MeasureTheory Set
open scoped ENNReal NNReal Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

variable [CompactSpace M]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
theorem chart_integrable (i : Fin c.size) {W : M → ℝ} (hW : Continuous W) :
    IntegrableOn (fun p => W (c.chart i p)) unitBall := by
  have hcont := hW.continuousOn.comp ((c.chart i).continuousOn.mono
    (fun p (hp : p ∈ Metric.closedBall (0:BoxSpace) 2) => (c.smooth i p hp).1)) (mapsTo_univ _ _)
  exact (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.CoverIntegration
