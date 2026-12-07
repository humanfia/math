-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/ScalarPullback.lean, DifferentialGeometry/Geometry/Curvature/OpenEmbeddingPullback.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.Metric.Scaling
import Submission.DG.Geometry.Metric.Convergence.Naturality.PullbackCross
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import Submission.DG.Geometry.Metric.OpenEmbeddingPullback

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/ScalarPullback.lean ======
section


noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [BoundarylessManifold J N]

theorem metricScalarAt_pullback_scaleMetricCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (c : ℝ) (hc : 0 < c) (x : M) :
    metricScalarAt (Diffeomorph.pullbackMetricCross (scaleMetric c hc g) Φ) x =
      metricScalarAt g (Φ x) / c := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let e := Φ.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0) x
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := e.toLinearEquiv.finrank_eq
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  rw [metricScalar_cross, metricScalarAt_scaleMetric, div_eq_mul_inv, mul_comm]

theorem metricScalarAt_pullback_scaleMetric_restrictOpenCross [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric J N) (V : TopologicalSpace.Opens N)
    (Φ : M ≃ₘ⟮I, J⟯ V) (c : ℝ) (hc : 0 < c) (x : M) :
    metricScalarAt
        (Diffeomorph.pullbackMetricCross (scaleMetric c hc (g.restrictOpen V)) Φ) x =
      metricScalarAt g (Φ x : N) / c := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hrange : Set.range Φ = Set.univ := Φ.surjective.range_eq
  let : SigmaCompactSpace V := isSigmaCompact_univ_iff.mp
    (hrange ▸ isSigmaCompact_range Φ.continuous)
  rw [metricScalarAt_pullback_scaleMetricCross, metricScalarAt_restrictOpen]

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/ScalarPullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/OpenEmbeddingPullback.lean ======
section


set_option autoImplicit false
noncomputable section
open Function DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [BoundarylessManifold J N]

theorem metricScalarAt_pullbackMetricOfInjectiveLocalDiffeomorph_scale
    (g : SmoothRiemannianMetric J N) (f : M → N)
    (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Injective f)
    (c : ℝ) (hc : 0 < c) (x : M) :
    metricScalarAt (pullbackMetricOfInjectiveLocalDiffeomorph (scaleMetric c hc g) f hf hinj) x =
      metricScalarAt g (f x) / c := by
  rw [pullbackMetricOfInjectiveLocalDiffeomorph_scale_eq_chart g f hf hinj c hc
    hf.image (diffeomorphOntoImage f hf hinj) (diffeomorphOntoImage_apply f hf hinj)]
  rw [metricScalarAt_pullback_scaleMetric_restrictOpenCross, diffeomorphOntoImage_apply]

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/OpenEmbeddingPullback.lean ======
