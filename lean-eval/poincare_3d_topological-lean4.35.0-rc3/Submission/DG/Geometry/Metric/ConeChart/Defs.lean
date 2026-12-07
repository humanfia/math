-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/ConeChart/Defs.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Metric.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

set_option maxSynthPendingDepth 3


set_option autoImplicit false
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian

universe u uE uH v
section Chart
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

structure ConeChart (m : ℕ) (g : SmoothRiemannianMetric I M) (U : Set M) where
  surface : Type v
  [topology : TopologicalSpace surface]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin m)) surface]
  [smooth : IsManifold (𝓡 m) ∞ surface]
  [t2 : T2Space surface]
  [sigmaCompact : SigmaCompactSpace surface]
  metric : SmoothRiemannianMetric (𝓡 m) surface
  map : PartialDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) I (ℝ × surface) M ∞
  positive_radius : ∀ z ∈ map.source, 0 < z.1
  target_eq : map.target = U
  radial_metric : ∀ z ∈ map.source, ∀ v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 m)) z,
    g.inner (map z) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) I map z v)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) I map z w) =
        v.1 * w.1 + z.1 ^ 2 * metric.inner z.2 v.2 w.2
end Chart

end DifferentialGeometry.Geometry.Riemannian
