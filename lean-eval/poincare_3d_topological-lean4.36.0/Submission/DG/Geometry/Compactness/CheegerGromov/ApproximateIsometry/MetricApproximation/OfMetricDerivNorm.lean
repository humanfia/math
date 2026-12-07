-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/OfMetricDerivNorm.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Defs
import Submission.DG.Geometry.Metric.Convergence.Metric.TensorError

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N]

noncomputable def MapMetricApproximationOn.ofMetricDerivNorm
    {K : Set M} {eps : ℝ} {p : ℕ} {F : M → N}
    (G g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (heps : 0 < eps) (heps1 : eps < 1)
    (hsmooth : ContMDiffOn I I (∞ : WithTop ℕ∞) F K)
    (happly : ∀ x ∈ K, ∀ v : Fin 2 → TangentSpace I x,
      Tensor0SBundle.metricTensorField (I := I) G x v =
        h.inner (F x)
          (mfderiv I I F x (v 0)) (mfderiv I I F x (v 1)))
    (hderiv : ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
      metricDerivNorm (I := I) a G g g x ≤ eps) :
    MapMetricApproximationOn (I := I) K eps p F g h where
  eps_pos := heps
  eps_lt_one := heps1
  smoothOn := hsmooth
  pullback := Tensor0SBundle.metricTensorField (I := I) G
  pullback_apply := happly
  c0_small := by
    intro x hx
    rw [metricTensorErrorNorm_eq_metricDerivNorm_zero (I := I) G g x]
    exact hderiv 0 (Nat.zero_le p) x hx
  cov_deriv_small := by
    intro a ha hap x hx
    rw [tensor02CovDerivNormWith_metricTensorField_eq_metricDerivNorm
      (I := I) G g a ha x]
    exact hderiv a hap x hx

end CheegerGromovCompactness
end DifferentialGeometry
