-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/L2/Pairing/Defs.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.Analysis.Integration.Measure.Riemannian.Properties
import Submission.DG.Analysis.Integration.L2.Basic
import Submission.DG.Geometry.Metric.PointwiseInner.Algebra
import Submission.DG.Geometry.Metric.PointwiseInner.DualMetric
import Submission.DG.Tensor.RSTensor.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Real.Sqrt

set_option maxSynthPendingDepth 3


open DifferentialGeometry.TensorMetric (tensorInnerPointwise tensorInnerPointwise_zero_left)


noncomputable section

open Manifold MeasureTheory Set Filter Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix

namespace DifferentialGeometry
namespace Integral
namespace L2

open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def tensorL2Inner
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S T : M → TensorRSModel r s ℝ E) : ℝ :=
  ∫ x, tensorInnerPointwise (I := I) (M := M) g r s x (S x) (T x)
    ∂(riemannianVolumeMeasure (I := I) (M := M) g)

def MemL2
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : M → TensorRSModel r s ℝ E) : Prop :=
  MeasureTheory.Integrable
    (fun x => tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x))
    (riemannianVolumeMeasure (I := I) (M := M) g)


lemma MemL2.integrable_inner_self
    [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    {S : M → TensorRSModel r s ℝ E} (hS : MemL2 (I := I) (M := M) g r s S) :
    MeasureTheory.Integrable
      (fun x => tensorInnerPointwise (I := I) (M := M) g r s x (S x) (S x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := hS


theorem MemL2.zero
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    MemL2 (I := I) (M := M) g r s (fun _ : M => (0 : TensorRSModel r s ℝ E)) := by
  unfold MemL2
  have hzero :
      (fun x : M => tensorInnerPointwise (I := I) (M := M) g r s x
          ((fun _ : M => (0 : TensorRSModel r s ℝ E)) x)
          ((fun _ : M => (0 : TensorRSModel r s ℝ E)) x))
        = (fun _ : M => (0 : ℝ)) := by
    funext x
    exact tensorInnerPointwise_zero_left (I := I) (M := M) g r s x 0
  rw [hzero]
  exact MeasureTheory.integrable_zero M ℝ
    (riemannianVolumeMeasure (I := I) (M := M) g)

noncomputable def tensorL2Norm
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : M → TensorRSModel r s ℝ E) : ℝ :=
  Real.sqrt (tensorL2Inner (I := I) (M := M) g r s S S)


lemma tensorL2Norm_def
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : M → TensorRSModel r s ℝ E) :
    tensorL2Norm (I := I) (M := M) g r s S =
      Real.sqrt (tensorL2Inner (I := I) (M := M) g r s S S) := rfl


theorem tensorL2Norm_nonneg
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : M → TensorRSModel r s ℝ E) :
    0 ≤ tensorL2Norm (I := I) (M := M) g r s S :=
  Real.sqrt_nonneg _

end L2
end Integral
end DifferentialGeometry

end
