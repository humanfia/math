-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Normed/Matrix/CovectorBilinear.lean, DifferentialGeometry/Geometry/Operator/Gradient/QuadraticForm.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Submission.DG.Geometry.Operator.Gradient.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Normed/Matrix/CovectorBilinear.lean ======
section


open scoped BigOperators Matrix.Norms.Elementwise

noncomputable section

namespace Matrix

variable {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private local instance covectorNormedAddCommGroup : NormedAddCommGroup (E →L[𝕜] 𝕜) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance covectorNormedSpace : NormedSpace 𝕜 (E →L[𝕜] 𝕜) :=
  ContinuousLinearMap.toNormedSpace

private local instance covectorDualNormedAddCommGroup : NormedAddCommGroup ((E →L[𝕜] 𝕜) →L[𝕜] 𝕜) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance covectorDualNormedSpace : NormedSpace 𝕜 ((E →L[𝕜] 𝕜) →L[𝕜] 𝕜) :=
  ContinuousLinearMap.toNormedSpace

private local instance covectorBilinearNormedAddCommGroup : NormedAddCommGroup ((E →L[𝕜] 𝕜) →L[𝕜] (E →L[𝕜] 𝕜) →L[𝕜] 𝕜) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance covectorBilinearNormedSpace : NormedSpace 𝕜 ((E →L[𝕜] 𝕜) →L[𝕜] (E →L[𝕜] 𝕜) →L[𝕜] 𝕜) :=
  ContinuousLinearMap.toNormedSpace

private def covectorBilinEntry (b : ι → E) (i j : ι) :
    Matrix ι ι 𝕜 →L[𝕜] (E →L[𝕜] 𝕜) →L[𝕜] (E →L[𝕜] 𝕜) →L[𝕜] 𝕜 :=
  ((ContinuousLinearMap.proj j : (ι → 𝕜) →L[𝕜] 𝕜).comp
    (ContinuousLinearMap.proj i : Matrix ι ι 𝕜 →L[𝕜] (ι → 𝕜))).smulRight
      ((ContinuousLinearMap.apply 𝕜 𝕜 (b j)).smulRight
        (ContinuousLinearMap.apply 𝕜 𝕜 (b i)))

def covectorBilin (b : ι → E) :
    Matrix ι ι 𝕜 →L[𝕜] (E →L[𝕜] 𝕜) →L[𝕜] (E →L[𝕜] 𝕜) →L[𝕜] 𝕜 :=
  ∑ i, ∑ j, covectorBilinEntry b i j

@[simp] theorem covectorBilin_apply (b : ι → E) (A : Matrix ι ι 𝕜)
    (u v : E →L[𝕜] 𝕜) :
    covectorBilin b A u v = ∑ i, ∑ j, A i j * u (b j) * v (b i) := by
  unfold covectorBilin
  rw [_root_.sum_apply, _root_.sum_apply, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [_root_.sum_apply, _root_.sum_apply, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  change A i j * (u (b j) * v (b i)) = _
  exact (mul_assoc _ _ _).symm

end Matrix
end
end
-- ====== end DifferentialGeometry/Analysis/Normed/Matrix/CovectorBilinear.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Gradient/QuadraticForm.lean ======
section


noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Elementwise

namespace DifferentialGeometry.Geometry.Operator

open Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance covectorNormedAddCommGroup : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance covectorNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private local instance covectorDualNormedAddCommGroup : NormedAddCommGroup ((E →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance covectorDualNormedSpace : NormedSpace ℝ ((E →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private local instance covectorBilinearNormedAddCommGroup : NormedAddCommGroup ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance covectorBilinearNormedSpace : NormedSpace ℝ ((E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

def chartGradientBilin (g : SmoothRiemannianMetric I M) (alpha x : M) :
    (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  Matrix.covectorBilin (chartModelBasis E) (chartInvGramMatrix g alpha x)

theorem chartGradientBilin_apply (g : SmoothRiemannianMetric I M)
    (alpha x : M) (u v : E →L[ℝ] ℝ) :
    chartGradientBilin g alpha x u v =
      ∑ i, ∑ j, chartInvGramMatrix g alpha x i j *
        u (chartModelBasis E j) * v (chartModelBasis E i) :=
  Matrix.covectorBilin_apply _ _ _ _

theorem grad_norm_sq_eq_chartGradientBilin [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (alpha : M) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hx : x ∈ (chartAt H alpha).source) :
    g.inner x (gradFun g f x) (gradFun g f x) =
      chartGradientBilin g alpha x
        (fderiv ℝ (scalarOnE (I := I) alpha f) (extChartAt I alpha x))
        (fderiv ℝ (scalarOnE (I := I) alpha f) (extChartAt I alpha x)) := by
  rw [chartGradientBilin_apply, grad_norm_sq_chart g alpha hf hx]
  rfl

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Gradient/QuadraticForm.lean ======
