-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Derivative/DivergenceProduct.lean, DifferentialGeometry/Geometry/Operator/Laplacian/ChartAdjoint.lean, DifferentialGeometry/Geometry/Operator/Laplacian/ChartPrincipalPart.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring
import Submission.DG.Geometry.Operator.Hessian.Trace.ChartGramRegularity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/DivergenceProduct.lean ======
section



namespace DifferentialGeometry.Analysis.Calculus

open scoped ContDiff

theorem fderiv_mul_fderiv_apply
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {c f : E → 𝕜} {x : E} (hc : DifferentiableAt 𝕜 c x)
    (hf : ContDiffAt 𝕜 2 f x) (u v : E) :
    fderiv 𝕜 (fun y => c y * fderiv 𝕜 f y u) x v =
      c x * iteratedFDeriv 𝕜 2 f x ![v, u] +
        iteratedFDeriv 𝕜 1 c x (fun _ => v) *
          iteratedFDeriv 𝕜 1 f x (fun _ => u) := by
  have hd : DifferentiableAt 𝕜 (fderiv 𝕜 f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_fun_mul hc (hd.clm_apply (differentiableAt_const u))]
  rw [fderiv_clm_apply hd (differentiableAt_const u)]
  simp only [add_apply, smul_apply,
    smul_eq_mul, fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end DifferentialGeometry.Analysis.Calculus
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/DivergenceProduct.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Laplacian/ChartAdjoint.lean ======
section



noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open Set
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem sum_partialDeriv_chartDensity_invGram_mul_partialDeriv
    (g : SmoothRiemannianMetric I M) (a : M) {y : E}
    (hy : y ∈ (extChartAt I a).target) {ψ : E → ℝ} (hψ : ContDiffAt ℝ 2 ψ y) :
    (∑ i : Fin (Module.finrank ℝ E), partialDeriv i
      (fun z => ∑ j : Fin (Module.finrank ℝ E),
        (chartDensityOnE g a z * chartInvGramOnE g a i j z) * partialDeriv j ψ z) y) =
      ∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
        ((chartDensityOnE g a y * chartInvGramOnE g a ij.1 ij.2 y) *
          iteratedFDeriv ℝ 2 ψ y ![chartModelBasis E ij.1, chartModelBasis E ij.2] +
        iteratedFDeriv ℝ 1
          (fun z => chartDensityOnE g a z * chartInvGramOnE g a ij.1 ij.2 z) y
          (fun _ => chartModelBasis E ij.1) *
          iteratedFDeriv ℝ 1 ψ y (fun _ => chartModelBasis E ij.2)) := by
  have hc (i j : Fin (Module.finrank ℝ E)) : DifferentiableAt ℝ
      (fun z => chartDensityOnE g a z * chartInvGramOnE g a i j z) y :=
    (((chartDensityOnE_contDiffOn g a).mul (chartInvGramOnE_contDiffOn g a i j)).contDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hy)).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) y :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hp (j : Fin (Module.finrank ℝ E)) : DifferentiableAt ℝ (partialDeriv j ψ) y :=
    hd.clm_apply (differentiableAt_const (chartModelBasis E j))
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  unfold partialDeriv
  have hs := fderiv_fun_sum (u := Finset.univ)
    (fun j _ => (hc i j).mul (hp j))
  simp only [Pi.mul_apply, partialDeriv] at hs
  rw [hs]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact DifferentialGeometry.Analysis.Calculus.fderiv_mul_fderiv_apply
    (hc i j) hψ (chartModelBasis E j) (chartModelBasis E i)

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Laplacian/ChartAdjoint.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Laplacian/ChartPrincipalPart.lean ======
section



noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open Set
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem sum_chartDensity_invGram_mul_iteratedFDeriv_two
    (g : SmoothRiemannianMetric I M) (a : M) {y : E}
    (hy : y ∈ (extChartAt I a).target) {f : M → ℝ}
    (hf : ContDiffAt ℝ 2 (scalarOnE (I := I) a f) y) :
    (∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
      (chartDensityOnE g a y * chartInvGramOnE g a ij.1 ij.2 y) *
        iteratedFDeriv ℝ 2 (scalarOnE (I := I) a f) y
          ![chartModelBasis E ij.1, chartModelBasis E ij.2]) =
      chartDensityOnE g a y * chartVossWeylLaplacian g a f ((extChartAt I a).symm y) -
        ∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
          iteratedFDeriv ℝ 1
            (fun z => chartDensityOnE g a z * chartInvGramOnE g a ij.1 ij.2 z) y
            (fun _ => chartModelBasis E ij.1) *
              iteratedFDeriv ℝ 1 (scalarOnE (I := I) a f) y
                (fun _ => chartModelBasis E ij.2) := by
  have heq (i : Fin (Module.finrank ℝ E)) :
      chartVossWeylIntegrand g a f i =
        fun z => ∑ j : Fin (Module.finrank ℝ E),
          (chartDensityOnE g a z * chartInvGramOnE g a i j z) *
            partialDeriv j (scalarOnE (I := I) a f) z := by
    funext z
    simp only [chartVossWeylIntegrand, gradChartCoeffOnE, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hpos : 0 < chartDensityOnE g a y :=
    chartDensity_pos g a (extChartAt_symm_mem_trivializationAt_baseSet a hy)
  have hsum := sum_partialDeriv_chartDensity_invGram_mul_partialDeriv g a hy hf
  rw [Finset.sum_add_distrib] at hsum
  unfold chartVossWeylLaplacian
  rw [(extChartAt I a).right_inv hy]
  change _ = chartDensityOnE g a y *
    ((∑ i, partialDeriv i (chartVossWeylIntegrand g a f i) y) /
      chartDensityOnE g a y) - _
  simp_rw [heq]
  rw [mul_div_cancel₀ _ (ne_of_gt hpos), hsum]
  ring

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Laplacian/ChartPrincipalPart.lean ======
