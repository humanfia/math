-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/TensorInner/Tensor0S/Chart/ContinuousLinearMap.lean, DifferentialGeometry/Geometry/Metric/TensorInner/Tensor0S/Bundle/InnerProduct.lean, DifferentialGeometry/Geometry/Metric/TensorInner/Tensor0S/Bundle/SectionRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Submission.DG.Tensor.RSTensor.Defs
import Submission.DG.Geometry.Metric.TensorInner.Tangent.Riemannian
import Submission.DG.Geometry.Metric.PointwiseInner.Algebra
import Submission.DG.Geometry.Metric.PointwiseInner.DualMetric
import Submission.DG.Geometry.Metric.Coordinates.ChartGram
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Chart.Inner
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/TensorInner/Tensor0S/Chart/ContinuousLinearMap.lean ======
section



noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Bornology
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Tensor
namespace Tensor0SRiemannian

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {n : ℕ}

def chartTensorInnerPointwise0sBilin
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α b : M) :
    Tensor0SModel s ℝ E →ₗ[ℝ]
      Tensor0SModel s ℝ E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun S T => chartTensorInnerPointwise0s (I := I) (M := M) s g α b S T)
    (fun S₁ S₂ T =>
      chartTensorInnerPointwise_0s_add_left (I := I) (M := M) g α b s S₁ S₂ T)
    (fun c S T =>
      chartTensorInnerPointwise_0s_smul_left (I := I) (M := M) g α b s c S T)
    (fun S T₁ T₂ =>
      chartTensorInnerPointwise_0s_add_right (I := I) (M := M) g α b s S T₁ T₂)
    (fun c S T =>
      chartTensorInnerPointwise_0s_smul_right (I := I) (M := M) g α b s c S T)

@[simp] lemma chartTensorInnerPointwise_0sBilin_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α b : M)
    (S T : Tensor0SModel s ℝ E) :
    chartTensorInnerPointwise0sBilin (I := I) (M := M) g s α b S T =
      chartTensorInnerPointwise0s (I := I) (M := M) s g α b S T := rfl

noncomputable def chartTensorInnerPointwise0sCLM
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α b : M) :
    Tensor0SModel s ℝ E →L[ℝ]
      Tensor0SModel s ℝ E →L[ℝ] ℝ :=
  let bilin := chartTensorInnerPointwise0sBilin (I := I) (M := M) g s α b
  LinearMap.toContinuousLinearMap
    { toFun := fun S => LinearMap.toContinuousLinearMap (bilin S)
      map_add' := fun S₁ S₂ => by
        refine ContinuousLinearMap.ext ?_
        intro T
        change chartTensorInnerPointwise0s (I := I) (M := M) s g α b (S₁ + S₂) T =
          chartTensorInnerPointwise0s (I := I) (M := M) s g α b S₁ T +
            chartTensorInnerPointwise0s (I := I) (M := M) s g α b S₂ T
        exact chartTensorInnerPointwise_0s_add_left
          (I := I) (M := M) g α b s S₁ S₂ T
      map_smul' := fun c S => by
        refine ContinuousLinearMap.ext ?_
        intro T
        change chartTensorInnerPointwise0s (I := I) (M := M) s g α b (c • S) T =
          c • chartTensorInnerPointwise0s (I := I) (M := M) s g α b S T
        rw [chartTensorInnerPointwise_0s_smul_left]
        rfl }

@[simp] lemma chartTensorInnerPointwise_0sCLM_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α b : M)
    (S T : Tensor0SModel s ℝ E) :
    chartTensorInnerPointwise0sCLM (I := I) (M := M) g s α b S T =
      chartTensorInnerPointwise0s (I := I) (M := M) s g α b S T := rfl

noncomputable def curryLeftAtCLM (s : ℕ) (v : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (s + 1) => E) ℝ →L[ℝ]
      Tensor0SModel s ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun S => S.curryLeft v
      map_add' := fun S₁ S₂ => by
        ext m
        simp [ContinuousMultilinearMap.curryLeft_apply,
              add_apply]
      map_smul' := fun c S => by
        ext m
        simp [ContinuousMultilinearMap.curryLeft_apply,
              smul_apply] }
    ‖v‖
    (fun S => by
      change ‖S.curryLeft v‖ ≤ _
      refine (ContinuousMultilinearMap.opNorm_le_bound
        (M := ‖S‖ * ‖v‖) ?_ ?_).trans (by ring_nf; rfl)
      · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
      · intro m
        rw [ContinuousMultilinearMap.curryLeft_apply]
        have := S.norm_map_cons_le v m
        calc ‖S (Fin.cons v m)‖
            ≤ ‖S‖ * ‖v‖ * ∏ i, ‖m i‖ := this
          _ = ‖S‖ * ‖v‖ * ∏ i, ‖m i‖ := rfl)

lemma curryLeftAtCLM_apply (s : ℕ) (v : E)
    (S : ContinuousMultilinearMap ℝ (fun _ : Fin (s + 1) => E) ℝ) :
    curryLeftAtCLM (E := E) s v S = S.curryLeft v := rfl

private noncomputable def composeCurryAtIJ (s : ℕ)
    (i j : Fin (Module.finrank ℝ E))
    (B : Tensor0SModel s ℝ E →L[ℝ]
      Tensor0SModel s ℝ E →L[ℝ] ℝ) :
    Tensor0SModel (s + 1) ℝ E →L[ℝ] Tensor0SModel (s + 1) ℝ E →L[ℝ] ℝ := by
  dsimp only [Tensor0SModel] at B ⊢
  let CLi := curryLeftAtCLM (E := E) s ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
  let CLj := curryLeftAtCLM (E := E) s ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)
  let postCompCLj :
      (ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ →L[ℝ] ℝ) →L[ℝ]
        (ContinuousMultilinearMap ℝ (fun _ : Fin (s + 1) => E) ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin (s + 1) => E) ℝ)
      (ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) ℝ).flip CLj
  exact postCompCLj.comp (B.comp CLi)

@[simp] private lemma composeCurryAtIJ_apply (s : ℕ)
    (i j : Fin (Module.finrank ℝ E))
    (B : Tensor0SModel s ℝ E →L[ℝ]
      Tensor0SModel s ℝ E →L[ℝ] ℝ)
    (S T : ContinuousMultilinearMap ℝ (fun _ : Fin (s + 1) => E) ℝ) :
    composeCurryAtIJ (E := E) s i j B S T =
      B (S.curryLeft ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
        (T.curryLeft ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) := by
  change B (S.curryLeft ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
      (curryLeftAtCLM (E := E) s ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) T) = _
  rw [curryLeftAtCLM_apply]

private lemma chartTensorInnerPointwise_0sCLM_succ_eq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α b : M) :
    chartTensorInnerPointwise0sCLM (I := I) (M := M) g (s + 1) α b
      = ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α b)⁻¹ i j •
              composeCurryAtIJ (E := E) s i j
                (chartTensorInnerPointwise0sCLM (I := I) (M := M) g s α b) := by
  dsimp only [Tensor0SModel]
  refine ContinuousLinearMap.ext ?_
  intro S
  refine ContinuousLinearMap.ext ?_
  intro T
  rw [chartTensorInnerPointwise_0sCLM_apply, chartTensorInnerPointwise_0s_succ]
  rw [sum_apply, sum_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [sum_apply, sum_apply]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [smul_apply, smul_apply,
    composeCurryAtIJ_apply, smul_eq_mul,
    chartTensorInnerPointwise_0sCLM_apply]

end Tensor0SRiemannian
end Tensor
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/TensorInner/Tensor0S/Chart/ContinuousLinearMap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/TensorInner/Tensor0S/Bundle/InnerProduct.lean ======
section



noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Bornology
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Tensor
namespace Tensor0SRiemannian

open DifferentialGeometry.TensorMetric
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private instance bundleDualTopologicalSpace (s : ℕ) (b : M) :
    TopologicalSpace (Tensor0SSpace s I b →L[ℝ] ℝ) :=
  ContinuousLinearMap.topologicalSpace
    (𝕜₁ := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ)
    (E := Tensor0SSpace s I b) (F := ℝ)

private def innerModelBilin
    (g : SmoothRiemannianMetric I M) (s : ℕ) (b : M) :
    Tensor0SModel s ℝ E →ₗ[ℝ] Tensor0SModel s ℝ E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun T S => covariantTensorInnerPointwise (I := I) (M := M) s g b T S)
    (fun T₁ T₂ S =>
      tensorInnerPointwise_0s_add_left (I := I) (M := M) g b s T₁ T₂ S)
    (fun c T S =>
      tensorInnerPointwise_0s_smul_left (I := I) (M := M) g b s c T S)
    (fun T S₁ S₂ =>
      tensorInnerPointwise_0s_add_right (I := I) (M := M) g b s T S₁ S₂)
    (fun c T S =>
      tensorInnerPointwise_0s_smul_right (I := I) (M := M) g b s c T S)

@[simp] private lemma innerModelBilin_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ) (b : M)
    (T S : Tensor0SModel s ℝ E) :
    innerModelBilin (I := I) (M := M) g s b T S =
      covariantTensorInnerPointwise (I := I) (M := M) s g b T S := rfl

private def innerModelLinearOuter
    (g : SmoothRiemannianMetric I M) (s : ℕ) (b : M) :
    Tensor0SModel s ℝ E →ₗ[ℝ] (Tensor0SModel s ℝ E →L[ℝ] ℝ) where
  toFun := fun T =>
    LinearMap.toContinuousLinearMap
      (innerModelBilin (I := I) (M := M) g s b T)
  map_add' := fun T₁ T₂ => by
    refine ContinuousLinearMap.ext ?_
    intro S
    change covariantTensorInnerPointwise (I := I) (M := M) s g b (T₁ + T₂) S =
      covariantTensorInnerPointwise (I := I) (M := M) s g b T₁ S +
        covariantTensorInnerPointwise (I := I) (M := M) s g b T₂ S
    exact tensorInnerPointwise_0s_add_left (I := I) (M := M) g b s T₁ T₂ S
  map_smul' := fun c T => by
    refine ContinuousLinearMap.ext ?_
    intro S
    change covariantTensorInnerPointwise (I := I) (M := M) s g b (c • T) S =
      c • covariantTensorInnerPointwise (I := I) (M := M) s g b T S
    rw [tensorInnerPointwise_0s_smul_left]
    rfl

def innerModelCLM
    (g : SmoothRiemannianMetric I M) (s : ℕ) (b : M) :
    Tensor0SModel s ℝ E →L[ℝ] Tensor0SModel s ℝ E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (innerModelLinearOuter (I := I) (M := M) g s b)

@[simp] lemma innerModelCLM_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ) (b : M)
    (T S : Tensor0SModel s ℝ E) :
    innerModelCLM (I := I) (M := M) g s b T S =
      covariantTensorInnerPointwise (I := I) (M := M) s g b T S := rfl

private def bundleCLE (s : ℕ) (b : M) :
    Tensor0SSpace s I b ≃L[ℝ]
      Tensor0SModel s ℝ E :=
  Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (𝕜 := ℝ) (E := E) (I := I) (M := M) s b

private def bundleToModelCLM (s : ℕ) (b : M) :
    Tensor0SSpace s I b →L[ℝ]
      Tensor0SModel s ℝ E :=
  (bundleCLE (I := I) (M := M) (E := E) s b).toContinuousLinearMap

@[simp] private lemma bundleToModelCLM_apply (s : ℕ) (b : M)
    (T : Tensor0SSpace s I b) :
    bundleToModelCLM (I := I) (M := M) (E := E) s b T =
      Tensor0SBundle.Tensor0SSpace.toModel
        (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) T := rfl

private def modelToBundleCLM (s : ℕ) (b : M) :
    Tensor0SModel s ℝ E →L[ℝ]
      Tensor0SSpace s I b :=
  (bundleCLE (I := I) (M := M) (E := E) s b).symm.toContinuousLinearMap

private def precompBundleCLM (s : ℕ) (b : M) :
    (Tensor0SModel s ℝ E →L[ℝ] ℝ) →L[ℝ]
      (Tensor0SSpace s I b →L[ℝ] ℝ) :=
  ((bundleCLE (I := I) (M := M) (E := E) s b).symm.arrowCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).toContinuousLinearMap

@[simp] private lemma precompBundleCLM_apply (s : ℕ) (b : M)
    (f : Tensor0SModel s ℝ E →L[ℝ] ℝ) (T : Tensor0SSpace s I b) :
    precompBundleCLM (I := I) (M := M) (E := E) s b f T =
      f (Tensor0SBundle.Tensor0SSpace.toModel
        (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) T) :=
  rfl

def innerBundleCLM
    (g : SmoothRiemannianMetric I M) (s : ℕ) (b : M) :
    Tensor0SSpace s I b →L[ℝ]
      Tensor0SSpace s I b →L[ℝ] ℝ :=
  let modelPairing : Tensor0SModel s ℝ E →L[ℝ] (Tensor0SSpace s I b →L[ℝ] ℝ) :=
    (precompBundleCLM (I := I) (M := M) (E := E) s b).comp
      (innerModelCLM (I := I) (M := M) g s b)
  modelPairing.comp (bundleToModelCLM (I := I) (M := M) (E := E) s b)

@[simp] lemma innerBundleCLM_apply
    (g : SmoothRiemannianMetric I M) (s : ℕ) (b : M)
    (T S : Tensor0SSpace s I b) :
    innerBundleCLM (I := I) (M := M) g s b T S =
      covariantTensorInnerPointwise (I := I) (M := M) s g b
        (Tensor0SBundle.Tensor0SSpace.toModel (I := I) (M := M)
          (𝕜 := ℝ) (E := E) (s := s) (x := b) T)
        (Tensor0SBundle.Tensor0SSpace.toModel (I := I) (M := M)
          (𝕜 := ℝ) (E := E) (s := s) (x := b) S) := by
  rfl

lemma innerBundleCLM_symm
    (g : SmoothRiemannianMetric I M) (s : ℕ) (b : M)
    (T S : Tensor0SSpace s I b) :
    innerBundleCLM (I := I) (M := M) g s b T S =
      innerBundleCLM (I := I) (M := M) g s b S T := by
  rw [innerBundleCLM_apply, innerBundleCLM_apply]
  exact tensorInnerPointwise_0s_symm (I := I) (M := M) g b s _ _

lemma innerBundleCLM_pos
    (g : SmoothRiemannianMetric I M) (s : ℕ) (b : M)
    (T : Tensor0SSpace s I b) (hT : T ≠ 0) :
    0 < innerBundleCLM (I := I) (M := M) g s b T T := by
  rw [innerBundleCLM_apply]
  have hTm :
      Tensor0SBundle.Tensor0SSpace.toModel
        (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) T ≠ 0 := by
    intro h
    apply hT
    have hinj :=
      Tensor0SBundle.Tensor0SSpace.toModel_injective
        (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
    have hzero :
        Tensor0SBundle.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
          (0 : Tensor0SSpace s I b) = 0 :=
      Tensor0SBundle.Tensor0SSpace.toModel_zero
        (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
    exact hinj (h.trans hzero.symm)
  have hnn :
      0 ≤ covariantTensorInnerPointwise (I := I) (M := M) s g b
          (Tensor0SBundle.Tensor0SSpace.toModel
            (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) T)
          (Tensor0SBundle.Tensor0SSpace.toModel
            (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) T) :=
    tensorInnerPointwise_0s_nonneg (I := I) (M := M) g b s _
  rcases lt_or_eq_of_le hnn with hlt | heq
  · exact hlt
  · exfalso
    apply hTm
    exact (tensorInnerPointwise_0s_eq_zero_iff
      (I := I) (M := M) g b s _).mp heq.symm

end Tensor0SRiemannian
end Tensor
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/TensorInner/Tensor0S/Bundle/InnerProduct.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/TensorInner/Tensor0S/Bundle/SectionRegularity.lean ======
section



noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Bornology
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Tensor
namespace Tensor0SRiemannian

open DifferentialGeometry.TensorMetric
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {n : ℕ}

private local instance tensor0SModelNormedSpace_local {s : ℕ} :
    NormedSpace ℝ (Tensor0SModel s ℝ E) :=
  Tensor0SBundle.tensor0SModelNormedSpace s

private local instance tensor0SModelNormedAddCommGroup_local {s : ℕ} :
    NormedAddCommGroup (Tensor0SModel s ℝ E) := inferInstance

lemma chartTensorInnerPointwise_0s_continuousOn_smooth_args
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∀ (s : ℕ)
    (T S : M → ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ)
    (_hT : ContinuousOn T (trivializationAt E (TangentSpace I) α).baseSet)
    (_hS : ContinuousOn S (trivializationAt E (TangentSpace I) α).baseSet),
      ContinuousOn (fun b : M =>
          chartTensorInnerPointwise0s (I := I) (M := M) s g α b (T b) (S b))
        (trivializationAt E (TangentSpace I) α).baseSet := by
  intro s
  induction s with
  | zero =>
      intro T S hT hS
      have heval0 : Continuous
          (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) ℝ =>
            T (fun i => Fin.elim0 i)) :=
        continuous_id.eval_const _
      have heq : (fun b : M =>
          chartTensorInnerPointwise0s (I := I) (M := M) 0 g α b (T b) (S b)) =
          fun b : M =>
            ((T b) (fun i => Fin.elim0 i)) * ((S b) (fun i => Fin.elim0 i)) := by
        funext b
        rw [chartTensorInnerPointwise_0s_zero]
      rw [heq]
      exact (heval0.comp_continuousOn hT).mul (heval0.comp_continuousOn hS)
  | succ s ih =>
      intro T S hT hS
      have heq : (fun b : M =>
          chartTensorInnerPointwise0s (I := I) (M := M) (s + 1) g α b (T b) (S b)) =
          fun b : M =>
            ∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α b)⁻¹ i j *
                  chartTensorInnerPointwise0s (I := I) (M := M) s g α b
                    ((T b).curryLeft ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
                    ((S b).curryLeft ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) := by
        funext b
        rw [chartTensorInnerPointwise_0s_succ]
      rw [heq]
      refine continuousOn_finsetSum _ (fun i _ => ?_)
      refine continuousOn_finsetSum _ (fun j _ => ?_)
      refine ContinuousOn.mul ?_ ?_
      · exact (chartGramMatrix_inv_entry_contMDiffOn (I := I) g α i j).continuousOn
      · have hT_curry : ContinuousOn
            (fun b : M => (T b).curryLeft ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
            (trivializationAt E (TangentSpace I) α).baseSet := by
          have hheq : (fun b : M => (T b).curryLeft ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) =
              fun b : M => curryLeftAtCLM (E := E) s ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) (T b) := by
            funext b
            rw [curryLeftAtCLM_apply]
          rw [hheq]
          exact (curryLeftAtCLM (E := E) s ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)).continuous.comp_continuousOn hT
        have hS_curry : ContinuousOn
            (fun b : M => (S b).curryLeft ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))
            (trivializationAt E (TangentSpace I) α).baseSet := by
          have hheq : (fun b : M => (S b).curryLeft ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) =
              fun b : M => curryLeftAtCLM (E := E) s ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) (S b) := by
            funext b
            rw [curryLeftAtCLM_apply]
          rw [hheq]
          exact (curryLeftAtCLM (E := E) s ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)).continuous.comp_continuousOn hS
        exact ih _ _ hT_curry hS_curry

lemma chartTensorInnerPointwise_0s_contMDiffOn_smooth_args
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∀ (s : ℕ)
    (T S : M → ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ)
    (_hT : ∀ φ : Fin s → Fin (Module.finrank ℝ E),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun b : M => (T b) (fun k : Fin s => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (φ k)))
        (trivializationAt E (TangentSpace I) α).baseSet)
    (_hS : ∀ φ : Fin s → Fin (Module.finrank ℝ E),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun b : M => (S b) (fun k : Fin s => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (φ k)))
        (trivializationAt E (TangentSpace I) α).baseSet),
      ContMDiffOn I 𝓘(ℝ) ∞
        (fun b : M =>
          chartTensorInnerPointwise0s (I := I) (M := M) s g α b (T b) (S b))
        (trivializationAt E (TangentSpace I) α).baseSet := by
  intro s
  induction s with
  | zero =>
      intro T S hT hS
      have heq : (fun b : M =>
          chartTensorInnerPointwise0s (I := I) (M := M) 0 g α b (T b) (S b)) =
          fun b : M =>
            ((T b) (fun i => Fin.elim0 i)) * ((S b) (fun i => Fin.elim0 i)) := by
        funext b
        rw [chartTensorInnerPointwise_0s_zero]
      rw [heq]
      have hT0 := hT (fun i : Fin 0 => Fin.elim0 i)
      have hS0 := hS (fun i : Fin 0 => Fin.elim0 i)
      have hempty :
          (fun k : Fin 0 => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) ((fun i : Fin 0 => Fin.elim0 i) k))
            = (fun i : Fin 0 => (Fin.elim0 i : E)) := by
        funext i
        exact Fin.elim0 i
      have hT_smooth :
          ContMDiffOn I 𝓘(ℝ) ∞
            (fun b : M => (T b) (fun i => Fin.elim0 i))
            (trivializationAt E (TangentSpace I) α).baseSet := by
        have : (fun b : M => (T b) (fun i : Fin 0 => Fin.elim0 i)) =
            (fun b : M => (T b)
              (fun k : Fin 0 =>
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) ((fun i : Fin 0 => Fin.elim0 i) k))) := by
          funext b
          congr 1
          rw [hempty]
        rw [this]
        exact hT0
      have hS_smooth :
          ContMDiffOn I 𝓘(ℝ) ∞
            (fun b : M => (S b) (fun i => Fin.elim0 i))
            (trivializationAt E (TangentSpace I) α).baseSet := by
        have : (fun b : M => (S b) (fun i : Fin 0 => Fin.elim0 i)) =
            (fun b : M => (S b)
              (fun k : Fin 0 =>
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) ((fun i : Fin 0 => Fin.elim0 i) k))) := by
          funext b
          congr 1
          rw [hempty]
        rw [this]
        exact hS0
      exact hT_smooth.mul hS_smooth
  | succ s ih =>
      intro T S hT hS
      have heq : (fun b : M =>
          chartTensorInnerPointwise0s (I := I) (M := M) (s + 1) g α b (T b) (S b)) =
          fun b : M =>
            ∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix g α b)⁻¹ i j *
                  chartTensorInnerPointwise0s (I := I) (M := M) s g α b
                    ((T b).curryLeft ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
                    ((S b).curryLeft ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) := by
        funext b
        rw [chartTensorInnerPointwise_0s_succ]
      rw [heq]
      refine contMDiffOn_finsetSum (fun i _ => ?_)
      refine contMDiffOn_finsetSum (fun j _ => ?_)
      refine ContMDiffOn.mul ?_ ?_
      · exact chartGramMatrix_inv_entry_contMDiffOn (I := I) g α i j
      · refine ih
            (fun b : M => (T b).curryLeft ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
            (fun b : M => (S b).curryLeft ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))
            ?_ ?_
        · intro ψ
          set ψ' : Fin (s + 1) → Fin (Module.finrank ℝ E) :=
            Fin.cons (α := fun _ => Fin (Module.finrank ℝ E)) i ψ with hψ'
          have hψ'_zero : ψ' 0 = i := by
            simp [hψ']
          have hψ'_succ : ∀ k : Fin s, ψ' k.succ = ψ k := by
            intro k
            simp [hψ']
          have heq' :
              (fun b : M => ((T b).curryLeft ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
                  (fun k : Fin s => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (ψ k)))
                = fun b : M =>
                    (T b) (fun k : Fin (s + 1) =>
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (ψ' k)) := by
            funext b
            rw [ContinuousMultilinearMap.curryLeft_apply]
            congr 1
            funext k
            refine Fin.cases ?_ ?_ k
            · rw [hψ'_zero]
              simp
            · intro k'
              rw [hψ'_succ k']
              simp
          rw [heq']
          exact hT ψ'
        · intro ψ
          set ψ' : Fin (s + 1) → Fin (Module.finrank ℝ E) :=
            Fin.cons (α := fun _ => Fin (Module.finrank ℝ E)) j ψ with hψ'
          have hψ'_zero : ψ' 0 = j := by
            simp [hψ']
          have hψ'_succ : ∀ k : Fin s, ψ' k.succ = ψ k := by
            intro k
            simp [hψ']
          have heq' :
              (fun b : M => ((S b).curryLeft ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))
                  (fun k : Fin s => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (ψ k)))
                = fun b : M =>
                    (S b) (fun k : Fin (s + 1) =>
                      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (ψ' k)) := by
            funext b
            rw [ContinuousMultilinearMap.curryLeft_apply]
            congr 1
            funext k
            refine Fin.cases ?_ ?_ k
            · rw [hψ'_zero]; simp
            · intro k'
              rw [hψ'_succ k']; simp
          rw [heq']
          exact hS ψ'

theorem chartLocal_continuous_inner_of_smooth_sections
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (T S : ∀ y : M, Tensor0SSpace s I y) (α : M)
    (hTα : ContinuousOn
      (fun b : M => (Tensor0SBundle.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
          (T b)).compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b))
      (trivializationAt E (TangentSpace I) α).baseSet)
    (hSα : ContinuousOn
      (fun b : M => (Tensor0SBundle.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
          (S b)).compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b))
      (trivializationAt E (TangentSpace I) α).baseSet) :
    ContinuousOn
      (fun b : M =>
        covariantTensorInnerPointwise (I := I) (M := M) s g b
          (Tensor0SBundle.Tensor0SSpace.toModel
            (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) (T b))
          (Tensor0SBundle.Tensor0SSpace.toModel
            (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) (S b)))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  have hbridge : ∀ b ∈ (trivializationAt E (TangentSpace I) α).baseSet,
      covariantTensorInnerPointwise (I := I) (M := M) s g b
        (Tensor0SBundle.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) (T b))
        (Tensor0SBundle.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) (S b)) =
      chartTensorInnerPointwise0s (I := I) (M := M) s g α b
        ((Tensor0SBundle.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
          (T b)).compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b))
        ((Tensor0SBundle.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
          (S b)).compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b)) := by
    intro b hb
    exact tensorInnerPointwise_0s_bridge_identity (I := I) (M := M) g α s hb _ _
  refine ContinuousOn.congr ?_ hbridge
  exact chartTensorInnerPointwise_0s_continuousOn_smooth_args
    (I := I) (M := M) g α s _ _ hTα hSα

theorem _root_.DifferentialGeometry.Tensor0SBundle.continuous_inner_of_smooth_sections
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (T S : ∀ y : M, Tensor0SSpace s I y)
    (hT_charts : ∀ α : M, ContinuousOn
      (fun b : M => (Tensor0SBundle.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
          (T b)).compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b))
      (trivializationAt E (TangentSpace I) α).baseSet)
    (hS_charts : ∀ α : M, ContinuousOn
      (fun b : M => (Tensor0SBundle.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
          (S b)).compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMapSymm (I := I) (M := M) α b))
      (trivializationAt E (TangentSpace I) α).baseSet) :
    Continuous (fun b : M =>
      covariantTensorInnerPointwise (I := I) (M := M) s g b
        (Tensor0SBundle.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) (T b))
        (Tensor0SBundle.Tensor0SSpace.toModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b) (S b))) := by
  rw [continuous_iff_continuousAt]
  intro b
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) b).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt _ _ b
  have hOpen : IsOpen (trivializationAt E (TangentSpace I) b).baseSet :=
    (trivializationAt E (TangentSpace I) b).open_baseSet
  have hLocal := chartLocal_continuous_inner_of_smooth_sections
    (I := I) (M := M) g s T S b (hT_charts b) (hS_charts b)
  exact hLocal.continuousAt (hOpen.mem_nhds hb_base)

end Tensor0SRiemannian
end Tensor
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/TensorInner/Tensor0S/Bundle/SectionRegularity.lean ======
