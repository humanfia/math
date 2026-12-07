-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Tensor0S/Tensor0SChartChristoffel.lean, DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Tensor0S/ChartTensor0SCovariantDerivative.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.TensorNabla.Tensor0S.Basic
import Submission.DG.Geometry.Connection.LeviCivita.Chart.Local
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Bundle.SectionRegularity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Tensor0S/Tensor0SChartChristoffel.lean ======
section



noncomputable section


open scoped Manifold ContDiff Topology
open Bundle CovariantDerivative
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

noncomputable def tensor0SChartESectionRepr (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) : Tensor0SModel s ℝ E :=
  (trivializationAt (Tensor0SModel s ℝ E)
      (fun y : M => Tensor0SSpace s I y) α).continuousLinearMapAt ℝ b (T b)

omit [CompleteSpace E] [T2Space M] in
@[simp] lemma tensor0SChartE_section_repr_apply (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) :
    tensor0SChartESectionRepr (I := I) s α T b =
      (trivializationAt (Tensor0SModel s ℝ E)
          (fun y : M => Tensor0SSpace s I y) α).continuousLinearMapAt ℝ b (T b) :=
  rfl

omit [CompleteSpace E] [T2Space M] in
lemma tensor0SChartE_section_repr_add (s : ℕ) (α : M)
    (T₁ T₂ : Π b : M, Tensor0SSpace s I b) :
    tensor0SChartESectionRepr (I := I) s α (T₁ + T₂) =
      tensor0SChartESectionRepr (I := I) s α T₁ +
        tensor0SChartESectionRepr (I := I) s α T₂ := by
  funext b
  unfold tensor0SChartESectionRepr
  change (trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).continuousLinearMapAt ℝ b
        ((T₁ + T₂) b) = _
  change (trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).continuousLinearMapAt ℝ b
        (T₁ b + T₂ b) = _
  exact map_add _ (T₁ b) (T₂ b)

omit [CompleteSpace E] [T2Space M] in
lemma tensor0SChartE_section_repr_smul (s : ℕ) (α : M) (c : ℝ)
    (T : Π b : M, Tensor0SSpace s I b) :
    tensor0SChartESectionRepr (I := I) s α (c • T) =
      c • tensor0SChartESectionRepr (I := I) s α T := by
  funext b
  unfold tensor0SChartESectionRepr
  change (trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).continuousLinearMapAt ℝ b
        ((c • T) b) = _
  change (trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) α).continuousLinearMapAt ℝ b
        (c • T b) = _
  exact map_smul _ c (T b)

noncomputable def tensor0SChartFiberFromModel (s : ℕ) (α : M) (b : M) :
    Tensor0SModel s ℝ E →L[ℝ] Tensor0SSpace s I b :=
  (trivializationAt (Tensor0SModel s ℝ E)
      (fun y : M => Tensor0SSpace s I y) α).symmL ℝ b

noncomputable def tensor0SIntrinsicChartCLM (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) :
    TangentSpace I b →L[ℝ] Tensor0SSpace s I b :=
  (tensor0SChartFiberFromModel (I := I) s α b).comp
    ((fderiv ℝ
        (tensor0SChartESectionRepr (I := I) s α T ∘ (extChartAt I α).symm)
        (extChartAt I α b)).comp
      (trivToE (I := I) α b))

omit [CompleteSpace E] [T2Space M] in
lemma tensor0SIntrinsicChartCLM_apply (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) (v : TangentSpace I b) :
    tensor0SIntrinsicChartCLM (I := I) s α T b v =
      tensor0SChartFiberFromModel (I := I) s α b
        (fderiv ℝ
          (tensor0SChartESectionRepr (I := I) s α T ∘ (extChartAt I α).symm)
          (extChartAt I α b) (trivToE (I := I) α b v)) := by
  classical
  unfold tensor0SIntrinsicChartCLM
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

omit [CompleteSpace E] [T2Space M] in
lemma tensor0SIntrinsicChartCLM_add_section (s : ℕ) (α : M)
    (T₁ T₂ : Π b : M, Tensor0SSpace s I b) (b : M)
    (h₁ : DifferentiableAt ℝ
      (tensor0SChartESectionRepr (I := I) s α T₁ ∘ (extChartAt I α).symm)
      (extChartAt I α b))
    (h₂ : DifferentiableAt ℝ
      (tensor0SChartESectionRepr (I := I) s α T₂ ∘ (extChartAt I α).symm)
      (extChartAt I α b)) :
    tensor0SIntrinsicChartCLM (I := I) s α (T₁ + T₂) b =
      tensor0SIntrinsicChartCLM (I := I) s α T₁ b +
        tensor0SIntrinsicChartCLM (I := I) s α T₂ b := by
  classical
  have hsum_pull :
      (tensor0SChartESectionRepr (I := I) s α (T₁ + T₂) ∘
          (extChartAt I α).symm) =
        (tensor0SChartESectionRepr (I := I) s α T₁ ∘
            (extChartAt I α).symm) +
          (tensor0SChartESectionRepr (I := I) s α T₂ ∘
            (extChartAt I α).symm) := by
    funext y
    exact congrFun (tensor0SChartE_section_repr_add (I := I) s α T₁ T₂)
      ((extChartAt I α).symm y)
  have hfd : fderiv ℝ
        (tensor0SChartESectionRepr (I := I) s α (T₁ + T₂) ∘
          (extChartAt I α).symm) (extChartAt I α b) =
      fderiv ℝ
          (tensor0SChartESectionRepr (I := I) s α T₁ ∘
            (extChartAt I α).symm) (extChartAt I α b) +
        fderiv ℝ
          (tensor0SChartESectionRepr (I := I) s α T₂ ∘
            (extChartAt I α).symm) (extChartAt I α b) := by
    rw [hsum_pull]
    exact fderiv_add h₁ h₂
  unfold tensor0SIntrinsicChartCLM
  rw [hfd]
  ext v
  rw [add_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [add_apply, map_add]

omit [CompleteSpace E] [T2Space M] in
lemma tensor0SIntrinsicChartCLM_smul_section (s : ℕ) (α : M)
    (c : ℝ) (T : Π b : M, Tensor0SSpace s I b) (b : M)
    (hT : DifferentiableAt ℝ
      (tensor0SChartESectionRepr (I := I) s α T ∘ (extChartAt I α).symm)
      (extChartAt I α b)) :
    tensor0SIntrinsicChartCLM (I := I) s α (c • T) b =
      c • tensor0SIntrinsicChartCLM (I := I) s α T b := by
  classical
  have hsmul_pull :
      (tensor0SChartESectionRepr (I := I) s α (c • T) ∘
          (extChartAt I α).symm) =
        c • (tensor0SChartESectionRepr (I := I) s α T ∘
          (extChartAt I α).symm) := by
    funext y
    exact congrFun (tensor0SChartE_section_repr_smul (I := I) s α c T)
      ((extChartAt I α).symm y)
  have hfd : fderiv ℝ
        (tensor0SChartESectionRepr (I := I) s α (c • T) ∘
          (extChartAt I α).symm) (extChartAt I α b) =
      c • fderiv ℝ
          (tensor0SChartESectionRepr (I := I) s α T ∘
            (extChartAt I α).symm) (extChartAt I α b) := by
    rw [hsmul_pull]
    exact fderiv_const_smul hT c
  unfold tensor0SIntrinsicChartCLM
  rw [hfd]
  ext v
  rw [smul_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [smul_apply, map_smul]

variable
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

noncomputable def tensor0SChartChristoffelCorrection (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) :
    TangentSpace I b →L[ℝ] Tensor0SSpace s I b :=
  (Tensor0SNabla.tensor0SCovariantDerivative I M s cov T) b -
    tensor0SIntrinsicChartCLM (I := I) s α T b

omit [CompleteSpace E] in
lemma tensor0SChartChristoffelCorrection_def (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) :
    tensor0SChartChristoffelCorrection (I := I) cov s α T b =
      (Tensor0SNabla.tensor0SCovariantDerivative I M s cov T) b -
        tensor0SIntrinsicChartCLM (I := I) s α T b := rfl

omit [CompleteSpace E] in
theorem tensor0SCovariantDerivative_chart_decomp (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) :
    (Tensor0SNabla.tensor0SCovariantDerivative I M s cov T) b =
      tensor0SIntrinsicChartCLM (I := I) s α T b +
        tensor0SChartChristoffelCorrection (I := I) cov s α T b := by
  classical
  rw [tensor0SChartChristoffelCorrection_def]
  abel

omit [CompleteSpace E] in
theorem tensor0SCovariantDerivative_chart_decomp_apply (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b) (b : M) (v : TangentSpace I b) :
    (Tensor0SNabla.tensor0SCovariantDerivative I M s cov T) b v =
      tensor0SIntrinsicChartCLM (I := I) s α T b v +
        tensor0SChartChristoffelCorrection (I := I) cov s α T b v := by
  classical
  rw [tensor0SCovariantDerivative_chart_decomp (I := I) cov s α T b]
  rw [add_apply]

omit [CompleteSpace E] in
theorem tensor0SCovariantDerivative_chart_decomp_vectorField
    (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace s I b)
    (X : Π b : M, TangentSpace I b) (b : M) :
    (Tensor0SNabla.tensor0SCovariantDerivative I M s cov T) b (X b) =
      tensor0SIntrinsicChartCLM (I := I) s α T b (X b) +
        tensor0SChartChristoffelCorrection (I := I) cov s α T b (X b) :=
  tensor0SCovariantDerivative_chart_decomp_apply (I := I) cov s α T b (X b)

end Connection
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Tensor0S/Tensor0SChartChristoffel.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Tensor0S/ChartTensor0SCovariantDerivative.lean ======
section



noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

def chartParallelExtend (α b : M) (v : TangentSpace I b) (b' : M) :
    TangentSpace I b' :=
  trivFromE (I := I) α b' (trivToE (I := I) α b v)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartParallelExtend_def (α b : M) (v : TangentSpace I b) (b' : M) :
    chartParallelExtend (I := I) α b v b' =
      trivFromE (I := I) α b' (trivToE (I := I) α b v) := rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartE_section_repr_chartParallelExtend
    (α b : M) (v : TangentSpace I b) {b' : M}
    (hb' : b' ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    chartESectionRepr (I := I) α
        (chartParallelExtend (I := I) α b v) b' =
      trivToE (I := I) α b v := by
  classical
  unfold chartParallelExtend
  change trivToE (I := I) α b' (trivFromE (I := I) α b' (trivToE (I := I) α b v))
      = trivToE (I := I) α b v
  exact trivToE_trivFromE (I := I) α hb' _

def chartLeviCivitaParallelCLM
    (g : SmoothRiemannianMetric I M) (α b : M)
    (X : Π b' : M, TangentSpace I b') :
    TangentSpace I b →L[ℝ] TangentSpace I b :=
  (trivFromE (I := I) α b).comp
    (christoffelCorrection (I := I) g α b
      (trivToE (I := I) α b (X b)))

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartLeviCivitaParallelCLM_apply
    (g : SmoothRiemannianMetric I M) (α b : M)
    (X : Π b' : M, TangentSpace I b') (v : TangentSpace I b) :
    chartLeviCivitaParallelCLM (I := I) g α b X v =
      trivFromE (I := I) α b
        (christoffelCorrection (I := I) g α b
          (trivToE (I := I) α b (X b)) v) := by
  classical
  unfold chartLeviCivitaParallelCLM
  rfl

private def slotCLM (s : ℕ) {b : M}
    (k : Fin s) (Φ : TangentSpace I b →L[ℝ] TangentSpace I b)
    (i : Fin s) : TangentSpace I b →L[ℝ] TangentSpace I b :=
  if i = k then Φ else ContinuousLinearMap.id ℝ (TangentSpace I b)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] in
private lemma slotCLM_self (s : ℕ) {b : M}
    (k : Fin s) (Φ : TangentSpace I b →L[ℝ] TangentSpace I b) :
    slotCLM (I := I) s k Φ k = Φ := by
  unfold slotCLM
  simp

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] in
private lemma slotCLM_other (s : ℕ) {b : M}
    (k : Fin s) (Φ : TangentSpace I b →L[ℝ] TangentSpace I b)
    {i : Fin s} (h : i ≠ k) :
    slotCLM (I := I) s k Φ i = ContinuousLinearMap.id ℝ (TangentSpace I b) := by
  unfold slotCLM
  simp [h]

def chartTensor0SSlotCorrection (s : ℕ) (g : SmoothRiemannianMetric I M)
    (α : M) (T : Π b' : M, Tensor0SSpace s I b')
    (X : Π b' : M, TangentSpace I b') (b : M) (k : Fin s) :
    Tensor0SSpace s I b :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s b).symm
    (ContinuousMultilinearMap.compContinuousLinearMap
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) s b (T b))
      (slotCLM (I := I) s k (chartLeviCivitaParallelCLM (I := I) g α b X)))

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SSlotCorrection_apply (s : ℕ)
    (g : SmoothRiemannianMetric I M) (α : M)
    (T : Π b' : M, Tensor0SSpace s I b')
    (X : Π b' : M, TangentSpace I b') (b : M) (k : Fin s)
    (m : Fin s → TangentSpace I b) :
    Tensor0SSpace.eval (chartTensor0SSlotCorrection (I := I) s g α T X b k) m =
      Tensor0SSpace.eval (T b) (fun i =>
        slotCLM (I := I) s k
            (chartLeviCivitaParallelCLM (I := I) g α b X) i (m i)) := by
  classical
  unfold chartTensor0SSlotCorrection
  rfl

def chartTensor0SCovariantDerivative :
    (s : ℕ) → SmoothRiemannianMetric I M → (α : M) →
      (T : Π b : M, Tensor0SSpace s I b) →
      (X : Π b : M, TangentSpace I b) →
      (b : M) → Tensor0SSpace s I b
  | 0, _g, _α, T, X, b =>
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 0 b).symm
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I b)
          (mvfderiv (I := I) (fun b' : M =>
            Tensor0SSpace.eval (T b') (fun i => Fin.elim0 i)) b (X b)))
  | s + 1, g, α, T, X, b =>
      tensor0SIntrinsicChartCLM (I := I) (s + 1) α T b (X b)
        - ∑ k : Fin (s + 1),
            chartTensor0SSlotCorrection (I := I) (s + 1) g α T X b k

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SCovariantDerivative_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    (T : Π b : M, Tensor0SSpace 0 I b)
    (X : Π b : M, TangentSpace I b) (b : M) :
    chartTensor0SCovariantDerivative (I := I) 0 g α T X b =
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 0 b).symm
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I b)
          (mvfderiv (I := I) (fun b' : M =>
            Tensor0SSpace.eval (T b') (fun i => Fin.elim0 i)) b (X b))) := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SCovariantDerivative_succ (s : ℕ)
    (g : SmoothRiemannianMetric I M) (α : M)
    (T : Π b : M, Tensor0SSpace (s + 1) I b)
    (X : Π b : M, TangentSpace I b) (b : M) :
    chartTensor0SCovariantDerivative (I := I) (s + 1) g α T X b =
      tensor0SIntrinsicChartCLM (I := I) (s + 1) α T b (X b)
        - ∑ k : Fin (s + 1),
            chartTensor0SSlotCorrection (I := I) (s + 1) g α T X b k := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SCovariantDerivative_zero_apply
    (g : SmoothRiemannianMetric I M) (α : M)
    (T : Π b : M, Tensor0SSpace 0 I b)
    (X : Π b : M, TangentSpace I b) (b : M)
    (m : Fin 0 → TangentSpace I b) :
    Tensor0SSpace.eval
      (chartTensor0SCovariantDerivative (I := I) 0 g α T X b) m =
      mvfderiv (I := I) (fun b' : M =>
        Tensor0SSpace.eval (T b') (fun i => Fin.elim0 i)) b (X b) := by
  classical
  rw [chartTensor0SCovariantDerivative_zero]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SCovariantDerivative_succ_apply (s : ℕ)
    (g : SmoothRiemannianMetric I M) (α : M)
    (T : Π b : M, Tensor0SSpace (s + 1) I b)
    (X : Π b : M, TangentSpace I b) (b : M)
    (m : Fin (s + 1) → TangentSpace I b) :
    Tensor0SSpace.eval
      (chartTensor0SCovariantDerivative (I := I) (s + 1) g α T X b) m =
      Tensor0SSpace.eval
        (tensor0SIntrinsicChartCLM (I := I) (s + 1) α T b (X b)) m
      - ∑ k : Fin (s + 1),
          Tensor0SSpace.eval
            (chartTensor0SSlotCorrection (I := I) (s + 1) g α T X b k) m := by
  classical
  rw [chartTensor0SCovariantDerivative_succ]
  rw [Tensor0SSpace.eval_sub, Tensor0SSpace.eval_sum]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SCovariantDerivative_zero_add
    (g : SmoothRiemannianMetric I M) (α : M)
    (T₁ T₂ : Π b : M, Tensor0SSpace 0 I b)
    (X : Π b : M, TangentSpace I b) (b : M)
    (h₁ : MDiffAt
        (fun b' : M => Tensor0SSpace.eval (T₁ b') (fun i => Fin.elim0 i)) b)
    (h₂ : MDiffAt
        (fun b' : M => Tensor0SSpace.eval (T₂ b') (fun i => Fin.elim0 i)) b) :
    chartTensor0SCovariantDerivative (I := I) 0 g α (T₁ + T₂) X b =
      chartTensor0SCovariantDerivative (I := I) 0 g α T₁ X b
        + chartTensor0SCovariantDerivative (I := I) 0 g α T₂ X b := by
  classical
  apply tensor0SSpace_ext
  intro m
  change Tensor0SSpace.eval
      (chartTensor0SCovariantDerivative (I := I) 0 g α (T₁ + T₂) X b) m =
    Tensor0SSpace.eval
      (chartTensor0SCovariantDerivative (I := I) 0 g α T₁ X b
        + chartTensor0SCovariantDerivative (I := I) 0 g α T₂ X b) m
  rw [Tensor0SSpace.eval_add]
  rw [chartTensor0SCovariantDerivative_zero_apply,
      chartTensor0SCovariantDerivative_zero_apply,
      chartTensor0SCovariantDerivative_zero_apply]
  have hpw :
      (fun b' : M =>
          Tensor0SSpace.eval ((T₁ + T₂) b') (fun i => Fin.elim0 i)) =
        (fun b' : M =>
            Tensor0SSpace.eval (T₁ b') (fun i => Fin.elim0 i)) +
          (fun b' : M =>
              Tensor0SSpace.eval (T₂ b') (fun i => Fin.elim0 i)) := by
    funext b'
    rfl
  rw [hpw]
  rw [mvfderiv_add h₁ h₂]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SCovariantDerivative_zero_smul
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (T : Π b : M, Tensor0SSpace 0 I b)
    (X : Π b : M, TangentSpace I b) (b : M)
    (hT : MDiffAt
        (fun b' : M => Tensor0SSpace.eval (T b') (fun i => Fin.elim0 i)) b) :
    chartTensor0SCovariantDerivative (I := I) 0 g α (c • T) X b =
      c • chartTensor0SCovariantDerivative (I := I) 0 g α T X b := by
  classical
  apply tensor0SSpace_ext
  intro m
  change Tensor0SSpace.eval
      (chartTensor0SCovariantDerivative (I := I) 0 g α (c • T) X b) m =
    Tensor0SSpace.eval
      (c • chartTensor0SCovariantDerivative (I := I) 0 g α T X b) m
  rw [Tensor0SSpace.eval_smul]
  rw [chartTensor0SCovariantDerivative_zero_apply,
      chartTensor0SCovariantDerivative_zero_apply]
  have hpw :
      (fun b' : M =>
          Tensor0SSpace.eval ((c • T) b') (fun i => Fin.elim0 i)) =
        c • (fun b' : M =>
            Tensor0SSpace.eval (T b') (fun i => Fin.elim0 i)) := by
    funext b'
    rfl
  rw [hpw]
  change (mvfderiv (I := I)
      ((fun _ : M => c) • fun b' : M =>
        Tensor0SSpace.eval (T b') (fun i => Fin.elim0 i)) b) (X b) = _
  rw [mvfderiv_smul (mdifferentiableAt_const (c := c)) hT]
  rw [mvfderiv_const]
  simp

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SSlotCorrection_add (s : ℕ)
    (g : SmoothRiemannianMetric I M) (α : M)
    (T₁ T₂ : Π b' : M, Tensor0SSpace s I b')
    (X : Π b' : M, TangentSpace I b') (b : M) (k : Fin s) :
    chartTensor0SSlotCorrection (I := I) s g α (T₁ + T₂) X b k =
      chartTensor0SSlotCorrection (I := I) s g α T₁ X b k
        + chartTensor0SSlotCorrection (I := I) s g α T₂ X b k := by
  classical
  unfold chartTensor0SSlotCorrection
  have hT_add : ((T₁ + T₂) b
        : ContinuousMultilinearMap ℝ
          (fun _ : Fin s => TangentSpace I b) ℝ) =
      (T₁ b : ContinuousMultilinearMap ℝ
          (fun _ : Fin s => TangentSpace I b) ℝ)
        + (T₂ b : ContinuousMultilinearMap ℝ
            (fun _ : Fin s => TangentSpace I b) ℝ) := by
    rfl
  rw [hT_add]
  apply ContinuousMultilinearMap.ext
  intro m
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SSlotCorrection_smul (s : ℕ)
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (T : Π b' : M, Tensor0SSpace s I b')
    (X : Π b' : M, TangentSpace I b') (b : M) (k : Fin s) :
    chartTensor0SSlotCorrection (I := I) s g α (c • T) X b k =
      c • chartTensor0SSlotCorrection (I := I) s g α T X b k := by
  classical
  unfold chartTensor0SSlotCorrection
  have hT_smul : ((c • T) b
        : ContinuousMultilinearMap ℝ
          (fun _ : Fin s => TangentSpace I b) ℝ) =
      c • (T b : ContinuousMultilinearMap ℝ
          (fun _ : Fin s => TangentSpace I b) ℝ) := by
    rfl
  rw [hT_smul]
  apply ContinuousMultilinearMap.ext
  intro m
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SCovariantDerivative_succ_add (s : ℕ)
    (g : SmoothRiemannianMetric I M) (α : M)
    (T₁ T₂ : Π b : M, Tensor0SSpace (s + 1) I b)
    (X : Π b : M, TangentSpace I b) (b : M)
    (h₁ : DifferentiableAt ℝ
      (tensor0SChartESectionRepr (I := I) (s + 1) α T₁ ∘ (extChartAt I α).symm)
      (extChartAt I α b))
    (h₂ : DifferentiableAt ℝ
      (tensor0SChartESectionRepr (I := I) (s + 1) α T₂ ∘ (extChartAt I α).symm)
      (extChartAt I α b)) :
    chartTensor0SCovariantDerivative (I := I) (s + 1) g α (T₁ + T₂) X b =
      chartTensor0SCovariantDerivative (I := I) (s + 1) g α T₁ X b
        + chartTensor0SCovariantDerivative (I := I) (s + 1) g α T₂ X b := by
  classical
  rw [chartTensor0SCovariantDerivative_succ,
      chartTensor0SCovariantDerivative_succ,
      chartTensor0SCovariantDerivative_succ]
  have hsplit_intrinsic :
      tensor0SIntrinsicChartCLM (I := I) (s + 1) α (T₁ + T₂) b (X b) =
        tensor0SIntrinsicChartCLM (I := I) (s + 1) α T₁ b (X b) +
          tensor0SIntrinsicChartCLM (I := I) (s + 1) α T₂ b (X b) := by
    have hCLM := tensor0SIntrinsicChartCLM_add_section
      (I := I) (s + 1) α T₁ T₂ b h₁ h₂
    have := congrArg (fun L : TangentSpace I b →L[ℝ] Tensor0SSpace (s + 1) I b
                        => L (X b)) hCLM
    simpa using this
  rw [hsplit_intrinsic]
  have hsplit_slot :
      (∑ k : Fin (s + 1),
          chartTensor0SSlotCorrection (I := I) (s + 1) g α (T₁ + T₂) X b k) =
        (∑ k : Fin (s + 1),
            chartTensor0SSlotCorrection (I := I) (s + 1) g α T₁ X b k) +
          (∑ k : Fin (s + 1),
              chartTensor0SSlotCorrection (I := I) (s + 1) g α T₂ X b k) := by
    rw [show (∑ k : Fin (s + 1),
          chartTensor0SSlotCorrection (I := I) (s + 1) g α (T₁ + T₂) X b k) =
        ∑ k : Fin (s + 1),
          (chartTensor0SSlotCorrection (I := I) (s + 1) g α T₁ X b k
            + chartTensor0SSlotCorrection (I := I) (s + 1) g α T₂ X b k) from
      Finset.sum_congr rfl (fun k _ =>
        chartTensor0SSlotCorrection_add (I := I) (s + 1) g α T₁ T₂ X b k)]
    exact Finset.sum_add_distrib
      (f := fun k : Fin (s + 1) =>
        chartTensor0SSlotCorrection (I := I) (s + 1) g α T₁ X b k)
      (g := fun k : Fin (s + 1) =>
        chartTensor0SSlotCorrection (I := I) (s + 1) g α T₂ X b k)
  rw [hsplit_slot]
  abel

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SCovariantDerivative_succ_smul (s : ℕ)
    (g : SmoothRiemannianMetric I M) (α : M) (c : ℝ)
    (T : Π b : M, Tensor0SSpace (s + 1) I b)
    (X : Π b : M, TangentSpace I b) (b : M)
    (hT : DifferentiableAt ℝ
      (tensor0SChartESectionRepr (I := I) (s + 1) α T ∘ (extChartAt I α).symm)
      (extChartAt I α b)) :
    chartTensor0SCovariantDerivative (I := I) (s + 1) g α (c • T) X b =
      c • chartTensor0SCovariantDerivative (I := I) (s + 1) g α T X b := by
  classical
  rw [chartTensor0SCovariantDerivative_succ,
      chartTensor0SCovariantDerivative_succ]
  have hsplit_intrinsic :
      tensor0SIntrinsicChartCLM (I := I) (s + 1) α (c • T) b (X b) =
        c • tensor0SIntrinsicChartCLM (I := I) (s + 1) α T b (X b) := by
    have hCLM := tensor0SIntrinsicChartCLM_smul_section
      (I := I) (s + 1) α c T b hT
    have := congrArg (fun L : TangentSpace I b →L[ℝ] Tensor0SSpace (s + 1) I b
                        => L (X b)) hCLM
    simpa using this
  rw [hsplit_intrinsic]
  have hsplit_slot :
      (∑ k : Fin (s + 1),
          chartTensor0SSlotCorrection (I := I) (s + 1) g α (c • T) X b k) =
        c • (∑ k : Fin (s + 1),
              chartTensor0SSlotCorrection (I := I) (s + 1) g α T X b k) := by
    have hterm :
        (∑ k : Fin (s + 1),
            chartTensor0SSlotCorrection (I := I) (s + 1) g α (c • T) X b k) =
          ∑ k : Fin (s + 1),
            c • chartTensor0SSlotCorrection (I := I) (s + 1) g α T X b k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact chartTensor0SSlotCorrection_smul (I := I) (s + 1) g α c T X b k
    rw [hterm]
    classical
    have hmap :
        c • (∑ k : Fin (s + 1),
              chartTensor0SSlotCorrection (I := I) (s + 1) g α T X b k) =
          ∑ k : Fin (s + 1),
            c • chartTensor0SSlotCorrection (I := I) (s + 1) g α T X b k := by
      have hLM := map_sum (LinearMap.lsmul ℝ (Tensor0SSpace (s + 1) I b) c)
          (fun k => chartTensor0SSlotCorrection (I := I) (s + 1) g α T X b k)
          Finset.univ
      exact hLM
    rw [hmap]
  rw [hsplit_slot]
  have hsub :
      c • (tensor0SIntrinsicChartCLM (I := I) (s + 1) α T b) (X b)
        - c • (∑ k : Fin (s + 1),
            chartTensor0SSlotCorrection (I := I) (s + 1) g α T X b k) =
      c • ((tensor0SIntrinsicChartCLM (I := I) (s + 1) α T b) (X b)
        - ∑ k : Fin (s + 1),
            chartTensor0SSlotCorrection (I := I) (s + 1) g α T X b k) :=
    ((LinearMap.lsmul ℝ (Tensor0SSpace (s + 1) I b) c).map_sub
        (tensor0SIntrinsicChartCLM (I := I) (s + 1) α T b (X b))
        (∑ k : Fin (s + 1),
            chartTensor0SSlotCorrection (I := I) (s + 1) g α T X b k)).symm
  exact hsub

end Connection
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Tensor0S/ChartTensor0SCovariantDerivative.lean ======
