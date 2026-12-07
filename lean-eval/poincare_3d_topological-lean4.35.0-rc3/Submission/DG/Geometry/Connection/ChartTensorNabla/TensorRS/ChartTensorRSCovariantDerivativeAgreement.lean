-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Tensor0S/ChartTensor0SLeviCivitaParallelExtend.lean, DifferentialGeometry/Geometry/Connection/ChartTensorNabla/TensorRS/ChartTensorRSCovariantDerivativeAgreement.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCurryFactor
import Submission.DG.Geometry.Connection.ChartTensorNabla.Tensor0S.ChartTensor0SCovariantDerivative
import Submission.DG.Geometry.Connection.ChartTensorNabla.Agreement.ChartTensor0SCovariantDerivativeAgreementSucc
import Submission.DG.Geometry.Connection.TensorNabla.TensorRS.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Tensor0S/ChartTensor0SLeviCivitaParallelExtend.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Tensor0SBundle


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private lemma chartTensor0SParallelExtend_zero_scalar_pullback_eventuallyEq
    (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (T₀ : Tensor0SSpace 0 I b) :
    (fun b' : M =>
        (show ContinuousMultilinearMap ℝ
            (fun _ : Fin 0 => TangentSpace I b') ℝ from
          chartTensor0SParallelExtend (I := I) 0 α b T₀ b')
          (fun i : Fin 0 => Fin.elim0 i)) ∘ (extChartAt I α).symm
      =ᶠ[𝓝 (extChartAt I α b)]
      (fun _ : E =>
        ((trivializationAt (Tensor0SModel 0 ℝ E)
            (fun y : M => Tensor0SSpace 0 I y) α).continuousLinearMapAt ℝ b T₀)
          (fun i : Fin 0 => Fin.elim0 i)) := by
  classical
  have hpull :=
    chartTensor0SParallelExtend_repr_eventuallyEq_const (I := I) (r := 0) α hb T₀
  set e := trivializationAt (Tensor0SModel 0 ℝ E)
    (fun y : M => Tensor0SSpace 0 I y) α with he_def
  have hU_open : IsOpen e.baseSet := e.open_baseSet
  have hb_U : b ∈ e.baseSet :=
    chartLeviCivitaGoodSet_mem_tensor0S_baseSet (I := I) (r := 0) hb
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
  have hb_int : extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hb
  have hint_open : IsOpen (interior ((extChartAt I α).target : Set E)) :=
    isOpen_interior
  have hsymm_cont : ContinuousAt (extChartAt I α).symm (extChartAt I α b) :=
    continuousAt_extChartAt_symm' hb_source
  have hU_preim_nhds :
      (extChartAt I α).symm ⁻¹' e.baseSet ∈ 𝓝 (extChartAt I α b) := by
    apply hsymm_cont.preimage_mem_nhds
    have hxφ_inv : (extChartAt I α).symm (extChartAt I α b) = b :=
      (extChartAt I α).left_inv hb_source
    rw [hxφ_inv]
    exact hU_open.mem_nhds hb_U
  have hint_nhds : interior ((extChartAt I α).target : Set E) ∈
      𝓝 (extChartAt I α b) :=
    hint_open.mem_nhds hb_int
  filter_upwards [hU_preim_nhds, hint_nhds, hpull] with y hy_U _hy_int hy_repr
  set b' : M := (extChartAt I α).symm y with hb'_def
  have hb'_U : b' ∈ e.baseSet := hy_U
  change (show ContinuousMultilinearMap ℝ
        (fun _ : Fin 0 => TangentSpace I b') ℝ from
      chartTensor0SParallelExtend (I := I) 0 α b T₀ b')
      (fun i : Fin 0 => Fin.elim0 i) =
    (e.continuousLinearMapAt ℝ b T₀) (fun i : Fin 0 => Fin.elim0 i)
  have happly :=
    tensor0SChartE_section_repr_apply_tuple (I := I) (n := 0) α
      (T := chartTensor0SParallelExtend (I := I) 0 α b T₀) hb'_U
      (fun i : Fin 0 => Fin.elim0 i)
  have htuple_eq :
      (fun i : Fin 0 => trivFromE (I := I) α b' (Fin.elim0 i)) =
        (fun i : Fin 0 => Fin.elim0 i) := by
    funext i; exact i.elim0
  rw [htuple_eq] at happly
  rw [← happly]
  change (tensor0SChartESectionRepr (I := I) 0 α
        (chartTensor0SParallelExtend (I := I) 0 α b T₀) b')
      (fun i : Fin 0 => Fin.elim0 i) =
    (e.continuousLinearMapAt ℝ b T₀) (fun i : Fin 0 => Fin.elim0 i)
  rw [show tensor0SChartESectionRepr (I := I) 0 α
        (chartTensor0SParallelExtend (I := I) 0 α b T₀) b' =
      e.continuousLinearMapAt ℝ b T₀ from hy_repr]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma chartTensor0SParallelExtend_zero_scalar_apply
    (α : M) {b b' : M} (T₀ : Tensor0SSpace 0 I b)
    (hb' : b' ∈ (trivializationAt (Tensor0SModel 0 ℝ E)
        (fun y : M => Tensor0SSpace 0 I y) α).baseSet) :
    (show ContinuousMultilinearMap ℝ
        (fun _ : Fin 0 => TangentSpace I b') ℝ from
      chartTensor0SParallelExtend (I := I) 0 α b T₀ b')
        (fun i : Fin 0 => Fin.elim0 i) =
      ((trivializationAt (Tensor0SModel 0 ℝ E)
          (fun y : M => Tensor0SSpace 0 I y) α).continuousLinearMapAt ℝ b T₀)
        (fun i : Fin 0 => Fin.elim0 i) := by
  classical
  have hb'_tan : b' ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    change b' ∈ (trivializationAt (Tensor0SModel 0 ℝ E)
      (fun y : M => Tensor0SSpace 0 I y) α).baseSet
    exact hb'
  have happly :=
    tensor0SChartE_section_repr_apply_tuple (I := I) (n := 0) α
      (T := chartTensor0SParallelExtend (I := I) 0 α b T₀) hb'_tan
      (fun i : Fin 0 => Fin.elim0 i)
  have htuple_eq :
      (fun i : Fin 0 => trivFromE (I := I) α b' (Fin.elim0 i)) =
        (fun i : Fin 0 => Fin.elim0 i) := by
    funext i; exact i.elim0
  rw [htuple_eq] at happly
  rw [← happly]
  have hrepr := chartTensor0SE_section_repr_chartTensor0SParallelExtend
    (I := I) 0 α b T₀ hb'
  change (tensor0SChartESectionRepr (I := I) 0 α
        (chartTensor0SParallelExtend (I := I) 0 α b T₀) b')
      (fun i : Fin 0 => Fin.elim0 i) =
    ((trivializationAt (Tensor0SModel 0 ℝ E)
        (fun y : M => Tensor0SSpace 0 I y) α).continuousLinearMapAt ℝ b T₀)
      (fun i : Fin 0 => Fin.elim0 i)
  rw [hrepr]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma chartTensor0SParallelExtend_zero_scalar_mdifferentiableAt
    (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (T₀ : Tensor0SSpace 0 I b) :
    MDifferentiableAt I 𝓘(ℝ)
      (fun b' : M =>
        (show ContinuousMultilinearMap ℝ
            (fun _ : Fin 0 => TangentSpace I b') ℝ from
          chartTensor0SParallelExtend (I := I) 0 α b T₀ b')
          (fun i : Fin 0 => Fin.elim0 i)) b := by
  classical
  set e := trivializationAt (Tensor0SModel 0 ℝ E)
    (fun y : M => Tensor0SSpace 0 I y) α with he_def
  have hb_U : b ∈ e.baseSet :=
    chartLeviCivitaGoodSet_mem_tensor0S_baseSet (I := I) (r := 0) hb
  have hbase_nhds : e.baseSet ∈ 𝓝 b := e.open_baseSet.mem_nhds hb_U
  set c : ℝ := (e.continuousLinearMapAt ℝ b T₀)
    (fun i : Fin 0 => Fin.elim0 i) with hc_def
  have hev :
      (fun b' : M =>
        (show ContinuousMultilinearMap ℝ
            (fun _ : Fin 0 => TangentSpace I b') ℝ from
          chartTensor0SParallelExtend (I := I) 0 α b T₀ b')
          (fun i : Fin 0 => Fin.elim0 i)) =ᶠ[𝓝 b] (fun _ : M => c) := by
    filter_upwards [hbase_nhds] with b' hb'_U
    exact chartTensor0SParallelExtend_zero_scalar_apply
      (I := I) α (b := b) (b' := b') T₀ hb'_U
  exact (mdifferentiableAt_const).congr_of_eventuallyEq hev

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma chartTensor0SParallelExtend_zero_scalar_mfderiv_eq_zero
    (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (T₀ : Tensor0SSpace 0 I b) (v : TangentSpace I b) :
    mvfderiv (I := I) (fun b' : M =>
      Tensor0SSpace.eval
        (chartTensor0SParallelExtend (I := I) 0 α b T₀ b')
        (fun i : Fin 0 => Fin.elim0 i)) b v = 0 := by
  classical
  set φ := extChartAt I α
  set scalarFn : M → ℝ := fun b' : M =>
    Tensor0SSpace.eval
      (chartTensor0SParallelExtend (I := I) 0 α b T₀ b')
      (fun i : Fin 0 => Fin.elim0 i)
  have hev : scalarFn ∘ φ.symm =ᶠ[𝓝 (φ b)]
      (fun _ : E =>
        ((trivializationAt (Tensor0SModel 0 ℝ E)
            (fun y : M => Tensor0SSpace 0 I y) α).continuousLinearMapAt ℝ b T₀)
          (fun i : Fin 0 => Fin.elim0 i)) :=
    chartTensor0SParallelExtend_zero_scalar_pullback_eventuallyEq
      (I := I) α hb T₀
  have hb_source_chart : b ∈ (chartAt H α).source :=
    chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hb
  have hb_target_int : φ b ∈ interior (φ.target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hb
  have hFderiv : fderiv ℝ (scalarFn ∘ φ.symm) (φ b) = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hev]
    exact fderiv_const_apply _
  have hscalarFn_at : MDifferentiableAt I 𝓘(ℝ) scalarFn b :=
    chartTensor0SParallelExtend_zero_scalar_mdifferentiableAt
      (I := I) α hb T₀
  have hkey := mfderiv_scalar_eq_chart_fderiv (I := I) α scalarFn (x := b)
    hb_source_chart hb_target_int hscalarFn_at v
  rw [hkey, hFderiv]
  rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chartTensor0SCovariantDerivative_chartTensor0SParallelExtend_zero
    (g : SmoothRiemannianMetric I M) (α : M)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (T₀ : Tensor0SSpace 0 I b)
    (X : Π b' : M, TangentSpace I b') :
    chartTensor0SCovariantDerivative (I := I) 0 g α
        (chartTensor0SParallelExtend (I := I) 0 α b T₀) X b =
      - (∑ k : Fin 0,
          chartTensor0SSlotCorrection (I := I) 0 g α
            (chartTensor0SParallelExtend (I := I) 0 α b T₀) X b k) := by
  classical
  have hRHS_zero :
      (∑ k : Fin 0,
        chartTensor0SSlotCorrection (I := I) 0 g α
          (chartTensor0SParallelExtend (I := I) 0 α b T₀) X b k) =
      (0 : Tensor0SSpace 0 I b) := by
    apply Finset.sum_of_isEmpty
  rw [hRHS_zero, neg_zero]
  apply tensor0SSpace_ext
  intro m
  change Tensor0SSpace.eval
      (chartTensor0SCovariantDerivative (I := I) 0 g α
        (chartTensor0SParallelExtend (I := I) 0 α b T₀) X b) m =
    Tensor0SSpace.eval (0 : Tensor0SSpace 0 I b) m
  have hm : m = (fun i : Fin 0 => Fin.elim0 i) := by
    funext i; exact i.elim0
  rw [hm]
  rw [chartTensor0SCovariantDerivative_zero_apply (I := I) g α
      (chartTensor0SParallelExtend (I := I) 0 α b T₀) X b
      (fun i : Fin 0 => Fin.elim0 i)]
  rw [Tensor0SSpace.eval_zero]
  exact chartTensor0SParallelExtend_zero_scalar_mfderiv_eq_zero
    (I := I) α hb T₀ (X b)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private lemma tensor0SIntrinsicChartCLM_chartTensor0SParallelExtend_eq_zero
    (r : ℕ) (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (T₀ : Tensor0SSpace r I b) :
    tensor0SIntrinsicChartCLM (I := I) r α
        (chartTensor0SParallelExtend (I := I) r α b T₀) b = 0 := by
  classical
  unfold tensor0SIntrinsicChartCLM
  rw [chartTensor0SParallelExtend_repr_pullback_fderiv_eq_zero
      (I := I) r α hb T₀]
  ext v
  simp

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem chartTensor0SCovariantDerivative_chartTensor0SParallelExtend_succ
    (g : SmoothRiemannianMetric I M) (s : ℕ) (α : M)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (T₀ : Tensor0SSpace (s + 1) I b)
    (X : Π b' : M, TangentSpace I b') :
    chartTensor0SCovariantDerivative (I := I) (s + 1) g α
        (chartTensor0SParallelExtend (I := I) (s + 1) α b T₀) X b =
      - (∑ k : Fin (s + 1),
          chartTensor0SSlotCorrection (I := I) (s + 1) g α
            (chartTensor0SParallelExtend (I := I) (s + 1) α b T₀) X b k) := by
  classical
  rw [chartTensor0SCovariantDerivative_succ (I := I) s g α
      (chartTensor0SParallelExtend (I := I) (s + 1) α b T₀) X b]
  have hintr : tensor0SIntrinsicChartCLM (I := I) (s + 1) α
      (chartTensor0SParallelExtend (I := I) (s + 1) α b T₀) b (X b) = 0 := by
    rw [tensor0SIntrinsicChartCLM_chartTensor0SParallelExtend_eq_zero
      (I := I) (s + 1) α hb T₀]
    rfl
  rw [hintr]
  rw [zero_sub]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem chartTensor0SCovariantDerivative_chartTensor0SParallelExtend
    (g : SmoothRiemannianMetric I M) (r : ℕ) (α : M)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (T₀ : Tensor0SSpace r I b)
    (X : Π b' : M, TangentSpace I b') :
    chartTensor0SCovariantDerivative (I := I) r g α
        (chartTensor0SParallelExtend (I := I) r α b T₀) X b =
      - (∑ k : Fin r,
          chartTensor0SSlotCorrection (I := I) r g α
            (chartTensor0SParallelExtend (I := I) r α b T₀) X b k) := by
  classical
  match r with
  | 0 =>
      exact chartTensor0SCovariantDerivative_chartTensor0SParallelExtend_zero
        (I := I) g α hb T₀ X
  | s + 1 =>
      exact chartTensor0SCovariantDerivative_chartTensor0SParallelExtend_succ
        (I := I) g s α hb T₀ X

end Connection
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Tensor0S/ChartTensor0SLeviCivitaParallelExtend.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ChartTensorNabla/TensorRS/ChartTensorRSCovariantDerivativeAgreement.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Tensor0SBundle


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private lemma tensorSectionMDiffAt_tensorPartialEval
    (r s : ℕ) (α : M) (T : Π b' : M, TensorRSSpace r s I b')
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (α_input : Tensor0SSpace r I b)
    (hT_at :
      letI _h_top : TopologicalSpace
          (TotalSpace (TensorRSModel r s ℝ E)
            (fun x : M => TensorRSSpace r s I x)) :=
        tensorRSBundleTopology r s
      MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
        (fun y : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun z : M => TensorRSSpace r s I z) y (T y)) b) :
    TensorSectionMDiffAt (I := I) s
      (tensorPartialEval (I := I) (M := M) r s T
        (chartTensor0SParallelExtend (I := I) r α b α_input)) b := by
  classical
  unfold TensorSectionMDiffAt
  let _h_top_s : TopologicalSpace
      (TotalSpace (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)) :=
    tensor0SBundleTopology s
  have hW_at :
      MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E))
        (fun y : M => TotalSpace.mk' (Tensor0SModel r ℝ E)
          (E := fun z : M => Tensor0SSpace r I z) y
          (chartTensor0SParallelExtend (I := I) r α b α_input y)) b :=
    chartTensor0SParallelExtend_mdifferentiableAt (I := I) r α hb α_input
  exact MDifferentiableAt.clm_bundle_apply (𝕜 := ℝ)
    (F₁ := Tensor0SModel r ℝ E) (F₂ := Tensor0SModel s ℝ E)
    (E₁ := fun x : M => Tensor0SSpace r I x)
    (E₂ := fun x : M => Tensor0SSpace s I x)
    (IM := I) (IB := I)
    (b := id) (ϕ := fun y : M => T y)
    (v := fun y : M => chartTensor0SParallelExtend (I := I) r α b α_input y)
    hT_at hW_at

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma chartTensor0SParallelExtend_at_self
    (r : ℕ) (α : M) {b : M}
    (hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (α_input : Tensor0SSpace r I b) :
    chartTensor0SParallelExtend (I := I) r α b α_input b = α_input := by
  classical
  have hb_base_tensor : b ∈ (trivializationAt (Tensor0SModel r ℝ E)
      (fun y : M => Tensor0SSpace r I y) α).baseSet := by
    change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
    exact hb_base
  change (trivializationAt (Tensor0SModel r ℝ E)
      (fun y : M => Tensor0SSpace r I y) α).symmL ℝ b
    ((trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt ℝ b α_input) =
    α_input
  exact (trivializationAt (Tensor0SModel r ℝ E)
      (fun y : M => Tensor0SSpace r I y) α).symmL_continuousLinearMapAt
    (R := ℝ) hb_base_tensor α_input

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma chartTensor0SSlotCorrection_chartTensor0SParallelExtend_eq
    (r : ℕ) (g : SmoothRiemannianMetric I M) (α : M)
    (X : Π b' : M, TangentSpace I b') {b : M}
    (hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (α_input : Tensor0SSpace r I b) (k : Fin r) :
    chartTensor0SSlotCorrection (I := I) r g α
        (chartTensor0SParallelExtend (I := I) r α b α_input) X b k =
      tensorSlotSubstCLM (I := I) r b
        (fun i : Fin r => if i = k
            then chartLeviCivitaParallelCLM (I := I) g α b X
            else ContinuousLinearMap.id ℝ (TangentSpace I b)) α_input := by
  classical
  apply tensor0SSpace_ext
  intro m
  change Tensor0SSpace.eval
      (chartTensor0SSlotCorrection (I := I) r g α
        (chartTensor0SParallelExtend (I := I) r α b α_input) X b k) m =
    Tensor0SSpace.eval
      (tensorSlotSubstCLM (I := I) r b
        (fun i : Fin r => if i = k
          then chartLeviCivitaParallelCLM (I := I) g α b X
          else ContinuousLinearMap.id ℝ (TangentSpace I b)) α_input) m
  rw [chartTensor0SSlotCorrection_apply (I := I) r g α
    (chartTensor0SParallelExtend (I := I) r α b α_input) X b k m]
  rw [chartTensor0SParallelExtend_at_self (I := I) r α (b := b) hb_base α_input]
  rw [tensorSlotSubstCLM_apply (I := I) r b
      (fun i : Fin r => if i = k
          then chartLeviCivitaParallelCLM (I := I) g α b X
          else ContinuousLinearMap.id ℝ (TangentSpace I b))
      α_input m]
  rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma tensorRSInputSlotCorrection_eq_compose_chartTensor0SSlotCorrection
    (r s : ℕ) (g : SmoothRiemannianMetric I M) (α : M)
    (T : Π b' : M, TensorRSSpace r s I b')
    (X : Π b' : M, TangentSpace I b') {b : M}
    (hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (α_input : Tensor0SSpace r I b) (k : Fin r) :
    (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
        (chartTensor0SSlotCorrection (I := I) r g α
          (chartTensor0SParallelExtend (I := I) r α b α_input) X b k) =
      (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
        chartTensorRSInputSlotCorrection (I := I) r s g α T X b k) α_input := by
  classical
  rw [chartTensor0SSlotCorrection_chartTensor0SParallelExtend_eq
    (I := I) r g α X (b := b) hb_base α_input k]
  unfold chartTensorRSInputSlotCorrection
  rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma chartTensor0SSlotCorrection_partialEval_eq_chartTensorRSOutputSlotCorrection
    (r s : ℕ) (g : SmoothRiemannianMetric I M) (α : M)
    (T : Π b' : M, TensorRSSpace r s I b')
    (X : Π b' : M, TangentSpace I b') {b : M}
    (hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (α_input : Tensor0SSpace r I b) (l : Fin s)
    (m : Fin s → TangentSpace I b) :
    Tensor0SSpace.eval
      (chartTensor0SSlotCorrection (I := I) s g α
        (tensorPartialEval (I := I) (M := M) r s T
          (chartTensor0SParallelExtend (I := I) r α b α_input)) X b l) m =
      Tensor0SSpace.eval
        (chartTensorRSOutputSlotCorrection (I := I) r s g α T X b l α_input) m := by
  classical
  rw [chartTensor0SSlotCorrection_apply (I := I) s g α
    (tensorPartialEval (I := I) (M := M) r s T
      (chartTensor0SParallelExtend (I := I) r α b α_input)) X b l m]
  have hPE_at_b :
      chartTensor0SParallelExtend (I := I) r α b α_input b = α_input :=
    chartTensor0SParallelExtend_at_self (I := I) r α (b := b) hb_base α_input
  change Tensor0SSpace.eval
      (T b (chartTensor0SParallelExtend (I := I) r α b α_input b))
        (fun i : Fin s => _) = _
  rw [hPE_at_b]
  rw [chartTensorRSOutputSlotCorrection_apply (I := I) r s g α T X b l
    α_input m]
  rfl

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartTensorRSCovariantDerivative_eq_abstract_on_chartLeviCivitaGoodSet
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T :
      letI _h_top : TopologicalSpace
          (TotalSpace (TensorRSModel r s ℝ E)
            (fun x : M => TensorRSSpace r s I x)) :=
        tensorRSBundleTopology r s
      letI _h_fib : FiberBundle (TensorRSModel r s ℝ E)
          (fun x : M => TensorRSSpace r s I x) :=
        tensorRSBundleFiber r s
      Cₛ^∞⟮I; TensorRSModel r s ℝ E,
        fun b => TensorRSSpace r s I b⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    chartTensorRSCovariantDerivative (I := I) r s g α T.toFun X.toFun b =
      TensorRSNabla.tensorRSCovariantDerivative I M r s
          (LeviCivita (I := I) g) T.toFun b (X.toFun b) := by
  classical
  let _h_top : TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x)) :=
    tensorRSBundleTopology r s
  let _h_fib : FiberBundle (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) :=
    tensorRSBundleFiber r s
  have hT_at :
      MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E))
        (fun b' : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
          (E := fun x : M => TensorRSSpace r s I x) b' (T.toFun b')) b :=
    T.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hX_at :
      MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun b' : M => TotalSpace.mk' E
          (E := fun x : M => TangentSpace I x) b' (X.toFun b')) b :=
    X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hT_pull :
      DifferentiableAt ℝ
        (tensorRSChartESectionRepr (I := I) r s α T.toFun ∘ (extChartAt I α).symm)
        (extChartAt I α b) := by
    set e := trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α with he_def
    have hb_base_rs : b ∈ e.baseSet := by
      change b ∈ ((trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).baseSet) ∩
        ((trivializationAt (Tensor0SModel s ℝ E)
          (fun y : M => Tensor0SSpace s I y) α).baseSet)
      refine ⟨?_, ?_⟩
      · change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
        exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
      · change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
        exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
    have hα_repr_diff : MDifferentiableAt I 𝓘(ℝ, TensorRSModel r s ℝ E)
        (fun b' : M => (e ⟨b', T.toFun b'⟩).2) b :=
      (Trivialization.mdifferentiableAt_section_iff (IB := I)
        (e := e) T.toFun hb_base_rs).mp hT_at
    have hα_repr_eq : ∀ {b' : M}, b' ∈ e.baseSet →
        (e ⟨b', T.toFun b'⟩).2 =
          tensorRSChartESectionRepr (I := I) r s α T.toFun b' := by
      intro b' hb'
      unfold tensorRSChartESectionRepr
      have hcoe := e.coe_linearMapAt_of_mem (R := ℝ) (b := b') hb'
      have happ := congrFun hcoe (T.toFun b')
      exact happ.symm
    have hbase_open : IsOpen e.baseSet := e.open_baseSet
    have hbase_nhds : e.baseSet ∈ 𝓝 b := hbase_open.mem_nhds hb_base_rs
    have h_funeq :
        tensorRSChartESectionRepr (I := I) r s α T.toFun =ᶠ[𝓝 b]
        (fun b' : M => (e ⟨b', T.toFun b'⟩).2) := by
      filter_upwards [hbase_nhds] with b' hb' using (hα_repr_eq hb').symm
    have hrepr_α_diff : MDifferentiableAt I 𝓘(ℝ, TensorRSModel r s ℝ E)
        (tensorRSChartESectionRepr (I := I) r s α T.toFun) b :=
      hα_repr_diff.congr_of_eventuallyEq h_funeq
    have hb_source : b ∈ (chartAt H α).source :=
      chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hb
    have hb_int : extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) :=
      chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hb
    have hpb := mdifferentiableAt_iff_source_of_mem_source (I := I)
      (E' := TensorRSModel r s ℝ E) (I' := 𝓘(ℝ, TensorRSModel r s ℝ E)) (x := α)
      (f := tensorRSChartESectionRepr (I := I) r s α T.toFun) hb_source
    have hwithin := hpb.mp hrepr_α_diff
    have htgt_subset : (extChartAt I α).target ⊆ range I :=
      extChartAt_target_subset_range α
    have hint_open : IsOpen (interior ((extChartAt I α).target : Set E)) :=
      isOpen_interior
    have hrange_nhds : range I ∈ 𝓝 (extChartAt I α b) :=
      Filter.mem_of_superset (hint_open.mem_nhds hb_int)
        (interior_subset.trans htgt_subset)
    rw [mdifferentiableWithinAt_iff_differentiableWithinAt] at hwithin
    exact hwithin.differentiableAt hrange_nhds
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  apply ContinuousLinearMap.ext
  intro α_input
  set w : Π b' : M, Tensor0SSpace r I b' :=
    chartTensor0SParallelExtend (I := I) r α b α_input with hw_def
  have hw_at :
      MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E))
        (fun y : M => TotalSpace.mk' (Tensor0SModel r ℝ E)
          (E := fun z : M => Tensor0SSpace r I z) y (w y)) b :=
    chartTensor0SParallelExtend_mdifferentiableAt (I := I) r α hb α_input
  have hwb_eq : w b = α_input :=
    chartTensor0SParallelExtend_at_self (I := I) r α (b := b) hb_base α_input
  have hPartialEval_at : TensorSectionMDiffAt (I := I) s
      (tensorPartialEval (I := I) (M := M) r s T.toFun w) b :=
    tensorSectionMDiffAt_tensorPartialEval (I := I) r s α T.toFun hb α_input
      hT_at
  have hRHS_psi :=
    TensorRSNabla.tensorRSCovariantDerivative_apply_of_mdifferentiableAt
      (I := I) (M := M) r s (LeviCivita (I := I) g) T.toFun w X.toFun
      (x := b) hT_at hw_at hX_at
  rw [hwb_eq] at hRHS_psi
  rw [hRHS_psi]
  have hpartialEval_def :
      (fun y : M =>
        (show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace s I y from T.toFun y)
          (w y)) =
        tensorPartialEval (I := I) (M := M) r s T.toFun w := by
    funext y; rfl
  rw [hpartialEval_def]
  have hLayerB_first :
      Tensor0SNabla.tensor0SCovariantDerivative I M s (LeviCivita (I := I) g)
        (tensorPartialEval (I := I) (M := M) r s T.toFun w) b (X.toFun b) =
      chartTensor0SCovariantDerivative (I := I) s g α
        (tensorPartialEval (I := I) (M := M) r s T.toFun w) X.toFun b := by
    rcases s with _ | n
    · exact (chartTensor0SCovariantDerivative_eq_abstract_zero (I := I) g α
            (tensorPartialEval (I := I) (M := M) r 0 T.toFun w) X.toFun (b := b)).symm
    · exact (chartTensor0SCovariantDerivative_eq_abstract_succ_of_mdifferentiableAt
            (I := I) (M := M) g α n
            (tensorPartialEval (I := I) (M := M) r (n + 1) T.toFun w)
            X.toFun hb hPartialEval_at hX_at).symm
  rw [hLayerB_first]
  have hLayerB_second :
      Tensor0SNabla.tensor0SCovariantDerivative I M r (LeviCivita (I := I) g) w b
        (X.toFun b) =
      chartTensor0SCovariantDerivative (I := I) r g α w X.toFun b := by
    rcases r with _ | n
    · exact (chartTensor0SCovariantDerivative_eq_abstract_zero (I := I) g α
            w X.toFun (b := b)).symm
    · have hw_at_n : TensorSectionMDiffAt (I := I) (n + 1) w b := by
        unfold TensorSectionMDiffAt
        exact hw_at
      exact (chartTensor0SCovariantDerivative_eq_abstract_succ_of_mdifferentiableAt
            (I := I) (M := M) g α n w X.toFun hb hw_at_n hX_at).symm
  rw [hLayerB_second]
  rw [chartTensor0SCovariantDerivative_chartTensor0SParallelExtend
      (I := I) g r α hb α_input X.toFun]
  have h_T_neg_sum :
      (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T.toFun b)
        (-(∑ k : Fin r,
          chartTensor0SSlotCorrection (I := I) r g α w X.toFun b k)) =
      - ∑ k : Fin r,
        (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T.toFun b)
          (chartTensor0SSlotCorrection (I := I) r g α w X.toFun b k) := by
    rw [map_neg]
    rw [map_sum (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
      T.toFun b)]
  rw [h_T_neg_sum]
  have h_input_id : ∀ k : Fin r,
      (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T.toFun b)
        (chartTensor0SSlotCorrection (I := I) r g α w X.toFun b k) =
      (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
        chartTensorRSInputSlotCorrection (I := I) r s g α T.toFun X.toFun b k)
        α_input := fun k =>
    tensorRSInputSlotCorrection_eq_compose_chartTensor0SSlotCorrection
      (I := I) r s g α T.toFun X.toFun (b := b) hb_base α_input k
  have h_input_sum :
      (∑ k : Fin r,
        (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T.toFun b)
          (chartTensor0SSlotCorrection (I := I) r g α w X.toFun b k)) =
      ∑ k : Fin r,
        (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
          chartTensorRSInputSlotCorrection (I := I) r s g α T.toFun X.toFun b k)
          α_input :=
    Finset.sum_congr rfl (fun k _ => h_input_id k)
  rw [h_input_sum]
  apply tensor0SSpace_ext
  intro m
  change Tensor0SSpace.eval
      (chartTensorRSCovariantDerivative (I := I) r s g α T.toFun X.toFun b α_input) m =
    Tensor0SSpace.eval
      (chartTensor0SCovariantDerivative (I := I) s g α
        (tensorPartialEval (I := I) (M := M) r s T.toFun w) X.toFun b
      - - ∑ k : Fin r,
        chartTensorRSInputSlotCorrection (I := I) r s g α T.toFun X.toFun b k
          α_input) m
  rw [chartTensorRSCovariantDerivative_apply (I := I) r s g α T.toFun X.toFun b
      α_input m]
  have hCMLM_subtract :
      Tensor0SSpace.eval
        (chartTensor0SCovariantDerivative (I := I) s g α
          (tensorPartialEval (I := I) (M := M) r s T.toFun w) X.toFun b
        - - ∑ k : Fin r,
          chartTensorRSInputSlotCorrection (I := I) r s g α T.toFun X.toFun b k
            α_input) m =
      Tensor0SSpace.eval
        (chartTensor0SCovariantDerivative (I := I) s g α
          (tensorPartialEval (I := I) (M := M) r s T.toFun w) X.toFun b) m
      + ∑ k : Fin r,
        Tensor0SSpace.eval
          (chartTensorRSInputSlotCorrection (I := I) r s g α T.toFun X.toFun b k
            α_input) m := by
    rw [sub_neg_eq_add]
    rw [Tensor0SSpace.eval_add, Tensor0SSpace.eval_sum]
  rw [hCMLM_subtract]
  have h_chart0S_decomp :
      Tensor0SSpace.eval
        (chartTensor0SCovariantDerivative (I := I) s g α
          (tensorPartialEval (I := I) (M := M) r s T.toFun w) X.toFun b) m =
      Tensor0SSpace.eval
        (tensorRSIntrinsicChartCLM (I := I) r s α T.toFun b (X.toFun b) α_input) m
      - ∑ l : Fin s,
          Tensor0SSpace.eval
            (chartTensorRSOutputSlotCorrection (I := I) r s g α T.toFun X.toFun b l
              α_input) m := by
    rcases s with _ | n
    · simp only [Finset.sum_empty, Finset.univ_eq_empty, sub_zero]
      have hm_empty : m = fun i : Fin 0 => Fin.elim0 i := by
        funext i; exact i.elim0
      rw [hm_empty]
      rw [chartTensor0SCovariantDerivative_zero_apply (I := I) g α
          (tensorPartialEval (I := I) (M := M) r 0 T.toFun w) X.toFun b
          (fun i : Fin 0 => Fin.elim0 i)]
      have hCurryFactor :=
        tensorRSIntrinsicChartCLM_factor
          (I := I) r 0 α T.toFun (b := b) hb α_input hT_pull X.toFun
      have hRank0_raw :=
        tensor0SIntrinsicChartCLM_zero_apply_empty_eq_mfderiv
          (I := I) α (tensorPartialEval (I := I) (M := M) r 0 T.toFun w)
          hb hPartialEval_at (X.toFun b)
      rw [← hRank0_raw]
      rw [hCurryFactor]
    · rw [chartTensor0SCovariantDerivative_succ_apply (I := I) n g α
          (tensorPartialEval (I := I) (M := M) r (n + 1) T.toFun w) X.toFun b m]
      have hCurryFactor :=
        tensorRSIntrinsicChartCLM_factor
          (I := I) r (n + 1) α T.toFun (b := b) hb α_input hT_pull X.toFun
      have hCurryFactor_at_m :
          Tensor0SSpace.eval
            (tensor0SIntrinsicChartCLM (I := I) (n + 1) α
              (tensorPartialEval (I := I) (M := M) r (n + 1) T.toFun w) b
              (X.toFun b)) m =
          Tensor0SSpace.eval
            (tensorRSIntrinsicChartCLM (I := I) r (n + 1) α T.toFun b (X.toFun b)
              α_input) m := by
        have hCurryFactor_w :
            tensorRSIntrinsicChartCLM (I := I) r (n + 1) α T.toFun b (X.toFun b)
                α_input =
              tensor0SIntrinsicChartCLM (I := I) (n + 1) α
                (tensorPartialEval (I := I) (M := M) r (n + 1) T.toFun w) b
                (X.toFun b) := by
          simpa [hw_def] using hCurryFactor
        exact congrArg (fun A : Tensor0SSpace (n + 1) I b =>
          Tensor0SSpace.eval A m) hCurryFactor_w.symm
      rw [hCurryFactor_at_m]
      have h_slot_l_id : ∀ l : Fin (n + 1),
          Tensor0SSpace.eval
            (chartTensor0SSlotCorrection (I := I) (n + 1) g α
              (tensorPartialEval (I := I) (M := M) r (n + 1) T.toFun w)
              X.toFun b l) m =
          Tensor0SSpace.eval
            (chartTensorRSOutputSlotCorrection (I := I) r (n + 1) g α T.toFun
              X.toFun b l α_input) m := fun l =>
        chartTensor0SSlotCorrection_partialEval_eq_chartTensorRSOutputSlotCorrection
          (I := I) (M := M) r (n + 1) g α T.toFun X.toFun (b := b) hb_base
          α_input l m
      have h_slot_sum :
          (∑ l : Fin (n + 1),
              Tensor0SSpace.eval
                (chartTensor0SSlotCorrection (I := I) (n + 1) g α
                  (tensorPartialEval (I := I) (M := M) r (n + 1) T.toFun w)
                  X.toFun b l) m) =
          ∑ l : Fin (n + 1),
            Tensor0SSpace.eval
              (chartTensorRSOutputSlotCorrection (I := I) r (n + 1) g α T.toFun
                X.toFun b l α_input) m :=
        Finset.sum_congr rfl (fun l _ => h_slot_l_id l)
      rw [h_slot_sum]
  rw [h_chart0S_decomp]
  abel

end Connection
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ChartTensorNabla/TensorRS/ChartTensorRSCovariantDerivativeAgreement.lean ======
