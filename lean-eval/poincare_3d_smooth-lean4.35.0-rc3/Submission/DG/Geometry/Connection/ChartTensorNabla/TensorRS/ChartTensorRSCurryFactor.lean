-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Tensor0S/Tensor0SChartParallelExtend.lean, DifferentialGeometry/Geometry/Connection/ChartTensorNabla/TensorRS/ChartTensorRSCurryFactor.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.ChartTensorNabla.Tensor0S.ChartTensor0SCovariantDerivative
import Submission.DG.Geometry.Connection.LeviCivita.Chart.Torsion
import Submission.DG.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSCovariantDerivative
import Submission.DG.Geometry.Connection.ChartTensorNabla.Tensor0S.Tensor0SIntrinsicChartCurryFactor

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Tensor0S/Tensor0SChartParallelExtend.lean ======
section



noncomputable section


open Bundle Manifold Set Filter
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

noncomputable def chartTensor0SParallelExtend
    (r : ℕ) (α b : M) (T₀ : Tensor0SSpace r I b) :
    Π b' : M, Tensor0SSpace r I b' :=
  fun b' =>
    (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).symmL ℝ b'
      ((trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt ℝ b T₀)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SParallelExtend_apply
    (r : ℕ) (α b : M) (T₀ : Tensor0SSpace r I b) (b' : M) :
    chartTensor0SParallelExtend (I := I) r α b T₀ b' =
      (trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).symmL ℝ b'
        ((trivializationAt (Tensor0SModel r ℝ E)
            (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt ℝ b T₀) := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SE_section_repr_chartTensor0SParallelExtend
    (r : ℕ) (α b : M) (T₀ : Tensor0SSpace r I b) {b' : M}
    (hb' : b' ∈ (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet) :
    tensor0SChartESectionRepr (I := I) r α
        (chartTensor0SParallelExtend (I := I) r α b T₀) b' =
      (trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt ℝ b T₀ := by
  classical
  set e := trivializationAt (Tensor0SModel r ℝ E)
    (fun y : M => Tensor0SSpace r I y) α with he_def
  unfold tensor0SChartESectionRepr chartTensor0SParallelExtend
  exact (trivializationAt (Tensor0SModel r ℝ E)
      (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt_symmL
    (R := ℝ) hb' _

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartLeviCivitaGoodSet_mem_tensor0S_baseSet
    {α x : M} (r : ℕ)
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    x ∈ (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet := by
  classical
  change x ∈ (trivializationAt E (TangentSpace I) α).baseSet
  exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hx

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SParallelExtend_repr_eventuallyEq_const
    (r : ℕ) (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (T₀ : Tensor0SSpace r I b) :
    (tensor0SChartESectionRepr (I := I) r α
        (chartTensor0SParallelExtend (I := I) r α b T₀)) ∘ (extChartAt I α).symm
      =ᶠ[𝓝 (extChartAt I α b)]
      (fun _ : E => (trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt ℝ b T₀) := by
  classical
  set e := trivializationAt (Tensor0SModel r ℝ E)
    (fun y : M => Tensor0SSpace r I y) α with he_def
  have hU_open : IsOpen e.baseSet := e.open_baseSet
  have hb_U : b ∈ e.baseSet :=
    chartLeviCivitaGoodSet_mem_tensor0S_baseSet (I := I) r hb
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
  filter_upwards [hU_preim_nhds, hint_nhds] with y hy_U _hy_int
  change tensor0SChartESectionRepr (I := I) r α
      (chartTensor0SParallelExtend (I := I) r α b T₀)
      ((extChartAt I α).symm y) =
    e.continuousLinearMapAt ℝ b T₀
  exact chartTensor0SE_section_repr_chartTensor0SParallelExtend
    (I := I) r α b T₀ hy_U

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SParallelExtend_repr_pullback_fderiv_eq_zero
    (r : ℕ) (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (T₀ : Tensor0SSpace r I b) :
    fderiv ℝ
        (tensor0SChartESectionRepr (I := I) r α
          (chartTensor0SParallelExtend (I := I) r α b T₀) ∘ (extChartAt I α).symm)
      (extChartAt I α b) = 0 := by
  classical
  have hev :=
    chartTensor0SParallelExtend_repr_eventuallyEq_const (I := I) r α hb T₀
  rw [Filter.EventuallyEq.fderiv_eq hev]
  exact fderiv_const_apply _

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SParallelExtend_repr_pullback_fderiv_apply_eq_zero
    (r : ℕ) (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (T₀ : Tensor0SSpace r I b) (w : E) :
    fderiv ℝ
        (tensor0SChartESectionRepr (I := I) r α
          (chartTensor0SParallelExtend (I := I) r α b T₀) ∘ (extChartAt I α).symm)
      (extChartAt I α b) w = 0 := by
  rw [chartTensor0SParallelExtend_repr_pullback_fderiv_eq_zero
        (I := I) r α hb T₀]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SParallelExtend_mdifferentiableAt
    (r : ℕ) (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (T₀ : Tensor0SSpace r I b) :
    letI _h_top : TopologicalSpace
        (TotalSpace (Tensor0SModel r ℝ E)
          (fun x : M => Tensor0SSpace r I x)) :=
      tensor0SBundleTopology r
    MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E))
      (fun b' : M => TotalSpace.mk'
        (Tensor0SModel r ℝ E)
        (E := fun x : M => Tensor0SSpace r I x) b'
        (chartTensor0SParallelExtend (I := I) r α b T₀ b')) b := by
  classical
  let _h_top : TopologicalSpace
      (TotalSpace (Tensor0SModel r ℝ E)
        (fun x : M => Tensor0SSpace r I x)) :=
    tensor0SBundleTopology r
  let _h_fib : FiberBundle (Tensor0SModel r ℝ E)
      (fun x : M => Tensor0SSpace r I x) :=
    tensor0SBundleFiber r
  set e := trivializationAt (Tensor0SModel r ℝ E)
    (fun y : M => Tensor0SSpace r I y) α with he_def
  have hb_base : b ∈ e.baseSet :=
    chartLeviCivitaGoodSet_mem_tensor0S_baseSet (I := I) r hb
  have hbase_open : IsOpen e.baseSet := e.open_baseSet
  have hbase_nhds : e.baseSet ∈ 𝓝 b := hbase_open.mem_nhds hb_base
  have hconst :
      (fun b' : M =>
          (e ⟨b', chartTensor0SParallelExtend (I := I) r α b T₀ b'⟩).2) =ᶠ[𝓝 b]
        (fun _ : M => e.continuousLinearMapAt ℝ b T₀) := by
    filter_upwards [hbase_nhds] with b' hb'
    have hcoe := e.coe_linearMapAt_of_mem (R := ℝ) (b := b') hb'
    have happ := congrFun hcoe
      (chartTensor0SParallelExtend (I := I) r α b T₀ b')
    change (e ⟨b', chartTensor0SParallelExtend (I := I) r α b T₀ b'⟩).2 =
      e.continuousLinearMapAt ℝ b T₀
    rw [← happ]
    change e.continuousLinearMapAt ℝ b'
        (chartTensor0SParallelExtend (I := I) r α b T₀ b') =
      e.continuousLinearMapAt ℝ b T₀
    change e.continuousLinearMapAt ℝ b'
        (e.symmL ℝ b' (e.continuousLinearMapAt ℝ b T₀)) =
      e.continuousLinearMapAt ℝ b T₀
    exact e.continuousLinearMapAt_symmL (R := ℝ) hb' _
  have hrep_diff :
      MDifferentiableAt I 𝓘(ℝ, Tensor0SModel r ℝ E)
        (fun b' : M =>
          (e ⟨b', chartTensor0SParallelExtend (I := I) r α b T₀ b'⟩).2) b :=
    (mdifferentiableAt_const (c := e.continuousLinearMapAt ℝ b T₀)).congr_of_eventuallyEq
      hconst
  exact (Trivialization.mdifferentiableAt_section_iff (IB := I) e
    (fun b' : M => chartTensor0SParallelExtend (I := I) r α b T₀ b') hb_base).mpr
    hrep_diff

end Connection
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ChartTensorNabla/Tensor0S/Tensor0SChartParallelExtend.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ChartTensorNabla/TensorRS/ChartTensorRSCurryFactor.lean ======
section



noncomputable section


open scoped Manifold ContDiff Topology
open Bundle Set DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

noncomputable def tensorPartialEval (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b)
    (w : Π b : M, Tensor0SSpace r I b) :
    Π b : M, Tensor0SSpace s I b :=
  fun b => (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b) (w b)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
@[simp] lemma tensorPartialEval_apply (r s : ℕ)
    (T : Π b : M, TensorRSSpace r s I b)
    (w : Π b : M, Tensor0SSpace r I b) (b : M) :
    tensorPartialEval (I := I) (M := M) r s T w b =
      (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b) (w b) := rfl

noncomputable def tensorRSEvalAtCLM (r s : ℕ) (D_α : Tensor0SModel r ℝ E) :
    TensorRSModel r s ℝ E →L[ℝ] Tensor0SModel s ℝ E :=
  ContinuousLinearMap.apply ℝ (Tensor0SModel s ℝ E) D_α

omit [CompleteSpace E] in
@[simp] lemma tensorRSEvalAtCLM_apply (r s : ℕ) (D_α : Tensor0SModel r ℝ E)
    (D : TensorRSModel r s ℝ E) :
    tensorRSEvalAtCLM (E := E) r s D_α D = D D_α := by
  classical
  unfold tensorRSEvalAtCLM
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem tensorRSChartE_section_repr_apply_model (r s : ℕ) (α : M)
    (T : Π b : M, TensorRSSpace r s I b) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (D : Tensor0SModel r ℝ E) :
    (tensorRSChartESectionRepr (I := I) r s α T b) D =
      (trivializationAt (Tensor0SModel s ℝ E)
          (fun y : M => Tensor0SSpace s I y) α).continuousLinearMapAt ℝ b
        ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b)
          ((trivializationAt (Tensor0SModel r ℝ E)
            (fun y : M => Tensor0SSpace r I y) α).symmL ℝ b D)) := by
  classical
  set eRS := trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) α with heRS_def
  set er := trivializationAt (Tensor0SModel r ℝ E)
    (fun y : M => Tensor0SSpace r I y) α with her_def
  set es := trivializationAt (Tensor0SModel s ℝ E)
    (fun y : M => Tensor0SSpace s I y) α with hes_def
  have hbase_RS : b ∈ eRS.baseSet := by
    change b ∈ er.baseSet ∩ es.baseSet
    refine ⟨?_, ?_⟩
    · change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
      exact hb
    · change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
      exact hb
  have hcoeRS := eRS.coe_linearMapAt_of_mem (R := ℝ) hbase_RS
  unfold tensorRSChartESectionRepr
  change (eRS.linearMapAt ℝ b (T b)) D = _
  rw [show (eRS.linearMapAt ℝ b (T b)) = (eRS ⟨b, T b⟩).2 from
        congrFun hcoeRS (T b)]
  have hHom :
      eRS ⟨b, T b⟩
        = ⟨b, ((es.continuousLinearMapAt ℝ b
            : Tensor0SSpace s I b →L[ℝ] Tensor0SModel s ℝ E).comp
              ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b).comp
                ((er.symmL ℝ b)
                  : Tensor0SModel r ℝ E →L[ℝ] Tensor0SSpace r I b)))⟩ := rfl
  rw [hHom]
  change ((es.continuousLinearMapAt ℝ b
        : Tensor0SSpace s I b →L[ℝ] Tensor0SModel s ℝ E).comp
      ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T b).comp
        ((er.symmL ℝ b)
          : Tensor0SModel r ℝ E →L[ℝ] Tensor0SSpace r I b))) D = _
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem tensorRSChartFiberFromModel_apply_at (r s : ℕ) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (D : TensorRSModel r s ℝ E) (α_input : Tensor0SSpace r I b) :
    (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
      tensorRSChartFiberFromModel (I := I) r s α b D) α_input =
      (trivializationAt (Tensor0SModel s ℝ E)
          (fun y : M => Tensor0SSpace s I y) α).symmL ℝ b
        (D ((trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt ℝ b α_input)) := by
  classical
  set eRS := trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) α with heRS_def
  set er := trivializationAt (Tensor0SModel r ℝ E)
    (fun y : M => Tensor0SSpace r I y) α with her_def
  set es := trivializationAt (Tensor0SModel s ℝ E)
    (fun y : M => Tensor0SSpace s I y) α with hes_def
  have hbase_RS : b ∈ eRS.baseSet := by
    change b ∈ er.baseSet ∩ es.baseSet
    refine ⟨?_, ?_⟩
    · change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
      exact hb
    · change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
      exact hb
  have hHomSymm : (eRS.symmL ℝ b D : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b) =
      (es.symmL ℝ b).comp (D.comp (er.continuousLinearMapAt ℝ b)) := by
    have h := _root_.Bundle.Pretrivialization.continuousLinearMap_symm_apply'
      (σ := RingHom.id ℝ) (F₁ := Tensor0SModel r ℝ E)
      (E₁ := fun y : M => Tensor0SSpace r I y)
      (F₂ := Tensor0SModel s ℝ E)
      (E₂ := fun y : M => Tensor0SSpace s I y)
      (e₁ := er) (e₂ := es) (b := b) hbase_RS D
    rw [eRS.symmL_apply hbase_RS]
    change (eRS.symm b D : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b) = _
    rw [show (eRS.symm b D : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b) =
          ((_root_.Bundle.Pretrivialization.continuousLinearMap (𝕜₁ := ℝ) (𝕜₂ := ℝ)
            (σ := RingHom.id ℝ) (F₁ := Tensor0SModel r ℝ E)
            (E₁ := fun y : M => Tensor0SSpace r I y)
            (F₂ := Tensor0SModel s ℝ E)
            (E₂ := fun y : M => Tensor0SSpace s I y)
            er es).symm b D) from rfl]
    exact h
  unfold tensorRSChartFiberFromModel
  change (eRS.symmL ℝ b D : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b) α_input = _
  rw [hHomSymm]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem tensor0SChartE_section_repr_tensorPartialEval_eq_tensorRS_repr_apply
    (r s : ℕ) (α : M) (T : Π b' : M, TensorRSSpace r s I b')
    {b : M}
    (α_input : Tensor0SSpace r I b)
    {b' : M} (hb' : b' ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    tensor0SChartESectionRepr (I := I) s α
        (tensorPartialEval (I := I) (M := M) r s T
          (chartTensor0SParallelExtend (I := I) r α b α_input)) b' =
      (tensorRSChartESectionRepr (I := I) r s α T b')
        ((trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt ℝ b α_input) := by
  classical
  set er := trivializationAt (Tensor0SModel r ℝ E)
    (fun y : M => Tensor0SSpace r I y) α with her_def
  set es := trivializationAt (Tensor0SModel s ℝ E)
    (fun y : M => Tensor0SSpace s I y) α with hes_def
  set D_α : Tensor0SModel r ℝ E := er.continuousLinearMapAt ℝ b α_input with hDα_def
  have hPE_at_b' :
      chartTensor0SParallelExtend (I := I) r α b α_input b' =
        er.symmL ℝ b' D_α := rfl
  have hLHS_unfold :
      tensor0SChartESectionRepr (I := I) s α
          (tensorPartialEval (I := I) (M := M) r s T
            (chartTensor0SParallelExtend (I := I) r α b α_input)) b' =
        es.continuousLinearMapAt ℝ b'
          ((show Tensor0SSpace r I b' →L[ℝ] Tensor0SSpace s I b' from T b')
            (chartTensor0SParallelExtend (I := I) r α b α_input b')) := by
    unfold tensor0SChartESectionRepr
    rw [tensorPartialEval_apply]
  rw [hLHS_unfold]
  rw [hPE_at_b']
  rw [tensorRSChartE_section_repr_apply_model (I := I) r s α T (b := b') hb' D_α]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem tensorPartialEval_chartPullback_eventually_eq_evalAt_chartPullback
    (r s : ℕ) (α : M) (T : Π b' : M, TensorRSSpace r s I b')
    {b : M} (α_input : Tensor0SSpace r I b)
    (hb_source : b ∈ (extChartAt I α).source)
    (hb_target : extChartAt I α b ∈ interior ((extChartAt I α).target : Set E))
    (hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    (tensor0SChartESectionRepr (I := I) s α
        (tensorPartialEval (I := I) (M := M) r s T
          (chartTensor0SParallelExtend (I := I) r α b α_input)) ∘
        (extChartAt I α).symm) =ᶠ[𝓝 (extChartAt I α b)]
      (fun y : E =>
        tensorRSEvalAtCLM (E := E) r s
            ((trivializationAt (Tensor0SModel r ℝ E)
              (fun z : M => Tensor0SSpace r I z) α).continuousLinearMapAt ℝ b α_input)
          ((tensorRSChartESectionRepr (I := I) r s α T ∘ (extChartAt I α).symm) y)) := by
  classical
  set φ := extChartAt I α
  have hU_int : interior (φ.target : Set E) ∈ 𝓝 (φ b) :=
    isOpen_interior.mem_nhds hb_target
  have hBase_open : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  have hb_inv : φ.symm (φ b) = b := φ.left_inv hb_source
  have hcont_symm : ContinuousAt φ.symm (φ b) :=
    continuousAt_extChartAt_symm' (I := I) (x := α) (x' := b) hb_source
  have hBase_pre : φ.symm ⁻¹' (trivializationAt E (TangentSpace I) α).baseSet ∈ 𝓝 (φ b) := by
    have hmem : (φ.symm (φ b)) ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [hb_inv]; exact hb_base
    exact hcont_symm.preimage_mem_nhds (hBase_open.mem_nhds hmem)
  filter_upwards [Filter.inter_mem hU_int hBase_pre] with y hy
  obtain ⟨_, hyBase⟩ := hy
  rw [Function.comp_apply, Function.comp_apply]
  rw [tensorRSEvalAtCLM_apply]
  exact tensor0SChartE_section_repr_tensorPartialEval_eq_tensorRS_repr_apply
    (I := I) r s α T (b := b) α_input (b' := φ.symm y) hyBase

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem fderiv_tensorPartialEval_chartPullback_eq_comp_evalAt
    (r s : ℕ) (α : M) (T : Π b' : M, TensorRSSpace r s I b')
    {b : M} (α_input : Tensor0SSpace r I b)
    (hb_source : b ∈ (extChartAt I α).source)
    (hb_target : extChartAt I α b ∈ interior ((extChartAt I α).target : Set E))
    (hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hT : DifferentiableAt ℝ
      (tensorRSChartESectionRepr (I := I) r s α T ∘ (extChartAt I α).symm)
      (extChartAt I α b)) :
    fderiv ℝ
        (tensor0SChartESectionRepr (I := I) s α
            (tensorPartialEval (I := I) (M := M) r s T
              (chartTensor0SParallelExtend (I := I) r α b α_input)) ∘
          (extChartAt I α).symm)
        (extChartAt I α b) =
      (tensorRSEvalAtCLM (E := E) r s
            ((trivializationAt (Tensor0SModel r ℝ E)
              (fun z : M => Tensor0SSpace r I z) α).continuousLinearMapAt ℝ b α_input)).comp
        (fderiv ℝ
          (tensorRSChartESectionRepr (I := I) r s α T ∘
            (extChartAt I α).symm)
          (extChartAt I α b)) := by
  classical
  have heq := tensorPartialEval_chartPullback_eventually_eq_evalAt_chartPullback
    (I := I) (M := M) r s α T (b := b) α_input hb_source hb_target hb_base
  rw [Filter.EventuallyEq.fderiv_eq heq]
  exact (((tensorRSEvalAtCLM (E := E) r s
      ((trivializationAt (Tensor0SModel r ℝ E)
        (fun z : M => Tensor0SSpace r I z) α).continuousLinearMapAt ℝ b α_input)).hasFDerivAt
      (x := (tensorRSChartESectionRepr (I := I) r s α T ∘
        (extChartAt I α).symm) (extChartAt I α b))).comp
    (extChartAt I α b) hT.hasFDerivAt).fderiv

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem tensorRSIntrinsicChartCLM_factor
    (r s : ℕ) (α : M)
    (T : Π b : M, TensorRSSpace r s I b)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (α_input : Tensor0SSpace r I b)
    (hT : DifferentiableAt ℝ
      (tensorRSChartESectionRepr (I := I) r s α T ∘ (extChartAt I α).symm)
      (extChartAt I α b))
    (X : Π b' : M, TangentSpace I b') :
    (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
      tensorRSIntrinsicChartCLM (I := I) r s α T b (X b)) α_input =
      tensor0SIntrinsicChartCLM (I := I) s α
          (tensorPartialEval (I := I) (M := M) r s T
            (chartTensor0SParallelExtend (I := I) r α b α_input))
          b (X b) := by
  classical
  let _h_top_rs : TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y)) :=
    tensorRSBundleTopology r s
  let _h_top_s : TopologicalSpace (TotalSpace (Tensor0SModel s ℝ E)
      (fun y : M => Tensor0SSpace s I y)) :=
    tensor0SBundleTopology s
  let _h_top_r : TopologicalSpace (TotalSpace (Tensor0SModel r ℝ E)
      (fun y : M => Tensor0SSpace r I y)) :=
    tensor0SBundleTopology r
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
  have hb_target : extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hb
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  set er := trivializationAt (Tensor0SModel r ℝ E)
    (fun y : M => Tensor0SSpace r I y) α with her_def
  set es := trivializationAt (Tensor0SModel s ℝ E)
    (fun y : M => Tensor0SSpace s I y) α with hes_def
  set D_α : Tensor0SModel r ℝ E := er.continuousLinearMapAt ℝ b α_input with hDα_def
  set w_E : E := trivToE (I := I) α b (X b) with hwE_def
  have hLHS_unfold :
      (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
        tensorRSIntrinsicChartCLM (I := I) r s α T b (X b)) α_input =
        es.symmL ℝ b
          (fderiv ℝ
            (tensorRSChartESectionRepr (I := I) r s α T ∘ (extChartAt I α).symm)
            (extChartAt I α b) w_E D_α) := by
    rw [tensorRSIntrinsicChartCLM_apply (I := I) r s α T b (X b)]
    rw [tensorRSChartFiberFromModel_apply_at (I := I) r s α hb_base
      (fderiv ℝ
        (tensorRSChartESectionRepr (I := I) r s α T ∘ (extChartAt I α).symm)
        (extChartAt I α b) (trivToE (I := I) α b (X b))) α_input]
  rw [hLHS_unfold]
  have hRHS_unfold :
      tensor0SIntrinsicChartCLM (I := I) s α
          (tensorPartialEval (I := I) (M := M) r s T
            (chartTensor0SParallelExtend (I := I) r α b α_input))
          b (X b) =
        es.symmL ℝ b
          (fderiv ℝ
            (tensor0SChartESectionRepr (I := I) s α
                (tensorPartialEval (I := I) (M := M) r s T
                  (chartTensor0SParallelExtend (I := I) r α b α_input)) ∘
              (extChartAt I α).symm)
            (extChartAt I α b) w_E) := by
    rw [tensor0SIntrinsicChartCLM_apply (I := I) s α _ b (X b)]
    rfl
  rw [hRHS_unfold]
  have hfderivEq := fderiv_tensorPartialEval_chartPullback_eq_comp_evalAt
    (I := I) (M := M) r s α T (b := b) α_input hb_source hb_target hb_base hT
  have hfderiv_at_wE :
      fderiv ℝ
          (tensor0SChartESectionRepr (I := I) s α
              (tensorPartialEval (I := I) (M := M) r s T
                (chartTensor0SParallelExtend (I := I) r α b α_input)) ∘
            (extChartAt I α).symm)
          (extChartAt I α b) w_E =
        tensorRSEvalAtCLM (E := E) r s D_α
          (fderiv ℝ
            (tensorRSChartESectionRepr (I := I) r s α T ∘
              (extChartAt I α).symm)
            (extChartAt I α b) w_E) := by
    have := congrArg (fun L : E →L[ℝ] Tensor0SModel s ℝ E => L w_E) hfderivEq
    rw [hDα_def]
    simpa only [ContinuousLinearMap.comp_apply] using this
  rw [hfderiv_at_wE]
  rw [tensorRSEvalAtCLM_apply]

end Connection
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ChartTensorNabla/TensorRS/ChartTensorRSCurryFactor.lean ======
