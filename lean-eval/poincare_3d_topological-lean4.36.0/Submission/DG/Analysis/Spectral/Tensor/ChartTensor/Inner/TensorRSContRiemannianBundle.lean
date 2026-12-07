-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Tensor/RSTensor/BundleTrivialization/Tensor0SBundleLocalityIdentities.lean, DifferentialGeometry/Tensor/RSTensor/BundleTrivialization/TensorRSBundleLocalityIdentities.lean, DifferentialGeometry/Tensor/RSTensor/BundleTrivialization/TensorRSBundleTransition.lean, DifferentialGeometry/Analysis/Spectral/Tensor/ChartTensor/Inner/TensorRSContRiemannianBundle.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Submission.DG.Tensor.RSTensor.Defs
import Submission.DG.Tensor.Multilinear.Bundle.Fiber
import Submission.DG.Tensor.Multilinear.Bundle.Basis
import Submission.DG.Bundle.TangentSpace
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Topology.VectorBundle.Hom
import Submission.DG.Tensor.RSTensor.Norm.Operator
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.VectorBundle.Riemannian
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.Inner.InnerBridge
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.Inner.LowerAllUpperIndices
import Submission.DG.Geometry.Metric.TensorInner.TensorRS.RiemannianBundle
import Submission.DG.Geometry.Metric.TensorInner.FiberMetric.Tensor0SInnerSectionContinuity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Tensor/RSTensor/BundleTrivialization/Tensor0SBundleLocalityIdentities.lean ======
section


noncomputable section


open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Tensor

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma achart_eq_of_chartAt_eq {b b₀ : M}
    (h_chart : chartAt H b = chartAt H b₀) :
    achart H b = achart H b₀ :=
  Subtype.ext h_chart

omit [FiniteDimensional ℝ E] in
private lemma tangent_trivb₀_symmL_eq_id_of_chartAt_eq
    {b b₀ : M} (h_chart : chartAt H b = chartAt H b₀)
    (hb : b ∈ (chartAt H b₀).source) :
    (trivializationAt E (TangentSpace I) b₀).symmL ℝ b =
      (tangentSpaceModelContinuousLinearEquiv (I := I) b).symm.toContinuousLinearMap := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (𝕜 := ℝ) (I := I)
    (b₀ := b₀) (b := b) hb]
  rw [achart_eq_of_chartAt_eq (H := H) (M := M) h_chart]
  ext v
  apply (tangentBundleCore I M).coordChange_self (achart H b₀) b
  rw [tangentBundleCore_baseSet, coe_achart]
  exact hb

omit [FiniteDimensional ℝ E] in
private lemma tangent_trivb₀_clmAt_eq_id_of_chartAt_eq
    {b b₀ : M} (h_chart : chartAt H b = chartAt H b₀)
    (hb : b ∈ (chartAt H b₀).source) :
    (trivializationAt E (TangentSpace I) b₀).continuousLinearMapAt ℝ b =
      (tangentSpaceModelContinuousLinearEquiv (I := I) b).toContinuousLinearMap := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
    (𝕜 := ℝ) (I := I) (b₀ := b₀) (b := b) hb]
  rw [achart_eq_of_chartAt_eq (H := H) (M := M) h_chart]
  ext v
  apply (tangentBundleCore I M).coordChange_self (achart H b₀) b
  rw [tangentBundleCore_baseSet, coe_achart]
  exact hb

omit [FiniteDimensional ℝ E] in
private lemma tangent_trivializationAt_baseSet (b₀ : M) :
    (trivializationAt E (TangentSpace I) b₀).baseSet = (chartAt H b₀).source :=
  TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) b₀

theorem triv_continuousLinearMapAt_eq_compContinuousLinearMap
    {s : ℕ} (b₀ b : M)
    (hb : b ∈ (trivializationAt E (TangentSpace I) b₀).baseSet)
    (T : Bundle.continuousMultilinearMap ℝ s E (TangentSpace I) b) :
    ((trivializationAt
        (ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ)
        (Bundle.continuousMultilinearMap ℝ s E (TangentSpace I)) b₀).continuousLinearMapAt
          ℝ b T :
        ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) =
      T.compContinuousLinearMap
        (fun _ : Fin s => (trivializationAt E (TangentSpace I) b₀).symmL ℝ b) := by
  set e := trivializationAt
    (ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ)
    (Bundle.continuousMultilinearMap ℝ s E (TangentSpace I)) b₀ with he_def
  have hbase : b ∈ e.baseSet := hb
  have h_cLMA : (e.continuousLinearMapAt ℝ b T :
      ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) =
      (e ⟨b, T⟩).2 := by
    have h := congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hbase) T
    simpa [Bundle.Trivialization.continuousLinearMapAt_apply] using h
  rw [h_cLMA]
  apply ContinuousMultilinearMap.ext
  intro w
  change T (fun i : Fin s => (trivializationAt E (TangentSpace I) b₀).symmL ℝ b (w i)) = _
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]

theorem multilinear_trivAt_symmL_apply_eq_self_on_locality
    (s : ℕ) (b₀ : M) {b : M}
    (h_chart : chartAt H b = chartAt H b₀)
    (h_source : b ∈ (chartAt H b₀).source)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) :
    ((trivializationAt (ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ)
        (Bundle.continuousMultilinearMap ℝ s E (TangentSpace I)) b₀).symmL ℝ b T :
        ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) = T := by
  have h_base : b ∈ (trivializationAt E (TangentSpace I) b₀).baseSet := by
    rw [tangent_trivializationAt_baseSet (I := I) b₀]
    exact h_source
  have h_clmAt_id := tangent_trivb₀_clmAt_eq_id_of_chartAt_eq (I := I) (M := M)
    h_chart h_source
  rw [Bundle.continuousMultilinearMap.triv_symmL_eq_compContinuousLinearMap
    (𝕜 := ℝ) (F := E) (E := (TangentSpace I : M → Type _)) (s := s) b₀ b h_base T]
  rw [h_clmAt_id]
  apply ContinuousMultilinearMap.ext
  intro v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr

theorem multilinear_trivAt_continuousLinearMapAt_apply_eq_self_on_locality
    (s : ℕ) (b₀ : M) {b : M}
    (h_chart : chartAt H b = chartAt H b₀)
    (h_source : b ∈ (chartAt H b₀).source)
    (T : Bundle.continuousMultilinearMap ℝ s E (TangentSpace I) b) :
    ((trivializationAt (ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ)
        (Bundle.continuousMultilinearMap ℝ s E (TangentSpace I)) b₀).continuousLinearMapAt
          ℝ b T :
        ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) =
      (T : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) := by
  have h_base : b ∈ (trivializationAt E (TangentSpace I) b₀).baseSet := by
    rw [tangent_trivializationAt_baseSet (I := I) b₀]
    exact h_source
  have h_symmL_id := tangent_trivb₀_symmL_eq_id_of_chartAt_eq (I := I) (M := M)
    h_chart h_source
  rw [triv_continuousLinearMapAt_eq_compContinuousLinearMap (I := I)
    (s := s) b₀ b h_base T]
  rw [h_symmL_id]
  apply ContinuousMultilinearMap.ext
  intro v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr

theorem tensor0S_trivAt_symmL_eq_one_on_locality
    (s : ℕ) (b₀ : M) {b : M}
    (h_chart : chartAt H b = chartAt H b₀)
    (h_source : b ∈ (chartAt H b₀).source)
    (T : Tensor0SModel s ℝ E) :
    ((trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) b₀).symmL ℝ b T :
        ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) = T := by
  change (trivializationAt
      (ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ)
      (Bundle.continuousMultilinearMap ℝ s E (TangentSpace I)) b₀).symmL ℝ b T = T
  exact multilinear_trivAt_symmL_apply_eq_self_on_locality
    (s := s) (b₀ := b₀) (b := b) (h_chart := h_chart) (h_source := h_source) (T := T)

theorem tensor0S_trivAt_continuousLinearMapAt_eq_one_on_locality
    (s : ℕ) (b₀ : M) {b : M}
    (h_chart : chartAt H b = chartAt H b₀)
    (h_source : b ∈ (chartAt H b₀).source)
    (T : Tensor0SSpace s I b) :
    ((trivializationAt (Tensor0SModel s ℝ E)
        (fun y : M => Tensor0SSpace s I y) b₀).continuousLinearMapAt ℝ b T :
        ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) =
      (T : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) := by
  change (trivializationAt
      (ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ)
      (Bundle.continuousMultilinearMap ℝ s E (TangentSpace I)) b₀).continuousLinearMapAt
        ℝ b T = T
  exact multilinear_trivAt_continuousLinearMapAt_apply_eq_self_on_locality
    (s := s) (b₀ := b₀) (b := b) (h_chart := h_chart) (h_source := h_source) (T := T)

end Tensor
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Tensor/RSTensor/BundleTrivialization/Tensor0SBundleLocalityIdentities.lean ======

-- ====== begin DifferentialGeometry/Tensor/RSTensor/BundleTrivialization/TensorRSBundleLocalityIdentities.lean ======
section


noncomputable section


open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Tensor

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tensorRS_trivAt_symmL_apply_eq_self_on_locality
    (r s : ℕ) (b₀ : M) {b : M}
    (h_chart : chartAt H b = chartAt H b₀)
    (h_source : b ∈ (chartAt H b₀).source)
    (D : TensorRSModel r s ℝ E)
    (α_input : Tensor0SSpace r I b) :
    (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) b₀).symmL ℝ b D) α_input =
      (show Tensor0SSpace s I b from
        D ((show ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ from α_input))) := by
  classical
  set eRS := trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) b₀ with heRS_def
  set er := trivializationAt (Tensor0SModel r ℝ E)
    (fun y : M => Tensor0SSpace r I y) b₀ with her_def
  set es := trivializationAt (Tensor0SModel s ℝ E)
    (fun y : M => Tensor0SSpace s I y) b₀ with hes_def
  have hb_tan : b ∈ (trivializationAt E (TangentSpace I) b₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) b₀]
    exact h_source
  have hb_r : b ∈ er.baseSet := hb_tan
  have hb_s : b ∈ es.baseSet := hb_tan
  have hb_RS : b ∈ eRS.baseSet := ⟨hb_r, hb_s⟩
  have hHomSymm : (eRS.symmL ℝ b D :
      Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b) =
      (es.symmL ℝ b).comp (D.comp (er.continuousLinearMapAt ℝ b)) := by
    have h := _root_.Bundle.Pretrivialization.continuousLinearMap_symm_apply'
      (σ := RingHom.id ℝ) (F₁ := Tensor0SModel r ℝ E)
      (E₁ := fun y : M => Tensor0SSpace r I y)
      (F₂ := Tensor0SModel s ℝ E)
      (E₂ := fun y : M => Tensor0SSpace s I y)
      (e₁ := er) (e₂ := es) (b := b) hb_RS D
    rw [eRS.symmL_apply hb_RS D]
    rw [show (eRS.symm b D : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b) =
          ((_root_.Bundle.Pretrivialization.continuousLinearMap (𝕜₁ := ℝ) (𝕜₂ := ℝ)
            (σ := RingHom.id ℝ) (F₁ := Tensor0SModel r ℝ E)
            (E₁ := fun y : M => Tensor0SSpace r I y)
            (F₂ := Tensor0SModel s ℝ E)
            (E₂ := fun y : M => Tensor0SSpace s I y)
            er es).symm b D) from rfl]
    exact h
  rw [hHomSymm]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have h_r := tensor0S_trivAt_continuousLinearMapAt_eq_one_on_locality
    (I := I) (M := M) (s := r) (b₀ := b₀) (b := b)
    (h_chart := h_chart) (h_source := h_source) (T := α_input)
  have h_s := tensor0S_trivAt_symmL_eq_one_on_locality
    (I := I) (M := M) (s := s) (b₀ := b₀) (b := b)
    (h_chart := h_chart) (h_source := h_source)
    (T := D ((show ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ from α_input)))
  have h_r_id :
      (er.continuousLinearMapAt ℝ b α_input :
        ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ) =
      (show ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ from α_input) := h_r
  have h_s_id :
      (es.symmL ℝ b
          (D (show ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ from α_input)) :
        ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) =
      (show ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ from
        D (show ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ from α_input)) := h_s
  have h_inner :
      D (er.continuousLinearMapAt ℝ b α_input) =
      D (show ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ from α_input) := by
    exact congrArg D h_r_id
  rw [h_inner]
  exact h_s_id

theorem tensorRS_trivAt_continuousLinearMapAt_apply_eq_self_on_locality
    (r s : ℕ) (b₀ : M) {b : M}
    (h_chart : chartAt H b = chartAt H b₀)
    (h_source : b ∈ (chartAt H b₀).source)
    (T : TensorRSSpace r s I b)
    (D_α : Tensor0SModel r ℝ E) :
    (show Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E from
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) b₀).continuousLinearMapAt ℝ b T) D_α =
      (show ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ from
        (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T)
          (show Tensor0SSpace r I b from D_α)) := by
  classical
  set eRS := trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) b₀ with heRS_def
  set er := trivializationAt (Tensor0SModel r ℝ E)
    (fun y : M => Tensor0SSpace r I y) b₀ with her_def
  set es := trivializationAt (Tensor0SModel s ℝ E)
    (fun y : M => Tensor0SSpace s I y) b₀ with hes_def
  have hb_tan : b ∈ (trivializationAt E (TangentSpace I) b₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) b₀]
    exact h_source
  have hb_r : b ∈ er.baseSet := hb_tan
  have hb_s : b ∈ es.baseSet := hb_tan
  have hb_RS : b ∈ eRS.baseSet := ⟨hb_r, hb_s⟩
  have hcoeRS := eRS.coe_linearMapAt_of_mem (R := ℝ) hb_RS
  have hForward : (eRS.continuousLinearMapAt ℝ b T :
      Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E) =
      (es.continuousLinearMapAt ℝ b).comp
        ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T).comp
          (er.symmL ℝ b)) := by
    have h := congrFun hcoeRS T
    have h_cLMA : (eRS.continuousLinearMapAt ℝ b T :
        Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E) =
        (eRS ⟨b, T⟩).2 := by
      simpa [Bundle.Trivialization.continuousLinearMapAt_apply] using h
    rw [h_cLMA]
    rfl
  rw [hForward]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have h_r := tensor0S_trivAt_symmL_eq_one_on_locality
    (I := I) (M := M) (s := r) (b₀ := b₀) (b := b)
    (h_chart := h_chart) (h_source := h_source) (T := D_α)
  have h_s := tensor0S_trivAt_continuousLinearMapAt_eq_one_on_locality
    (I := I) (M := M) (s := s) (b₀ := b₀) (b := b)
    (h_chart := h_chart) (h_source := h_source)
    (T :=
      (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T)
        (show Tensor0SSpace r I b from D_α))
  have h_r_id :
      (er.symmL ℝ b D_α :
        ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ) =
      (show ContinuousMultilinearMap ℝ (fun _ : Fin r => E) ℝ from
        (show Tensor0SSpace r I b from D_α)) := h_r
  have h_s_id :
      (es.continuousLinearMapAt ℝ b
          ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T)
            (show Tensor0SSpace r I b from D_α)) :
        ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) =
      (show ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ from
        ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T)
          (show Tensor0SSpace r I b from D_α))) := h_s
  have h_inner :
      (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T)
          (er.symmL ℝ b D_α) =
        (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T)
          (show Tensor0SSpace r I b from D_α) :=
    congrArg (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from T) h_r_id
  rw [h_inner]
  exact h_s_id

end Tensor
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Tensor/RSTensor/BundleTrivialization/TensorRSBundleLocalityIdentities.lean ======

-- ====== begin DifferentialGeometry/Tensor/RSTensor/BundleTrivialization/TensorRSBundleTransition.lean ======
section


noncomputable section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry.Tensor

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem tensorRS_trivializationAt_continuousLinearMapAt_eq_continuousLinearEquiv_on_locality
    (r s : ℕ) (b₀ : M) {b : M}
    (h_chart : chartAt H b = chartAt H b₀)
    (h_source : b ∈ (chartAt H b₀).source) :
    ((trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) b₀).continuousLinearMapAt ℝ b :
        TensorRSSpace r s I b →L[ℝ] TensorRSModel r s ℝ E) =
      (tensorRSSpaceContinuousLinearEquiv (𝕜 := ℝ) (M := M) (I := I) r s
        b).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro T
  apply ContinuousLinearMap.ext
  intro D_α
  have h_subB := tensorRS_trivAt_continuousLinearMapAt_apply_eq_self_on_locality
    (I := I) (M := M) (r := r) (s := s) (b₀ := b₀) (b := b)
    (h_chart := h_chart) (h_source := h_source) (T := T) (D_α := D_α)
  change (((trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) b₀).continuousLinearMapAt ℝ b T)
        D_α : ContinuousMultilinearMap ℝ (fun _ : Fin s => E) ℝ) =
      (tensorRSSpaceContinuousLinearEquiv (𝕜 := ℝ) (M := M) (I := I) r s b T) D_α
  rw [h_subB]
  rfl

theorem tensorRS_trivializationAt_continuousLinearMapAt_norm_eq_on_locality
    (r s : ℕ) (b₀ : M) {b : M}
    (h_chart : chartAt H b = chartAt H b₀)
    (h_source : b ∈ (chartAt H b₀).source)
    (T : TensorRSSpace r s I b) :
    ‖((trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) b₀).continuousLinearMapAt ℝ b T :
        TensorRSModel r s ℝ E)‖ = ‖T‖ := by
  rw [tensorRS_trivializationAt_continuousLinearMapAt_eq_continuousLinearEquiv_on_locality
    (I := I) (M := M) r s b₀ h_chart h_source]
  exact tensorRSSpace_continuousLinearEquiv_norm_apply (𝕜 := ℝ) (I := I) (M := M) r s b T

theorem tensorRS_trivializationAt_continuousLinearMapAt_norm_le_coordChangeL_norm_on_locality
    (r s : ℕ) (α : M) {b₀ b : M}
    (hb_α : b ∈ (chartAt H α).source)
    (hb_b₀ : b ∈ (chartAt H b₀).source)
    (h_chart : chartAt H b = chartAt H b₀)
    (T : TensorRSSpace r s I b) :
    ‖((trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b T :
        TensorRSModel r s ℝ E)‖ ≤
      ‖((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) b₀).coordChangeL ℝ
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α) b :
            TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)‖ * ‖T‖ := by
  have hb_tan_α : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) α]
    exact hb_α
  have hb_tan_b₀ : b ∈ (trivializationAt E (TangentSpace I) b₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) b₀]
    exact hb_b₀
  have hb_α' : b ∈ (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet := ⟨hb_tan_α, hb_tan_α⟩
  have hb_b₀' : b ∈ (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) b₀).baseSet := ⟨hb_tan_b₀, hb_tan_b₀⟩
  have h_eq :
      ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b T :
          TensorRSModel r s ℝ E) =
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) b₀).coordChangeL ℝ
          (trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α) b :
              TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)
          ((trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) b₀).continuousLinearMapAt ℝ b T) := by
    set eα := trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α with heα
    set eb₀ := trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) b₀ with heb₀
    have h_cc :
        (eb₀.coordChangeL ℝ eα b : TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)
          (eb₀.continuousLinearMapAt ℝ b T) =
        eα.continuousLinearMapAt ℝ b
          (eb₀.symmL ℝ b (eb₀.continuousLinearMapAt ℝ b T)) := by
      change (eb₀.coordChangeL ℝ eα b) (eb₀.continuousLinearMapAt ℝ b T) = _
      rw [Trivialization.coordChangeL_apply _ _ ⟨hb_b₀', hb_α'⟩]
      rw [eb₀.symmL_apply hb_b₀' (eb₀.continuousLinearMapAt ℝ b T)]
      simp only [Bundle.Trivialization.continuousLinearMapAt_apply,
          Bundle.Trivialization.coe_linearMapAt_of_mem _ hb_α',
          Bundle.Trivialization.coe_linearMapAt_of_mem _ hb_b₀']
    have h_inv : eb₀.symmL ℝ b (eb₀.continuousLinearMapAt ℝ b T) = T :=
      Trivialization.symmL_continuousLinearMapAt (R := ℝ) eb₀ hb_b₀' T
    rw [h_cc, h_inv]
  have h_norm_T :
      ‖((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) b₀).continuousLinearMapAt ℝ b T :
          TensorRSModel r s ℝ E)‖ = ‖T‖ :=
    tensorRS_trivializationAt_continuousLinearMapAt_norm_eq_on_locality
      (I := I) (M := M) r s b₀ h_chart hb_b₀ T
  rw [h_eq]
  have h_le_op := ContinuousLinearMap.le_opNorm
    ((trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) b₀).coordChangeL ℝ
      (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α) b :
          TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)
    ((trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) b₀).continuousLinearMapAt ℝ b T)
  rw [h_norm_T] at h_le_op
  exact h_le_op

theorem tensorRS_trivializationAt_symmL_norm_eq_coordChangeL_norm_on_locality
    (r s : ℕ) (α : M) {b₀ b : M}
    (hb_α : b ∈ (chartAt H α).source)
    (hb_b₀ : b ∈ (chartAt H b₀).source)
    (h_chart : chartAt H b = chartAt H b₀)
    (D : TensorRSModel r s ℝ E) :
    ‖((trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).symmL ℝ b D :
        TensorRSSpace r s I b)‖ =
      ‖((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).coordChangeL ℝ
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) b₀) b :
            TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E) D‖ := by
  have hb_tan_α : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) α]
    exact hb_α
  have hb_tan_b₀ : b ∈ (trivializationAt E (TangentSpace I) b₀).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) b₀]
    exact hb_b₀
  have hb_α' : b ∈ (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) α).baseSet := ⟨hb_tan_α, hb_tan_α⟩
  have hb_b₀' : b ∈ (trivializationAt (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) b₀).baseSet := ⟨hb_tan_b₀, hb_tan_b₀⟩
  have h_apply :
      ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).coordChangeL ℝ
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) b₀) b :
            TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E) D =
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) b₀).continuousLinearMapAt ℝ b
        ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).symmL ℝ b D) := by
    change ((trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).coordChangeL ℝ
      (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) b₀) b) D =
      (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) b₀).continuousLinearMapAt ℝ b
        ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).symmL ℝ b D)
    rw [Trivialization.coordChangeL_apply _ _ ⟨hb_α', hb_b₀'⟩]
    rw [Bundle.Trivialization.continuousLinearMapAt_apply,
        Bundle.Trivialization.coe_linearMapAt_of_mem _ hb_b₀',
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).symmL_apply hb_α' D]
  have h_locality_clm :=
    tensorRS_trivializationAt_continuousLinearMapAt_eq_continuousLinearEquiv_on_locality
      (I := I) (M := M) r s b₀ h_chart hb_b₀
  have h_appl :
      (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) b₀).continuousLinearMapAt ℝ b
          ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).symmL ℝ b D) =
        (tensorRSSpaceContinuousLinearEquiv (𝕜 := ℝ) (M := M) (I := I) r s b)
          ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).symmL ℝ b D) := by
    have := congrArg (fun (f : TensorRSSpace r s I b →L[ℝ] TensorRSModel r s ℝ E) =>
        f ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).symmL ℝ b D)) h_locality_clm
    simpa using this
  have h_norm_eq :
      ‖((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).symmL ℝ b D :
          TensorRSSpace r s I b)‖ =
        ‖tensorRSSpaceContinuousLinearEquiv (𝕜 := ℝ) (M := M) (I := I) r s b
          ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).symmL ℝ b D)‖ :=
    (tensorRSSpace_continuousLinearEquiv_norm_apply (𝕜 := ℝ) (I := I) (M := M)
      r s b _).symm
  rw [h_norm_eq, h_apply, h_appl]

theorem tensorRS_coordChangeL_continuousOn (r s : ℕ) (α β : M) :
    ContinuousOn
      (fun b : M => ((trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).coordChangeL ℝ
          (trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) β) b :
              TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E))
      ((chartAt H α).source ∩ (chartAt H β).source) := by
  have h_smooth :
      ContMDiffOn I 𝓘(ℝ, TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E) ∞
        (fun b : M => ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).coordChangeL ℝ
            (trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) β) b :
                TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E))
        ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).baseSet ∩
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) β).baseSet) :=
    contMDiffOn_coordChangeL (n := (∞ : WithTop ℕ∞)) (IB := I)
      (F := TensorRSModel r s ℝ E)
      (E := fun y : M => TensorRSSpace r s I y)
      (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α)
      (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) β)
  have h_base_α : (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).baseSet =
      (chartAt H α).source := by
    change (trivializationAt E (TangentSpace I) α).baseSet ∩
        (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source
    rw [inter_self, TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) α]
  have h_base_β : (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) β).baseSet =
      (chartAt H β).source := by
    change (trivializationAt E (TangentSpace I) β).baseSet ∩
        (trivializationAt E (TangentSpace I) β).baseSet = (chartAt H β).source
    rw [inter_self, TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) β]
  rw [h_base_α, h_base_β] at h_smooth
  exact h_smooth.continuousOn

theorem tensorRS_coordChangeL_continuousAt
    (r s : ℕ) (α β x : M)
    (hxα : x ∈ (chartAt H α).source) (hxβ : x ∈ (chartAt H β).source) :
    ContinuousAt
      (fun b => ((trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).coordChangeL ℝ
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) β) b :
        TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)) x :=
  (tensorRS_coordChangeL_continuousOn (I := I) (M := M) r s α β).continuousAt
    (((chartAt H α).open_source.inter (chartAt H β).open_source).mem_nhds ⟨hxα, hxβ⟩)

end DifferentialGeometry.Tensor

end
end
-- ====== end DifferentialGeometry/Tensor/RSTensor/BundleTrivialization/TensorRSBundleTransition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/ChartTensor/Inner/TensorRSContRiemannianBundle.lean ======
section



noncomputable section


open Bundle Set IsManifold ContinuousLinearMap Bornology
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor.Tensor0SRiemannian
open DifferentialGeometry.Tensor.Tensor0SRiemannianBundle
open DifferentialGeometry.Tensor.Tensor0SInnerSectionContinuity
open DifferentialGeometry.Tensor.TensorRSRiemannian
open DifferentialGeometry.Tensor.TensorRSRiemannianBundle
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def chartInnerRSBilin
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M) :
    TensorRSModel r s ℝ E →ₗ[ℝ] TensorRSModel r s ℝ E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun T S => chartTensorInnerPointwiseRsModel
      (I := I) (M := M) g r s α b T S)
    (fun T₁ T₂ S =>
      chartTensorInnerPointwise_rs_model_add_left
        (I := I) (M := M) g r s α b T₁ T₂ S)
    (fun c T S => by
      have := chartTensorInnerPointwise_rs_model_smul_left
        (I := I) (M := M) g r s α b c T S
      simpa using this)
    (fun T S₁ S₂ =>
      chartTensorInnerPointwise_rs_model_add_right
        (I := I) (M := M) g r s α b T S₁ S₂)
    (fun c T S => by
      have := chartTensorInnerPointwise_rs_model_smul_right
        (I := I) (M := M) g r s α b c T S
      simpa using this)

@[simp] private lemma chartInnerRSBilin_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (T S : TensorRSModel r s ℝ E) :
    chartInnerRSBilin (I := I) (M := M) g r s α b T S =
      chartTensorInnerPointwiseRsModel
        (I := I) (M := M) g r s α b T S := rfl

private def chartInnerRSLinearOuter
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M) :
    TensorRSModel r s ℝ E →ₗ[ℝ] (TensorRSModel r s ℝ E →L[ℝ] ℝ) where
  toFun := fun T =>
    LinearMap.toContinuousLinearMap
      (chartInnerRSBilin (I := I) (M := M) g r s α b T)
  map_add' := fun T₁ T₂ => by
    refine ContinuousLinearMap.ext ?_
    intro S
    change chartTensorInnerPointwiseRsModel
        (I := I) (M := M) g r s α b (T₁ + T₂) S =
      chartTensorInnerPointwiseRsModel
        (I := I) (M := M) g r s α b T₁ S +
        chartTensorInnerPointwiseRsModel
          (I := I) (M := M) g r s α b T₂ S
    exact chartTensorInnerPointwise_rs_model_add_left
      (I := I) (M := M) g r s α b T₁ T₂ S
  map_smul' := fun c T => by
    refine ContinuousLinearMap.ext ?_
    intro S
    change chartTensorInnerPointwiseRsModel
        (I := I) (M := M) g r s α b (c • T) S =
      c • chartTensorInnerPointwiseRsModel
        (I := I) (M := M) g r s α b T S
    rw [chartTensorInnerPointwise_rs_model_smul_left]
    rfl

def chartTensorInnerRSCLM
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M) :
    TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (chartInnerRSLinearOuter (I := I) (M := M) g r s α b)

@[simp] lemma chartTensorInnerRSCLM_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α b : M)
    (T S : TensorRSModel r s ℝ E) :
    chartTensorInnerRSCLM (I := I) (M := M) g r s α b T S =
      chartTensorInnerPointwiseRsModel
        (I := I) (M := M) g r s α b T S := rfl


lemma chartTensorInnerRSCLM_continuousAt_of_baseSet
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {b₀ : M} (hb₀ : b₀ ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ContinuousAt
      (fun b : M => chartTensorInnerRSCLM (I := I) (M := M) g r s α b) b₀ := by
  classical
  set basis := Module.finBasis ℝ (TensorRSModel r s ℝ E) with hbasis_def
  refine continuousAt_bilin_of_basis_continuousAt
    (F := TensorRSModel r s ℝ E) (N := M) (v := basis)
    (u := fun b => chartTensorInnerRSCLM (I := I) (M := M) g r s α b)
    (x₀ := b₀) ?_
  intro i j
  have heq : (fun b : M =>
      chartTensorInnerRSCLM (I := I) (M := M) g r s α b (basis i) (basis j))
      = (fun b : M =>
        chartTensorInnerPointwiseRsModel
          (I := I) (M := M) g r s α b (basis i) (basis j)) := by
    funext b
    rw [chartTensorInnerRSCLM_apply]
  rw [heq]
  have hSmooth := chartTensorInnerPointwise_rs_model_contMDiffOn
    (I := I) (M := M) g r s α (basis i) (basis j)
  have hCont : ContinuousOn
      (fun b : M =>
        chartTensorInnerPointwiseRsModel
          (I := I) (M := M) g r s α b (basis i) (basis j))
      (trivializationAt E (TangentSpace I) α).baseSet := hSmooth.continuousOn
  have hOpen : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  exact hCont.continuousAt (hOpen.mem_nhds hb₀)


private lemma toModel_trivAt_symm_eq_chartRSTwist
    (r s : ℕ) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (v : TensorRSModel r s ℝ E) :
    Tensor0SBundle.TensorRSSpace.toModel
        (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
        ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).symm b v)
      = chartRSTwist (I := I) (M := M) α b r s v := by
  set eRS := trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) α with heRS_def
  set er := trivializationAt (Tensor0SModel r ℝ E)
    (fun y : M => Tensor0SSpace r I y) α with her_def
  set es := trivializationAt (Tensor0SModel s ℝ E)
    (fun y : M => Tensor0SSpace s I y) α with hes_def
  have hb_r : b ∈ er.baseSet := hb
  have hb_s : b ∈ es.baseSet := hb
  have hb_RS : b ∈ eRS.baseSet := ⟨hb_r, hb_s⟩
  have h_sym :
      (eRS.symm b v : Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b)
        = (es.symmL ℝ b).comp (v.comp (er.continuousLinearMapAt ℝ b)) :=
    _root_.Bundle.Pretrivialization.continuousLinearMap_symm_apply'
      (σ := RingHom.id ℝ) (F₁ := Tensor0SModel r ℝ E)
      (E₁ := fun y : M => Tensor0SSpace r I y)
      (F₂ := Tensor0SModel s ℝ E)
      (E₂ := fun y : M => Tensor0SSpace s I y)
      (e₁ := er) (e₂ := es) (b := b) hb_RS v
  refine ContinuousLinearMap.ext ?_
  intro α'
  change (Tensor0SBundle.TensorRSSpace.toModel
      (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
      (eRS.symm b v)) α' = chartRSTwist (I := I) (M := M) α b r s v α'
  have htoModel_apply :
      (Tensor0SBundle.TensorRSSpace.toModel
        (𝕜 := ℝ) (E := E) (I := I) (M := M) (r := r) (s := s) (x := b)
        (eRS.symm b v)) α' =
      Tensor0SBundle.Tensor0SSpace.toModel
        (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
        ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from eRS.symm b v)
          (Tensor0SBundle.Tensor0SSpace.ofModel
            (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := r) (x := b) α')) := by
    rfl
  rw [htoModel_apply]
  have happ :
      ((show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from eRS.symm b v)
        (Tensor0SBundle.Tensor0SSpace.ofModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := r) (x := b) α') :
            Tensor0SSpace s I b)
        = ((es.symmL ℝ b).comp (v.comp (er.continuousLinearMapAt ℝ b)))
          (Tensor0SBundle.Tensor0SSpace.ofModel
            (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := r) (x := b) α') := by
    rw [h_sym]
  rw [happ]
  simp only [ContinuousLinearMap.comp_apply]
  have h_er :
      ((er.continuousLinearMapAt ℝ b)
        (Tensor0SBundle.Tensor0SSpace.ofModel
          (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := r) (x := b) α') :
            Tensor0SModel r ℝ E) =
      α'.compContinuousLinearMap
        (fun _ : Fin r => chartTrivializationLinearMapSymm (I := I) (M := M) α b) := by
    have h := triv_continuousLinearMapAt_eq_compContinuousLinearMap
      (I := I) (M := M) (s := r) (b₀ := α) (b := b) hb_r
      (T := Tensor0SBundle.Tensor0SSpace.ofModel
        (I := I) (x := b) α')
    change
      ((trivializationAt (Tensor0SModel r ℝ E)
          (Bundle.continuousMultilinearMap ℝ r E (TangentSpace I)) α).continuousLinearMapAt
            ℝ b (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := b) α')) =
        (Tensor0SBundle.Tensor0SSpace.toModel
          (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := b) α')).compContinuousLinearMap
            (fun _ : Fin r =>
              (trivializationAt E (TangentSpace I) α).symmL ℝ b) at h
    change
      ((trivializationAt (Tensor0SModel r ℝ E)
          (Bundle.continuousMultilinearMap ℝ r E (TangentSpace I)) α).continuousLinearMapAt
            ℝ b (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := b) α')) =
        _
    have hlinear : chartTrivializationLinearMapSymm (I := I) (M := M) α b =
        (trivializationAt E (TangentSpace I) α).symmL ℝ b := by
      ext z
      exact tangentSpaceModelContinuousLinearEquiv_apply (I := I) b _
    rw [show (fun _ : Fin r ↦ chartTrivializationLinearMapSymm
        (I := I) (M := M) α b) =
        (fun _ : Fin r ↦ (trivializationAt E (TangentSpace I) α).symmL ℝ b) from
      funext (fun _ ↦ hlinear)]
    simpa only [Tensor0SBundle.Tensor0SSpace.toModel_ofModel] using h
  rw [h_er]
  set Tβ : Tensor0SModel s ℝ E :=
    v (α'.compContinuousLinearMap
        (fun _ : Fin r => chartTrivializationLinearMapSymm (I := I) (M := M) α b)) with hTβ_def
  have h_es :
      (Tensor0SBundle.Tensor0SSpace.toModel
        (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
        ((es.symmL ℝ b) (show Tensor0SSpace s I b from Tβ)) :
            Tensor0SModel s ℝ E) =
      Tβ.compContinuousLinearMap
        (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b) := by
    have h :=
      Bundle.continuousMultilinearMap.triv_symmL_eq_compContinuousLinearMap
        (𝕜 := ℝ) (B := M) (F := E) (E := (TangentSpace I : M → Type _))
        (s := s) (x₀ := α) (x := b) hb_s Tβ
    change
      Tensor0SBundle.Tensor0SSpace.toModel
          ((trivializationAt (Tensor0SModel s ℝ E)
            (Bundle.continuousMultilinearMap ℝ s E (TangentSpace I)) α).symmL
              ℝ b Tβ) =
        _ at h
    change
      Tensor0SBundle.Tensor0SSpace.toModel
          ((trivializationAt (Tensor0SModel s ℝ E)
            (Bundle.continuousMultilinearMap ℝ s E (TangentSpace I)) α).symmL
              ℝ b Tβ) =
        Tβ.compContinuousLinearMap
          (fun _ : Fin s => (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b)
    exact h
  have h_lhs_simplify :
      Tensor0SBundle.Tensor0SSpace.toModel
        (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
        ((es.symmL ℝ b) (show Tensor0SSpace s I b from Tβ)) =
        Tβ.compContinuousLinearMap
          (fun _ : Fin s => chartTrivializationLinearMap (I := I) (M := M) α b) := h_es
  change Tensor0SBundle.Tensor0SSpace.toModel
      (𝕜 := ℝ) (E := E) (I := I) (M := M) (s := s) (x := b)
      ((es.symmL ℝ b) Tβ) = chartRSTwist (I := I) (M := M) α b r s v α'
  rw [h_lhs_simplify, chartRSTwist_apply]


private lemma tensorRSRiemannianInnerCLM_at_trivAt_symm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (v w : TensorRSModel r s ℝ E) :
    tensorRSRiemannianInnerCLM (I := I) (M := M) g r s b
        ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).symm b v)
        ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).symm b w) =
      chartTensorInnerPointwiseRsModel
        (I := I) (M := M) g r s α b v w := by
  rw [tensorRSRiemannianInnerCLM_apply]
  rw [toModel_trivAt_symm_eq_chartRSTwist (I := I) (M := M) (E := E) r s α hb v]
  rw [toModel_trivAt_symm_eq_chartRSTwist (I := I) (M := M) (E := E) r s α hb w]
  exact (chartTensorInnerPointwise_rs_model_eq_tensorInnerPointwise
    (I := I) (M := M) g r s α hb v w).symm


lemma tensorRSRiemannianInnerCLM_inCoordinates_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    {b : M} (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (v w : TensorRSModel r s ℝ E) :
    ContinuousLinearMap.inCoordinates (TensorRSModel r s ℝ E)
        (fun b' : M => TensorRSSpace r s I b')
        (TensorRSModel r s ℝ E →L[ℝ] ℝ)
        (fun b' : M => TensorRSSpace r s I b' →L[ℝ] ℝ)
        α b α b
        (tensorRSRiemannianInnerCLM (I := I) (M := M) g r s b) v w =
      chartTensorInnerRSCLM (I := I) (M := M) g r s α b v w := by
  have hb' : b ∈ (trivializationAt (TensorRSModel r s ℝ E)
      (fun b' : M => TensorRSSpace r s I b') α).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hb, hb⟩
  have hb_trivR :
      b ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) α).baseSet :=
    mem_univ _
  have hb_dual :
      b ∈ (trivializationAt (TensorRSModel r s ℝ E →L[ℝ] ℝ)
        (fun b' : M => TensorRSSpace r s I b' →L[ℝ] ℝ) α).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hb', mem_univ _⟩
  rw [inCoordinates_apply_eq₂ (𝕜 := ℝ)
    (F₁ := TensorRSModel r s ℝ E) (F₂ := TensorRSModel r s ℝ E)
    (F₃ := ℝ)
    (E₁ := fun b' : M => TensorRSSpace r s I b')
    (E₂ := fun b' : M => TensorRSSpace r s I b')
    (E₃ := Bundle.Trivial M ℝ)
    (x₀ := α) (x := b)
    (ϕ := tensorRSRiemannianInnerCLM (I := I) (M := M) g r s b)
    (v := v) (w := w) hb' hb' hb_trivR]
  have h_lm_id : ∀ y : ℝ,
      (trivializationAt ℝ (Bundle.Trivial M ℝ) α).linearMapAt ℝ b y = y := by
    intro y
    have hmem : b ∈ (trivializationAt ℝ (Bundle.Trivial M ℝ) α).baseSet := mem_univ _
    rw [(trivializationAt ℝ (Bundle.Trivial M ℝ) α).coe_linearMapAt_of_mem hmem]
    rfl
  rw [h_lm_id]
  rw [tensorRSRiemannianInnerCLM_at_trivAt_symm
    (I := I) (M := M) g r s α hb v w]
  rfl


theorem tensorRSRiemannianInnerCLM_continuousOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ContinuousOn (fun b : M =>
      TotalSpace.mk' (TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E →L[ℝ] ℝ) b
        (tensorRSRiemannianInnerCLM (I := I) (M := M) g r s b))
      (chartAt H α).source := by
  have hOpen : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  rw [show (chartAt H α).source =
    (trivializationAt E (TangentSpace I) α).baseSet from
    (TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) α).symm]
  rw [ContinuousOn]
  intro b₀ hb₀
  apply ContinuousAt.continuousWithinAt
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  have hb₀_self : b₀ ∈ (trivializationAt E (TangentSpace I) b₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (F := E)
      (E := (TangentSpace I : M → Type _)) b₀
  have hOpen_b₀ : IsOpen (trivializationAt E (TangentSpace I) b₀).baseSet :=
    (trivializationAt E (TangentSpace I) b₀).open_baseSet
  have hCont_clm := chartTensorInnerRSCLM_continuousAt_of_baseSet
    (I := I) (M := M) g r s b₀ hb₀_self
  refine ContinuousAt.congr hCont_clm ?_
  have h_nhds : (trivializationAt E (TangentSpace I) b₀).baseSet ∈ 𝓝 b₀ :=
    hOpen_b₀.mem_nhds hb₀_self
  filter_upwards [h_nhds] with x hx
  refine ContinuousLinearMap.ext ?_
  intro v
  refine ContinuousLinearMap.ext ?_
  intro w
  exact (tensorRSRiemannianInnerCLM_inCoordinates_apply
    (I := I) (M := M) g r s b₀ hx v w).symm


theorem tensorRSRiemannianInnerCLM_continuous
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    Continuous (fun b : M =>
      TotalSpace.mk' (TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E →L[ℝ] ℝ) b
        (tensorRSRiemannianInnerCLM (I := I) (M := M) g r s b)) := by
  rw [continuous_iff_continuousAt]
  intro b
  have hb_source : b ∈ (chartAt H b).source := mem_chart_source H b
  have hOpen : IsOpen (chartAt H b).source := (chartAt H b).open_source
  exact (tensorRSRiemannianInnerCLM_continuousOn (I := I) (M := M) g r s b).continuousAt
    (hOpen.mem_nhds hb_source)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

namespace DifferentialGeometry.Tensor.TensorRSRiemannianBundleContinuous



open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Tensor0SRiemannian
open DifferentialGeometry.Tensor.Tensor0SRiemannianBundle
open DifferentialGeometry.Tensor.Tensor0SInnerSectionContinuity
open DifferentialGeometry.Tensor.TensorRSRiemannian
open DifferentialGeometry.Tensor.TensorRSRiemannianBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
@[reducible] def tensorRSSpaceTotalSpaceTopologicalSpace (r s : ℕ) :
    TopologicalSpace (Bundle.TotalSpace (TensorRSModel r s ℝ E)
      (TensorRSSpace r s I (M := M))) :=
  Tensor0SBundle.tensorRSBundleTopology r s
@[reducible] def tensorRSSpaceFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (TensorRSSpace r s I (M := M)) :=
  Tensor0SBundle.tensorRSBundleFiber r s
lemma tensorRSSpace_vectorBundle (r s : ℕ) :
    VectorBundle ℝ (TensorRSModel r s ℝ E) (TensorRSSpace r s I (M := M)) :=
  Tensor0SBundle.tensorRSBundle_vector r s

attribute [-instance] Bundle.continuousMultilinearMap.instNormedAddCommGroup
  Bundle.continuousMultilinearMap.instNormedSpace
  Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
instance tensorRS_isContinuousRiemannianBundle
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
    IsContinuousRiemannianBundle (TensorRSModel r s ℝ E)
      (fun b : M => TensorRSSpace r s I b) := by
  let hRiemannian : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
  let _ : (b : M) → NormedAddCommGroup (TensorRSSpace r s I b) := fun b =>
    (hRiemannian.g.toCore b).toNormedAddCommGroupOfTopology
      (hRiemannian.g.continuousAt b) (hRiemannian.g.isVonNBounded b)
  refine ⟨?_⟩
  refine ⟨fun b => tensorRSRiemannianInnerCLM (I := I) (M := M) g r s b, ?_, ?_⟩
  · exact tensorRSRiemannianInnerCLM_continuous (I := I) (M := M) g r s
  · intros b v w
    rfl

end DifferentialGeometry.Tensor.TensorRSRiemannianBundleContinuous
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/ChartTensor/Inner/TensorRSContRiemannianBundle.lean ======
