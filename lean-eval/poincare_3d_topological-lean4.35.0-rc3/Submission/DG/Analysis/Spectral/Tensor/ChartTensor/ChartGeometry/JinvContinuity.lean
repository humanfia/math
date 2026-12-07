-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Tensor/RSTensor/BundleTrivialization/ChartJacobianClmSmoothness.lean, DifferentialGeometry/Tensor/RSTensor/BundleTrivialization/ChartJacobianMatrixEntrySmoothness.lean, DifferentialGeometry/Analysis/Spectral/Tensor/ChartTensor/ChartGeometry/JinvContinuity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.UniqueDifferential
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Bilinear
import Submission.DG.Geometry.Metric.TensorInner.Tensor0S.Bundle.SectionRegularity
import Submission.DG.Analysis.Integration.Measure.Chart.Density

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Tensor/RSTensor/BundleTrivialization/ChartJacobianClmSmoothness.lean ======
section


noncomputable section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff

namespace DifferentialGeometry
namespace Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [Module.Finite ℝ E] in
theorem contMDiffAt_tangentTrivialization_coordChangeL_alpha_to_b0
    (α : M) {b₀ : M} (hb₀ : b₀ ∈ (chartAt H α).source) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun b : M =>
        ((trivializationAt E (TangentSpace I) b₀).continuousLinearMapAt ℝ b ∘L
          (trivializationAt E (TangentSpace I) α).symmL ℝ b
            : E →L[ℝ] E))
      b₀ := by
  classical
  have hα_source : b₀ ∈ (chartAt H α).source := hb₀
  set u := (extChartAt I α).target with hu_def
  have hf_on : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm u :=
    contMDiffOn_extChartAt_symm α
  have hyb₀ : extChartAt I α b₀ ∈ u := by
    have : extChartAt I α b₀ ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source (by simpa [extChartAt_source] using hα_source)
    simpa [u] using this
  have hf_at : ContMDiffWithinAt 𝓘(ℝ, E) I ∞
      (extChartAt I α).symm u (extChartAt I α b₀) := hf_on _ hyb₀
  have hu_uniq : UniqueMDiffOn 𝓘(ℝ, E) u := by
    have hroot : UniqueMDiffOn 𝓘(ℝ, E)
        ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' (univ : Set M)) :=
      UniqueMDiffOn.uniqueMDiffOn_target_inter
        (uniqueMDiffOn_univ : UniqueMDiffOn I (univ : Set M)) α
    have hset_eq : (extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' univ
        = (extChartAt I α).target := by
      simp
    rw [hset_eq] at hroot
    exact hroot
  have hmfderiv :
      ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
        (inTangentCoordinates 𝓘(ℝ, E) I id (extChartAt I α).symm
          (mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm u) (extChartAt I α b₀))
        u (extChartAt I α b₀) := by
    have := ContMDiffWithinAt.mfderivWithin_const (I := 𝓘(ℝ, E)) (I' := I)
      (n := ∞) (m := ∞) (f := (extChartAt I α).symm) (s := u)
      hf_at (le_refl _) hyb₀ hu_uniq
    simpa using this
  have hg : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α) (chartAt H α).source :=
    contMDiffOn_extChartAt
  have hg_at : ContMDiffWithinAt I 𝓘(ℝ, E) ∞
      (extChartAt I α) (chartAt H α).source b₀ := hg _ hα_source
  have hg_at' : ContMDiffAt I 𝓘(ℝ, E) ∞
      (extChartAt I α) b₀ :=
    hg_at.contMDiffAt ((chartAt H α).open_source.mem_nhds hα_source)
  have hg_maps : MapsTo (extChartAt I α) (chartAt H α).source u := by
    intro x hx
    have : extChartAt I α x ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source (by simpa [extChartAt_source] using hx)
    simpa [u] using this
  have hcomp_within :
      ContMDiffWithinAt I 𝓘(ℝ, E →L[ℝ] E) ∞
        (fun b : M =>
          inTangentCoordinates 𝓘(ℝ, E) I id (extChartAt I α).symm
            (mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm u)
            (extChartAt I α b₀) (extChartAt I α b))
        (chartAt H α).source b₀ :=
    hmfderiv.comp b₀ hg_at hg_maps
  have hcomp : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun b : M =>
        inTangentCoordinates 𝓘(ℝ, E) I id (extChartAt I α).symm
          (mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm u)
          (extChartAt I α b₀) (extChartAt I α b))
      b₀ :=
    hcomp_within.contMDiffAt ((chartAt H α).open_source.mem_nhds hα_source)
  refine hcomp.congr_of_eventuallyEq ?_
  have hα_open : IsOpen (chartAt H α).source := (chartAt H α).open_source
  have hb₀_open : IsOpen (chartAt H b₀).source := (chartAt H b₀).open_source
  filter_upwards [hα_open.mem_nhds hα_source,
    hb₀_open.mem_nhds (mem_chart_source H b₀)] with b hb hb₀'
  have hb_source : b ∈ (chartAt H α).source := hb
  have hb_source_b₀ : b ∈ (chartAt H b₀).source := hb₀'
  have hxs : (id (extChartAt I α b)) ∈
      (chartAt (H := E) (id ((extChartAt I α b₀) : E))).source := by
    simp [chartAt_self_eq]
  have hys : (extChartAt I α).symm (extChartAt I α b) ∈
      (chartAt H ((extChartAt I α).symm (extChartAt I α b₀))).source := by
    have hb' : (extChartAt I α).symm (extChartAt I α b) = b :=
      (extChartAt I α).left_inv (by simpa [extChartAt_source] using hb_source)
    have hb₀' : (extChartAt I α).symm (extChartAt I α b₀) = b₀ :=
      (extChartAt I α).left_inv (by simpa [extChartAt_source] using hα_source)
    rw [hb', hb₀']
    exact hb_source_b₀
  erw [inTangentCoordinates_eq (I := 𝓘(ℝ, E)) (I' := I) id
    (extChartAt I α).symm _ hxs hys]
  have hsrc_id :
      (tangentBundleCore 𝓘(ℝ, E) E).coordChange (achart E (id (extChartAt I α b₀)))
          (achart E (id (extChartAt I α b)))
          (id (extChartAt I α b)) = ContinuousLinearMap.id ℝ E :=
    tangentBundleCore_coordChange_model_space _ _ _
  have htarget_eq :
      (tangentBundleCore I M).coordChange
          (achart H ((extChartAt I α).symm (extChartAt I α b)))
          (achart H ((extChartAt I α).symm (extChartAt I α b₀)))
          ((extChartAt I α).symm (extChartAt I α b)) =
        (trivializationAt E (TangentSpace I) b₀).continuousLinearMapAt ℝ b := by
    have hb' : (extChartAt I α).symm (extChartAt I α b) = b :=
      (extChartAt I α).left_inv (by simpa [extChartAt_source] using hb_source)
    have hb₀' : (extChartAt I α).symm (extChartAt I α b₀) = b₀ :=
      (extChartAt I α).left_inv (by simpa [extChartAt_source] using hα_source)
    rw [hb', hb₀']
    exact (TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
      (b₀ := b₀) (b := b) hb_source_b₀).symm
  have hmfderiv_eq :
      mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm u (extChartAt I α b) =
        (trivializationAt E (TangentSpace I) α).symmL ℝ b := by
    have h1 : (trivializationAt E (TangentSpace I) α).symmL ℝ b =
        mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I)
          (extChartAt I α b) :=
      TangentBundle.symmL_trivializationAt hb_source
    have h2 : mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm u
          (extChartAt I α b) =
        mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (range I)
          (extChartAt I α b) := by
      have hb_target : extChartAt I α b ∈ u := hg_maps hb_source
      have hb_target' : extChartAt I α b ∈ (extChartAt I α).target := by
        simpa [u] using hb_target
      have hsubset : u ⊆ range I := by
        intro x hx
        exact extChartAt_target_subset_range α (by simpa [u] using hx)
      have h_super : range I ∈ nhdsWithin (extChartAt I α b) u :=
        Filter.mem_of_superset self_mem_nhdsWithin hsubset
      have hmdiff : MDifferentiableWithinAt 𝓘(ℝ, E) I
          (extChartAt I α).symm (range I) (extChartAt I α b) :=
        mdifferentiableWithinAt_extChartAt_symm hb_target'
      exact hmdiff.mfderivWithin_mono_of_mem_nhdsWithin
        (hu_uniq _ hb_target) h_super
    rw [h2, ← h1]
  rw [hsrc_id, hmfderiv_eq, htarget_eq]
  ext v
  rfl

omit [Module.Finite ℝ E] in
theorem contMDiffAt_tangentTrivialization_coordChangeL_b0_to_alpha
    (α : M) {b₀ : M} (hb₀ : b₀ ∈ (chartAt H α).source) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun b : M =>
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b ∘L
          (trivializationAt E (TangentSpace I) b₀).symmL ℝ b
            : E →L[ℝ] E))
      b₀ := by
  classical
  have hα_source : b₀ ∈ (chartAt H α).source := hb₀
  have hf_at : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I α) b₀ :=
    contMDiffAt_extChartAt' hα_source
  have hmfderiv :
      ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
        (inTangentCoordinates I 𝓘(ℝ, E) id (extChartAt I α)
          (mfderiv I 𝓘(ℝ, E) (extChartAt I α)) b₀) b₀ :=
    ContMDiffAt.mfderiv_const (n := ∞) (m := ∞) hf_at (le_refl _)
  refine hmfderiv.congr_of_eventuallyEq ?_
  have hα_open : IsOpen (chartAt H α).source := (chartAt H α).open_source
  have hb₀_open : IsOpen (chartAt H b₀).source := (chartAt H b₀).open_source
  filter_upwards [hα_open.mem_nhds hα_source,
    hb₀_open.mem_nhds (mem_chart_source H b₀)] with b hb hb₀'
  have hb_source : b ∈ (chartAt H α).source := hb
  have hb_source_b₀ : b ∈ (chartAt H b₀).source := hb₀'
  have hxs : (id b) ∈ (chartAt H ((id) b₀)).source := hb_source_b₀
  have hys : (extChartAt I α b) ∈
      (chartAt (H := E) ((extChartAt I α b₀) : E)).source := by
    simp [chartAt_self_eq]
  erw [inTangentCoordinates_eq (I := I) (I' := 𝓘(ℝ, E)) id (extChartAt I α)
    _ hxs hys]
  have hsrc_eq :
      (tangentBundleCore I M).coordChange (achart H (id b₀)) (achart H (id b)) (id b) =
        (trivializationAt E (TangentSpace I) b₀).symmL ℝ b :=
    (TangentBundle.symmL_trivializationAt_eq_core hb_source_b₀).symm
  have htarget_id :
      (tangentBundleCore 𝓘(ℝ, E) E).coordChange
          (achart E ((extChartAt I α) b)) (achart E ((extChartAt I α) b₀))
          ((extChartAt I α) b) = ContinuousLinearMap.id ℝ E :=
    tangentBundleCore_coordChange_model_space _ _ _
  have hmfd_eq :
      mfderiv I 𝓘(ℝ, E) (extChartAt I α) b =
        (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b :=
    (TangentBundle.continuousLinearMapAt_trivializationAt hb_source).symm
  rw [htarget_id, hmfd_eq, hsrc_eq]
  ext v
  rfl

end Tensor
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Tensor/RSTensor/BundleTrivialization/ChartJacobianClmSmoothness.lean ======

-- ====== begin DifferentialGeometry/Tensor/RSTensor/BundleTrivialization/ChartJacobianMatrixEntrySmoothness.lean ======
section


noncomputable section


open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff

namespace DifferentialGeometry
namespace Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [Module.Finite ℝ E] in
private lemma tangent_baseSet_eq (α : M) :
    (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source :=
  TangentBundle.trivializationAt_baseSet (𝕜 := ℝ) (I := I) α

omit [Module.Finite ℝ E] in
private lemma tangent_symmL_self_eq_one (α : M) :
    (trivializationAt E (TangentSpace I) α).symmL ℝ α = (1 : E →L[ℝ] E) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core
    (𝕜 := ℝ) (I := I) (b₀ := α) (b := α) (mem_chart_source H α)]
  ext v
  exact (tangentBundleCore I M).coordChange_self (achart H α) α
    (by rw [tangentBundleCore_baseSet, coe_achart]; exact mem_chart_source H α) v

omit [Module.Finite ℝ E] in
private lemma tangent_clmAt_self_eq_one (α : M) :
    (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ α =
      (1 : E →L[ℝ] E) := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
    (𝕜 := ℝ) (I := I) (b₀ := α) (b := α) (mem_chart_source H α)]
  ext v
  exact (tangentBundleCore I M).coordChange_self (achart H α) α
    (by rw [tangentBundleCore_baseSet, coe_achart]; exact mem_chart_source H α) v

omit [Module.Finite ℝ E] in
private lemma contMDiffOn_coordChangeL_tangent (α β : M) :
    ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun b : M => ((trivializationAt E (TangentSpace I) α).coordChangeL ℝ
        (trivializationAt E (TangentSpace I) β) b : E →L[ℝ] E))
      ((chartAt H α).source ∩ (chartAt H β).source) := by
  have h := contMDiffOn_coordChangeL (n := (∞ : WithTop ℕ∞)) (IB := I) (F := E)
    (E := (TangentSpace I : M → Type _))
    (trivializationAt E (TangentSpace I) α)
    (trivializationAt E (TangentSpace I) β)
  rw [tangent_baseSet_eq, tangent_baseSet_eq] at h
  exact h

omit [Module.Finite ℝ E] in
private lemma coordChangeL_apply_eq_clmAt_symmL
    (α β : M) {b : M}
    (hbα : b ∈ (chartAt H α).source) (hbβ : b ∈ (chartAt H β).source) (v : E) :
    ((trivializationAt E (TangentSpace I) α).coordChangeL ℝ
        (trivializationAt E (TangentSpace I) β) b : E →L[ℝ] E) v =
      (trivializationAt E (TangentSpace I) β).continuousLinearMapAt ℝ b
        ((trivializationAt E (TangentSpace I) α).symmL ℝ b v) := by
  have hbα' : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [tangent_baseSet_eq]; exact hbα
  have hbβ' : b ∈ (trivializationAt E (TangentSpace I) β).baseSet := by
    rw [tangent_baseSet_eq]; exact hbβ
  change ((trivializationAt E (TangentSpace I) α).coordChangeL ℝ
      (trivializationAt E (TangentSpace I) β) b) v =
    (trivializationAt E (TangentSpace I) β).continuousLinearMapAt ℝ b
      ((trivializationAt E (TangentSpace I) α).symmL ℝ b v)
  rw [Trivialization.coordChangeL_apply _ _ ⟨hbα', hbβ'⟩]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply,
      Bundle.Trivialization.coe_linearMapAt_of_mem _ hbβ',
      Bundle.Trivialization.symmL_apply _ hbα']

omit [Module.Finite ℝ E] in
theorem tangentCoordChangeL_entry_contMDiffOn
    (α β : M) (φ : E →L[ℝ] ℝ) (w : E) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun b : M => φ
        ((trivializationAt E (TangentSpace I) β).continuousLinearMapAt ℝ b
          ((trivializationAt E (TangentSpace I) α).symmL ℝ b w)))
      ((chartAt H α).source ∩ (chartAt H β).source) := by
  have hcoord := contMDiffOn_coordChangeL_tangent (I := I) α β
  have hcoord_app : ContMDiffOn I 𝓘(ℝ, E) ∞
      (fun b : M => ((trivializationAt E (TangentSpace I) α).coordChangeL ℝ
        (trivializationAt E (TangentSpace I) β) b : E →L[ℝ] E) w)
      ((chartAt H α).source ∩ (chartAt H β).source) :=
    hcoord.clm_apply contMDiffOn_const
  have hcoordj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ := φ.contMDiff
  have hwrapped : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun b : M => φ
        (((trivializationAt E (TangentSpace I) α).coordChangeL ℝ
          (trivializationAt E (TangentSpace I) β) b : E →L[ℝ] E) w))
      ((chartAt H α).source ∩ (chartAt H β).source) := by
    intro b hb
    exact (hcoordj _).contMDiffWithinAt.comp _ (hcoord_app _ hb) (mapsTo_univ _ _)
  refine hwrapped.congr ?_
  intro b ⟨hbα, hbβ⟩
  exact (congrArg φ
    (coordChangeL_apply_eq_clmAt_symmL (I := I) α β hbα hbβ w)).symm

omit [Module.Finite ℝ E] in
theorem tangentCoordChangeL_entry_contMDiffOn_swap
    (α β : M) (φ : E →L[ℝ] ℝ) (w : E) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun b : M => φ
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
          ((trivializationAt E (TangentSpace I) β).symmL ℝ b w)))
      ((chartAt H α).source ∩ (chartAt H β).source) := by
  have h := tangentCoordChangeL_entry_contMDiffOn (I := I) β α φ w
  rw [Set.inter_comm] at h
  exact h

omit [Module.Finite ℝ E] in
theorem tangentCoordChangeL_entry_contMDiffAt
    (α : M) (φ : E →L[ℝ] ℝ) (w : E)
    {b₀ : M} (hb₀ : b₀ ∈ (chartAt H α).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun b : M => φ
        ((trivializationAt E (TangentSpace I) b₀).continuousLinearMapAt ℝ b
          ((trivializationAt E (TangentSpace I) α).symmL ℝ b w)))
      b₀ := by
  have hwrapped := tangentCoordChangeL_entry_contMDiffOn (I := I) α b₀ φ w
  have hOpen : IsOpen ((chartAt H α).source ∩ (chartAt H b₀).source) :=
    (chartAt H α).open_source.inter (chartAt H b₀).open_source
  have hb₀mem : b₀ ∈ (chartAt H α).source ∩ (chartAt H b₀).source :=
    ⟨hb₀, mem_chart_source H b₀⟩
  exact (hwrapped _ hb₀mem).contMDiffAt (hOpen.mem_nhds hb₀mem)

omit [Module.Finite ℝ E] in
theorem tangentCoordChangeL_entry_eq_symmL_entry_self
    (α : M) (φ : E →L[ℝ] ℝ) (w : E)
    (b₀ : M) :
    φ
      ((trivializationAt E (TangentSpace I) b₀).continuousLinearMapAt ℝ b₀
        ((trivializationAt E (TangentSpace I) α).symmL ℝ b₀ w)) =
    φ
      ((trivializationAt E (TangentSpace I) α).symmL ℝ b₀ w) := by
  have h := tangent_clmAt_self_eq_one (I := I) b₀
  rw [h]
  rfl

omit [Module.Finite ℝ E] in
theorem tangentCoordChangeL_entry_contMDiffAt_swap
    (α : M) (φ : E →L[ℝ] ℝ) (w : E)
    {b₀ : M} (hb₀ : b₀ ∈ (chartAt H α).source) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun b : M => φ
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
          ((trivializationAt E (TangentSpace I) b₀).symmL ℝ b w)))
      b₀ := by
  have hwrapped := tangentCoordChangeL_entry_contMDiffOn_swap (I := I) α b₀ φ w
  have hOpen : IsOpen ((chartAt H α).source ∩ (chartAt H b₀).source) :=
    (chartAt H α).open_source.inter (chartAt H b₀).open_source
  have hb₀mem : b₀ ∈ (chartAt H α).source ∩ (chartAt H b₀).source :=
    ⟨hb₀, mem_chart_source H b₀⟩
  exact (hwrapped _ hb₀mem).contMDiffAt (hOpen.mem_nhds hb₀mem)

omit [Module.Finite ℝ E] in
theorem tangentCoordChangeL_entry_eq_continuousLinearMapAt_entry_self
    (α : M) (φ : E →L[ℝ] ℝ) (w : E)
    (b₀ : M) :
    φ
      ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b₀
        ((trivializationAt E (TangentSpace I) b₀).symmL ℝ b₀ w)) =
    φ
      ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b₀ w) := by
  have h := tangent_symmL_self_eq_one (I := I) b₀
  rw [h]
  rfl

end Tensor
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Tensor/RSTensor/BundleTrivialization/ChartJacobianMatrixEntrySmoothness.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/ChartTensor/ChartGeometry/JinvContinuity.lean ======
section



noncomputable section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor.Tensor0SRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [Module.Finite ℝ E] in
lemma chartJ_self (b : M) :
    (trivializationAt E (TangentSpace I) b).continuousLinearMapAt ℝ b =
      (1 : E →L[ℝ] E) := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
    (𝕜 := ℝ) (I := I) (b₀ := b) (b := b) (mem_chart_source H b)]
  ext v
  exact (tangentBundleCore I M).coordChange_self (achart H b) b
    (by rw [tangentBundleCore_baseSet, coe_achart]; exact mem_chart_source H b) v

omit [Module.Finite ℝ E] in
lemma chartJinv_self (b : M) :
    (trivializationAt E (TangentSpace I) b).symmL ℝ b = (1 : E →L[ℝ] E) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core
    (𝕜 := ℝ) (I := I) (b₀ := b) (b := b) (mem_chart_source H b)]
  ext v
  exact (tangentBundleCore I M).coordChange_self (achart H b) b
    (by rw [tangentBundleCore_baseSet, coe_achart]; exact mem_chart_source H b) v

omit [Module.Finite ℝ E] in
theorem chartJinv_wrapped_continuousAt
    (α : M) {b₀ : M} (hb₀ : b₀ ∈ (chartAt H α).source) :
    ContinuousAt
      (fun b : M =>
        ((trivializationAt E (TangentSpace I) b₀).continuousLinearMapAt ℝ b ∘L
          (trivializationAt E (TangentSpace I) α).symmL ℝ b
            : E →L[ℝ] E))
      b₀ :=
  (contMDiffAt_tangentTrivialization_coordChangeL_alpha_to_b0 (I := I) (M := M) α hb₀).continuousAt

omit [Module.Finite ℝ E] in
theorem chartJ_wrapped_continuousAt
    (α : M) {b₀ : M} (hb₀ : b₀ ∈ (chartAt H α).source) :
    ContinuousAt
      (fun b : M =>
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b ∘L
          (trivializationAt E (TangentSpace I) b₀).symmL ℝ b
            : E →L[ℝ] E))
      b₀ :=
  (contMDiffAt_tangentTrivialization_coordChangeL_b0_to_alpha (I := I) (M := M) α hb₀).continuousAt

omit [Module.Finite ℝ E] in
theorem chartJinv_wrapped_centre_eq
    (α : M) (b₀ : M) :
    ((trivializationAt E (TangentSpace I) b₀).continuousLinearMapAt ℝ b₀ ∘L
      (trivializationAt E (TangentSpace I) α).symmL ℝ b₀
        : E →L[ℝ] E) =
    chartTrivializationLinearMapSymm (I := I) (M := M) α b₀ := by
  rw [chartJ_self (I := I) (M := M) b₀]
  ext v
  rfl

omit [Module.Finite ℝ E] in
theorem chartJ_wrapped_centre_eq
    (α : M) (b₀ : M) :
    ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b₀ ∘L
      (trivializationAt E (TangentSpace I) b₀).symmL ℝ b₀
        : E →L[ℝ] E) =
    chartTrivializationLinearMap (I := I) (M := M) α b₀ := by
  rw [chartJinv_self (I := I) (M := M) b₀]
  ext v
  rfl

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/ChartTensor/ChartGeometry/JinvContinuity.lean ======
