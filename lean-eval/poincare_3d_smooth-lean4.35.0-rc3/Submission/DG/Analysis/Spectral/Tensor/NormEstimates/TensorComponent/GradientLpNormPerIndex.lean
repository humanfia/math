-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/NormEstimates/Gradient/ChartBound.lean, DifferentialGeometry/Analysis/Spectral/Tensor/NormEstimates/Gradient/PartitionOfUnityWeightedBound.lean, DifferentialGeometry/Analysis/Spectral/Tensor/NormEstimates/TensorComponent/GradientLpNormPerIndex.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Operator.Gradient.Basic
import Submission.DG.Analysis.Integration.Measure.Riemannian.Basic
import Submission.DG.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentSobolevBound
import Submission.DG.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentSobolevPointwise
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry.GoodSetMeasure
import Submission.DG.Analysis.Spectral.Tensor.Variational.H1Compl
import Submission.DG.Analysis.Spectral.Tensor.NormEstimates.TensorComponent.GradientL2Atoms.Basic
import Submission.DG.Analysis.Spectral.Tensor.TrivProj.ChartTwistIdentity
import Submission.DG.Analysis.Elliptic.TensorRegularity.CovariantDerivativeBounds.SlotCorrection.Kernel
import Submission.DG.Analysis.Sobolev.Intrinsic.Equivalence.IntrinsicToChart.GradientProduct
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/NormEstimates/Gradient/ChartBound.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

section CompactBound

variable [CompactSpace M]

private lemma tsupport_chartAtlasPOU_isCompact (α : M) :
    IsCompact (tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
  isClosed_tsupport _ |>.isCompact

omit [CompactSpace M] in
private lemma tsupport_chartAtlasPOU_subset_chartSource (α : M) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆
      (chartAt H α).source := by
  intro x hx
  exact (chartAtlasPOU_isSubordinate I M) α hx

theorem exists_chartInvGramMatrix_l1Sum_sup_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ M_Ginv : ℝ, 0 ≤ M_Ginv ∧
      ∀ b : M, b ∈ tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        chartInvGramMatrixL1Sum (I := I) (M := M) g α b ≤ M_Ginv := by
  classical
  set K : Set M := tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) with hK
  have hK_compact : IsCompact K :=
    tsupport_chartAtlasPOU_isCompact (I := I) (M := M) α
  have hK_subset : K ⊆ (chartAt H α).source :=
    tsupport_chartAtlasPOU_subset_chartSource (I := I) (M := M) α
  have h_cont : ContinuousOn
      (chartInvGramMatrixL1Sum (I := I) (M := M) g α) K :=
    (chartInvGramMatrix_l1Sum_continuousOn (I := I) (M := M) g α).mono hK_subset
  by_cases hK_ne : K.Nonempty
  · obtain ⟨b_max, _hb_max_mem, hb_max_isMax⟩ :=
      hK_compact.exists_isMaxOn hK_ne h_cont
    refine ⟨max (chartInvGramMatrixL1Sum (I := I) (M := M) g α b_max) 0,
            le_max_right _ _, ?_⟩
    intro b hb
    have h_le_max : chartInvGramMatrixL1Sum (I := I) (M := M) g α b ≤
        chartInvGramMatrixL1Sum (I := I) (M := M) g α b_max := hb_max_isMax hb
    exact h_le_max.trans (le_max_left _ _)
  · refine ⟨0, le_refl 0, ?_⟩
    intro b hb
    exact (hK_ne ⟨b, hb⟩).elim

end CompactBound

section VanishOutsidePou

variable [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]

omit [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private lemma tensorChartComponentScalar_eventuallyEq_zero_of_notMem_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∉ tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :
    tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx =ᶠ[𝓝 b]
      (fun _ : M => (0 : ℝ)) := by
  classical
  set K : Set M := tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) with hK_def
  have hK_closed : IsClosed K := isClosed_tsupport _
  have h_open_compl : IsOpen Kᶜ := hK_closed.isOpen_compl
  have hb_compl : b ∈ Kᶜ := hb
  have h_mem : Kᶜ ∈ 𝓝 b := h_open_compl.mem_nhds hb_compl
  refine Filter.eventually_of_mem h_mem ?_
  intro y hy
  have hy_notin : y ∉ K := hy
  have hy_notin_support : y ∉ Function.support
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) := by
    intro h_in
    exact hy_notin (subset_tsupport _ h_in)
  have h_rho_zero : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) y = 0 := by
    by_contra h_ne
    exact hy_notin_support h_ne
  change tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx y = 0
  unfold tensorChartComponentScalar tensorChartComponentPou
  rw [h_rho_zero, zero_mul]

omit [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private lemma gradFun_tensorChartComponentScalar_eq_zero_of_notMem_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∉ tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :
    gradFun (I := I) g
        (tensorChartComponentScalar (I := I) (M := M)
          g r s S α Idx Jdx) b = (0 : TangentSpace I b) :=
  gradFun_eq_zero_of_eventuallyEq_zero (I := I) g
    (tensorChartComponentScalar_eventuallyEq_zero_of_notMem_pouTsupport
      (I := I) (M := M) g r s S α Idx Jdx hb)

omit [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
theorem sqrt_g_inner_gradFun_tensorChartComponentScalar_eq_zero_outside_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∉ tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :
    Real.sqrt
        (g.inner b
          (gradFun (I := I) g
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx) b)
          (gradFun (I := I) g
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx) b)) = 0 := by
  have h_grad_zero :
      gradFun (I := I) g
          (tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx) b = (0 : TangentSpace I b) :=
    gradFun_tensorChartComponentScalar_eq_zero_of_notMem_pouTsupport
      (I := I) (M := M) g r s S α Idx Jdx hb
  rw [h_grad_zero]
  have h_inner_zero : g.inner b
      (0 : TangentSpace I b) (0 : TangentSpace I b) = 0 := by
    rw [map_zero]
  rw [h_inner_zero, Real.sqrt_zero]

end VanishOutsidePou

section LeibnizChartPartial

variable [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]


omit [Module.Finite ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private lemma scalarOnE_mul_pointwise (α : M) (f g : M → ℝ) :
    scalarOnE (I := I) α (fun x : M => f x * g x) =
      (fun y : E => scalarOnE (I := I) α f y * scalarOnE (I := I) α g y) := by
  funext y
  unfold scalarOnE
  rfl

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless]
    [NeZero (Module.finrank ℝ E)] in
private lemma scalarOnE_tensorChartComponentRaw_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (scalarOnE (I := I) α
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx))
      (extChartAt I α).target := by
  classical
  have hraw_on :
      ContMDiffOn I (𝓘(ℝ, ℝ)) ∞
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)
        ((chartAt H α).source) :=
    tensorChartComponentRaw_contMDiffOn_chart_source
      (I := I) (M := M) g r s S α Idx Jdx
  have hsrc_eq : (chartAt H α).source = (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
  have hraw_on' :
      ContMDiffOn I (𝓘(ℝ, ℝ)) ∞
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)
        ((extChartAt I α).source) := by
    rw [← hsrc_eq]; exact hraw_on
  have hsymm :
      ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
        (extChartAt I α).target := contMDiffOn_extChartAt_symm (I := I) α
  have hsymm_maps :
      Set.MapsTo (extChartAt I α).symm
        (extChartAt I α).target (extChartAt I α).source := fun _ hy =>
    (extChartAt I α).map_target hy
  have hcomp :
      ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, ℝ)) ∞
        ((tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) ∘
          (extChartAt I α).symm)
        (extChartAt I α).target :=
    hraw_on'.comp hsymm hsymm_maps
  exact hcomp.contDiffOn

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [NeZero (Module.finrank ℝ E)] in
private lemma differentiableAt_scalarOnE_tensorChartComponentRaw
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {z : E} (hz : z ∈ (extChartAt I α).target) :
    DifferentiableAt ℝ
      (scalarOnE (I := I) α
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)) z := by
  classical
  have h_smooth :=
    scalarOnE_tensorChartComponentRaw_contDiffOn
      (I := I) (M := M) g r s S α Idx Jdx
  have h_open : IsOpen ((extChartAt I α).target) :=
    isOpen_extChartAt_target (I := I) α
  have h_within :
      ContDiffWithinAt ℝ ∞
        (scalarOnE (I := I) α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx))
        (extChartAt I α).target z := h_smooth z hz
  have h_at :
      ContDiffAt ℝ ∞
        (scalarOnE (I := I) α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)) z :=
    h_within.contDiffAt (h_open.mem_nhds hz)
  exact h_at.differentiableAt (by simp)

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] in
private lemma differentiableAt_scalarOnE_chartAtlasPOU
    (α : M) {z : E} (hz : z ∈ (extChartAt I α).target) :
    DifferentiableAt ℝ
      (scalarOnE (I := I) α
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) z := by
  classical
  have hPOU_smooth : ContMDiff I (𝓘(ℝ, ℝ)) ∞
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) :=
    (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff
  have h_smooth :
      ContDiffOn ℝ ∞
        (scalarOnE (I := I) α
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))
        (extChartAt I α).target :=
    scalarOnE_contDiffOn (I := I) α hPOU_smooth
  have h_open : IsOpen ((extChartAt I α).target) :=
    isOpen_extChartAt_target (I := I) α
  have h_within :
      ContDiffWithinAt ℝ ∞
        (scalarOnE (I := I) α
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))
        (extChartAt I α).target z := h_smooth z hz
  have h_at :
      ContDiffAt ℝ ∞
        (scalarOnE (I := I) α
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) z :=
    h_within.contDiffAt (h_open.mem_nhds hz)
  exact h_at.differentiableAt (by simp)

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] in
theorem partialDeriv_scalarOnE_tensorChartComponentScalar_leibniz
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ (chartAt H α).source)
    (k : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
      (scalarOnE (I := I) α
        (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx))
      (extChartAt I α b) =
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
        (scalarOnE (I := I) α
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))
        (extChartAt I α b) *
      scalarOnE (I := I) α
        (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)
        (extChartAt I α b) +
    scalarOnE (I := I) α
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)
        (extChartAt I α b) *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
        (scalarOnE (I := I) α
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx))
        (extChartAt I α b) := by
  classical
  set ρ : M → ℝ :=
    fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x with hρ_def
  set raw : M → ℝ :=
    tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx with hraw_def
  set z : E := extChartAt I α b with hz_def
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hb
  have hz_target : z ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hb_source
  have h_scalar_eq :
      tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx =
        (fun x : M => ρ x * raw x) := by
    funext x
    show tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx x =
        ρ x * raw x
    unfold tensorChartComponentScalar tensorChartComponentPou
    rfl
  have h_scalarOnE_prod :
      scalarOnE (I := I) α
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) =
        (fun y : E => scalarOnE (I := I) α ρ y * scalarOnE (I := I) α raw y) := by
    rw [h_scalar_eq]
    exact scalarOnE_mul_pointwise (I := I) α ρ raw
  have hρ_diff : DifferentiableAt ℝ (scalarOnE (I := I) α ρ) z :=
    differentiableAt_scalarOnE_chartAtlasPOU (I := I) (M := M) α hz_target
  have hraw_diff : DifferentiableAt ℝ (scalarOnE (I := I) α raw) z :=
    differentiableAt_scalarOnE_tensorChartComponentRaw
      (I := I) (M := M) g r s S α Idx Jdx hz_target
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  rw [h_scalarOnE_prod]
  have h_fderiv_mul :
      fderiv ℝ
          (fun y : E => scalarOnE (I := I) α ρ y * scalarOnE (I := I) α raw y) z =
        scalarOnE (I := I) α ρ z • fderiv ℝ (scalarOnE (I := I) α raw) z +
          scalarOnE (I := I) α raw z • fderiv ℝ (scalarOnE (I := I) α ρ) z :=
    fderiv_fun_mul hρ_diff hraw_diff
  rw [h_fderiv_mul]
  rw [add_apply,
      smul_apply, smul_apply]
  simp only [smul_eq_mul]
  ring

end LeibnizChartPartial

section PointwiseGradientBound

variable [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]


open DifferentialGeometry.Tensor0SBundle

omit [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
private lemma scalarOnE_chartAtlasPOU_abs_le_one (α : M) (y : E) :
    |scalarOnE (I := I) α
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) y| ≤ 1 := by
  classical
  set x : M := (extChartAt I α).symm y
  have h_nn : 0 ≤ ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x :=
    (chartAtlasPOU I M).nonneg α x
  have h_le : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x ≤ 1 :=
    (chartAtlasPOU I M).le_one α x
  have h_val :
      scalarOnE (I := I) α
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) y =
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x := rfl
  rw [h_val, abs_of_nonneg h_nn]
  exact h_le

omit [CompactSpace M] [NeZero (Module.finrank ℝ E)] in
private lemma sum_sq_partialDeriv_scalarOnE_chartAtlasPOU_continuousOn
    (α : M) :
    ContinuousOn (fun y : E =>
        ∑ k : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
            (scalarOnE (I := I) α
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y) ^ 2)
      (extChartAt I α).target := by
  classical
  have h_smooth :
      ContDiffOn ℝ ∞
        (scalarOnE (I := I) α
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))
        (extChartAt I α).target :=
    scalarOnE_contDiffOn (I := I) α
      (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff
  have h_fderiv_cont : ContinuousOn
      (fun y : E => fderiv ℝ (scalarOnE (I := I) α
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y)
      (extChartAt I α).target :=
    h_smooth.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target (I := I) α)
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  refine continuousOn_finsetSum _ ?_
  intro k _
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  have h_eval_cont :
      Continuous (fun L : E →L[ℝ] ℝ => L ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)) :=
    continuous_id.clm_apply continuous_const
  exact (h_eval_cont.comp_continuousOn h_fderiv_cont).pow 2

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_sum_sq_partialDeriv_scalarOnE_chartAtlasPOU_sup
    (α : M) :
    ∃ M_dρ : ℝ, 0 ≤ M_dρ ∧
      ∀ b : M, b ∈ tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ∑ k : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
            (scalarOnE (I := I) α
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))
            (extChartAt I α b)) ^ 2 ≤ M_dρ := by
  classical
  set K : Set M := tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) with hK_def
  have hK_compact : IsCompact K :=
    tsupport_chartAtlasPOU_isCompact (I := I) (M := M) α
  have hK_subset_chartSource : K ⊆ (chartAt H α).source :=
    tsupport_chartAtlasPOU_subset_chartSource (I := I) (M := M) α
  have hK_subset_extSource : K ⊆ (extChartAt I α).source := by
    intro x hx
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact hK_subset_chartSource hx
  have h_ext_cont_on_K : ContinuousOn (extChartAt I α) K :=
    (continuousOn_extChartAt (I := I) α).mono hK_subset_extSource
  set K' : Set E := (extChartAt I α) '' K with hK'_def
  have hK'_compact : IsCompact K' :=
    hK_compact.image_of_continuousOn h_ext_cont_on_K
  have hK'_subset_target : K' ⊆ (extChartAt I α).target := by
    rintro y ⟨x, hx_in_K, hx_eq⟩
    rw [← hx_eq]
    exact (extChartAt I α).map_source (hK_subset_extSource hx_in_K)
  have h_cont_on_K' : ContinuousOn (fun y : E =>
        ∑ k : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
            (scalarOnE (I := I) α
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y) ^ 2) K' :=
    (sum_sq_partialDeriv_scalarOnE_chartAtlasPOU_continuousOn
      (I := I) (M := M) α).mono hK'_subset_target
  by_cases hK'_ne : K'.Nonempty
  · obtain ⟨y_max, _hy_max_mem, hy_max_isMax⟩ :=
      hK'_compact.exists_isMaxOn hK'_ne h_cont_on_K'
    refine ⟨max (∑ k : Fin (Module.finrank ℝ E),
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
                (scalarOnE (I := I) α
                  ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y_max) ^ 2)
            0, le_max_right _ _, ?_⟩
    intro b hb
    have hb_in_K' : extChartAt I α b ∈ K' := ⟨b, hb, rfl⟩
    have h_le_max := hy_max_isMax hb_in_K'
    exact h_le_max.trans (le_max_left _ _)
  · refine ⟨0, le_refl 0, ?_⟩
    intro b hb
    have hb_in_K' : extChartAt I α b ∈ K' := ⟨b, hb, rfl⟩
    exact (hK'_ne ⟨_, hb_in_K'⟩).elim

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless]
    [NeZero (Module.finrank ℝ E)] in
private lemma chartBasisVecFiber_eq_trivFromE_chartModelBasis
    (α : M) (k : Fin (Module.finrank ℝ E)) (b : M) :
    DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b =
      trivFromE (I := I) α b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) := rfl

private lemma sq_add_le_two_mul_sq_add_sq_local (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h : (a + b) ^ 2 + (a - b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by ring
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  linarith

omit [NeZero (Module.finrank ℝ E)] in
private theorem g_inner_gradFun_tensorChartComponentScalar_le_const_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)) (b : M),
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        g.inner b
          (gradFun (I := I) g
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx) b)
          (gradFun (I := I) g
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx) b) ≤
          C * ((∑ k : Fin (Module.finrank ℝ E),
                ‖(trivializationAt (TensorRSModel r s ℝ E)
                    (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                      ℝ b
                  (chartTensorRSCovariantDerivative (I := I) r s g α
                    (fun b' => S.toSection b')
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b)‖ ^ 2)
              + (∑ k : Fin (Module.finrank ℝ E),
                ‖(trivializationAt (TensorRSModel r s ℝ E)
                    (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                      ℝ b
                  (- (∑ i : Fin r,
                      chartTensorRSInputSlotCorrection (I := I) r s g α
                        (fun b' => S.toSection b')
                        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
                    + (∑ l : Fin s,
                        chartTensorRSOutputSlotCorrection (I := I) r s g α
                          (fun b' => S.toSection b')
                          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l))‖ ^ 2)
              + (scalarOnE (I := I) α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s S α Idx Jdx) (extChartAt I α b)) ^ 2) := by
  classical
  obtain ⟨M_Ginv, hM_Ginv_nn, hM_Ginv_le⟩ :=
    exists_chartInvGramMatrix_l1Sum_sup_on_pouTsupport (I := I) (M := M) g α
  obtain ⟨M_dρ, hM_dρ_nn, hM_dρ_le⟩ :=
    exists_sum_sq_partialDeriv_scalarOnE_chartAtlasPOU_sup (I := I) (M := M) α
  set C_proj : ℝ := chartComponentProjectionUniformBound (E := E) r s
    with hC_proj_def
  have hC_proj_nn : 0 ≤ C_proj :=
    chartComponentProjectionUniformBound_nonneg (E := E) r s
  set C : ℝ := max (max (2 * M_Ginv * M_dρ) (4 * M_Ginv * C_proj ^ 2)) 0
    with hC_def
  have hC_nn : 0 ≤ C := le_max_right _ _
  have h_coef1_le_C : 2 * M_Ginv * M_dρ ≤ C := by
    rw [hC_def]; exact le_max_of_le_left (le_max_left _ _)
  have h_coef2_le_C : 4 * M_Ginv * C_proj ^ 2 ≤ C := by
    rw [hC_def]; exact le_max_of_le_left (le_max_right _ _)
  refine ⟨C, hC_nn, ?_⟩
  intro S Idx Jdx b hb
  set z : E := extChartAt I α b with hz_def
  have hb_chart_source : b ∈ (chartAt H α).source :=
    tsupport_chartAtlasPOU_subset_chartSource (I := I) (M := M) α hb
  have hb_goodSet : b ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α,
        extChartAt_source_eq_chartAt_source (I := I)]
    exact hb_chart_source
  have hu_mdiff_at : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b :=
    ((tensorChartComponentScalar_contMDiff (I := I) (M := M)
        g r s S α Idx Jdx).contMDiffAt).mdifferentiableAt (by simp)
  set Tcov : Fin (Module.finrank ℝ E) → ℝ := fun k =>
    ‖(trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
      (chartTensorRSCovariantDerivative (I := I) r s g α
        (fun b' => S.toSection b')
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b)‖ ^ 2
    with hTcov_def
  set Tchr : Fin (Module.finrank ℝ E) → ℝ := fun k =>
    ‖(trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
      (- (∑ i : Fin r,
          chartTensorRSInputSlotCorrection (I := I) r s g α
            (fun b' => S.toSection b')
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
        + (∑ l : Fin s,
            chartTensorRSOutputSlotCorrection (I := I) r s g α
              (fun b' => S.toSection b')
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l))‖ ^ 2
    with hTchr_def
  set Tcov_sum : ℝ := ∑ k : Fin (Module.finrank ℝ E), Tcov k with hTcov_sum_def
  set Tchr_sum : ℝ := ∑ k : Fin (Module.finrank ℝ E), Tchr k with hTchr_sum_def
  have hTcov_nn : ∀ k, 0 ≤ Tcov k := fun k => by rw [hTcov_def]; exact sq_nonneg _
  have hTchr_nn : ∀ k, 0 ≤ Tchr k := fun k => by rw [hTchr_def]; exact sq_nonneg _
  have hTcov_sum_nn : 0 ≤ Tcov_sum :=
    Finset.sum_nonneg (fun k _ => hTcov_nn k)
  have hTchr_sum_nn : 0 ≤ Tchr_sum :=
    Finset.sum_nonneg (fun k _ => hTchr_nn k)
  set raw_z : ℝ := scalarOnE (I := I) α
      (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) z
    with hraw_z_def
  have hraw_sq_nn : 0 ≤ raw_z ^ 2 := sq_nonneg _
  set ρ_z : ℝ := scalarOnE (I := I) α
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) z
    with hρ_z_def
  have hρ_z_abs_le_one : |ρ_z| ≤ 1 := by
    rw [hρ_z_def]
    exact scalarOnE_chartAtlasPOU_abs_le_one (I := I) (M := M) α z
  have hρ_z_sq_le_one : ρ_z ^ 2 ≤ 1 := by
    rw [show ρ_z ^ 2 = |ρ_z| ^ 2 from by rw [sq_abs]]
    have h1 : |ρ_z| * |ρ_z| ≤ 1 * 1 :=
      mul_le_mul hρ_z_abs_le_one hρ_z_abs_le_one (abs_nonneg _) zero_le_one
    nlinarith [h1]
  have h_step_grad3 :
      g.inner b
        (gradFun (I := I) g
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b)
        (gradFun (I := I) g
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b) ≤
      chartInvGramMatrixL1Sum (I := I) (M := M) g α b *
        ∑ k : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx)) z) ^ 2 := by
    have := g_inner_gradFun_le_chartInvGramMatrix_l1Sum_mul_sum_sq_partials
      (I := I) (M := M) g α
      (f := tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx)
      (x := b) hu_mdiff_at hb_chart_source
    rw [hz_def]
    exact this
  have h_l1Sum_le : chartInvGramMatrixL1Sum (I := I) (M := M) g α b ≤ M_Ginv :=
    hM_Ginv_le b hb
  have h_leibniz : ∀ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx)) z =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
            (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) z *
          raw_z +
        ρ_z *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
            (tensorChartComponentRaw (I := I) (M := M)
              g r s S α Idx Jdx)) z := by
    intro k
    have h := partialDeriv_scalarOnE_tensorChartComponentScalar_leibniz
      (I := I) (M := M) g r s S α Idx Jdx hb_chart_source k
    rw [hraw_z_def, hρ_z_def, hz_def]
    exact h
  have h_sq_le : ∀ k : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 ≤
        2 * ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
              (fun x : M =>
                ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) z) ^ 2 *
            raw_z ^ 2) +
        2 * (ρ_z ^ 2 *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
              (tensorChartComponentRaw (I := I) (M := M)
                g r s S α Idx Jdx)) z) ^ 2) := by
    intro k
    rw [h_leibniz k]
    have h_tri := sq_add_le_two_mul_sq_add_sq_local
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
        (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) z *
          raw_z)
      (ρ_z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentRaw (I := I) (M := M)
            g r s S α Idx Jdx)) z)
    have h_eq1 : (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
        (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) z *
          raw_z) ^ 2 =
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) z) ^ 2
        * raw_z ^ 2 := by ring
    have h_eq2 : (ρ_z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentRaw (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 =
        ρ_z ^ 2 *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentRaw (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 := by ring
    linarith [h_tri, h_eq1.le, h_eq1.symm.le, h_eq2.le, h_eq2.symm.le]
  set Sρ : ℝ := ∑ k : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) z) ^ 2
    with hSρ_def
  set Sraw : ℝ := ∑ k : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
      (tensorChartComponentRaw (I := I) (M := M)
        g r s S α Idx Jdx)) z) ^ 2
    with hSraw_def
  have hSρ_nn : 0 ≤ Sρ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSraw_nn : 0 ≤ Sraw := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSρ_le_M_dρ : Sρ ≤ M_dρ := by
    rw [hSρ_def, hz_def]
    exact hM_dρ_le b hb
  have h_sum_sq_le :
      ∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 ≤
      2 * raw_z ^ 2 * Sρ + 2 * ρ_z ^ 2 * Sraw := by
    have hRHS_eq :
        2 * raw_z ^ 2 * Sρ + 2 * ρ_z ^ 2 * Sraw =
        ∑ k : Fin (Module.finrank ℝ E),
          (2 * ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
                (fun x : M =>
                  ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) z) ^ 2 *
              raw_z ^ 2) +
          2 * (ρ_z ^ 2 *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
                (tensorChartComponentRaw (I := I) (M := M)
                  g r s S α Idx Jdx)) z) ^ 2)) := by
      rw [hSρ_def, hSraw_def]
      rw [Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    rw [hRHS_eq]
    exact Finset.sum_le_sum (fun k _ => h_sq_le k)
  have h_sum_sq_le' :
      ∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 ≤
      2 * raw_z ^ 2 * M_dρ + 2 * Sraw := by
    have h1 : 2 * raw_z ^ 2 * Sρ ≤ 2 * raw_z ^ 2 * M_dρ := by
      have hcoef_nn : 0 ≤ 2 * raw_z ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left hSρ_le_M_dρ hcoef_nn
    have h2 : 2 * ρ_z ^ 2 * Sraw ≤ 2 * Sraw := by
      have h_2ρ_le : 2 * ρ_z ^ 2 ≤ 2 * 1 :=
        mul_le_mul_of_nonneg_left hρ_z_sq_le_one (by norm_num)
      have h_arith : 2 * 1 * Sraw = 2 * Sraw := by ring
      have h_step : 2 * ρ_z ^ 2 * Sraw ≤ 2 * 1 * Sraw :=
        mul_le_mul_of_nonneg_right h_2ρ_le hSraw_nn
      linarith [h_step, h_arith.le, h_arith.symm.le]
    linarith
  have h_twoTerm_per_k : ∀ k : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentRaw (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 ≤
        2 * ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ ^ 2 *
          Tcov k +
        2 * ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ ^ 2 *
          Tchr k := by
    intro k
    have h_lhs_eq :
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentRaw (I := I) (M := M)
            g r s S α Idx Jdx)) z =
        fderiv ℝ
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx ∘
            (extChartAt I α).symm) z
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) := rfl
    rw [h_lhs_eq]
    have hXb : DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b =
        trivFromE (I := I) α b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) := rfl
    have h_split :=
      fderiv_tensorChartComponentRaw_pullback_norm_sq_two_term_split
        (I := I) (M := M) g r s α S Idx Jdx
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) hb_goodSet
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) hXb
    rw [hz_def]
    rw [hTcov_def, hTchr_def]
    exact h_split
  set Pnorm_sq : ℝ := ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ ^ 2
    with hPnorm_sq_def
  have hPnorm_sq_nn : 0 ≤ Pnorm_sq := sq_nonneg _
  have h_Sraw_le :
      Sraw ≤ 2 * Pnorm_sq * Tcov_sum + 2 * Pnorm_sq * Tchr_sum := by
    rw [hSraw_def, hTcov_sum_def, hTchr_sum_def]
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [hPnorm_sq_def]
    exact h_twoTerm_per_k k
  have h_Pnorm_le_C_proj : Pnorm_sq ≤ C_proj ^ 2 := by
    rw [hPnorm_sq_def, hC_proj_def]
    have hP_nn : 0 ≤ ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ :=
      norm_nonneg _
    have hP_le : ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ ≤
        chartComponentProjectionUniformBound (E := E) r s :=
      tensorChartComponentProjection_norm_le_uniform (E := E) r s Idx Jdx
    have h := mul_self_le_mul_self hP_nn hP_le
    have h_lhs : ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ *
        ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ =
        ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ ^ 2 := by rw [sq]
    have h_rhs : chartComponentProjectionUniformBound (E := E) r s *
        chartComponentProjectionUniformBound (E := E) r s =
        chartComponentProjectionUniformBound (E := E) r s ^ 2 := by rw [sq]
    linarith
  have h_Sraw_le' :
      Sraw ≤ 2 * C_proj ^ 2 * Tcov_sum + 2 * C_proj ^ 2 * Tchr_sum := by
    refine h_Sraw_le.trans ?_
    have h_2P_le : 2 * Pnorm_sq ≤ 2 * C_proj ^ 2 :=
      mul_le_mul_of_nonneg_left h_Pnorm_le_C_proj (by norm_num)
    have h1 : 2 * Pnorm_sq * Tcov_sum ≤ 2 * C_proj ^ 2 * Tcov_sum :=
      mul_le_mul_of_nonneg_right h_2P_le hTcov_sum_nn
    have h2 : 2 * Pnorm_sq * Tchr_sum ≤ 2 * C_proj ^ 2 * Tchr_sum :=
      mul_le_mul_of_nonneg_right h_2P_le hTchr_sum_nn
    linarith
  have h_sum_sq_final :
      ∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 ≤
      2 * raw_z ^ 2 * M_dρ +
        (4 * C_proj ^ 2 * Tcov_sum + 4 * C_proj ^ 2 * Tchr_sum) := by
    refine h_sum_sq_le'.trans ?_
    have h_2Sraw_le : 2 * Sraw ≤
        4 * C_proj ^ 2 * Tcov_sum + 4 * C_proj ^ 2 * Tchr_sum := by
      have := mul_le_mul_of_nonneg_left h_Sraw_le' (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    linarith
  have h_l1Sum_nn : 0 ≤ chartInvGramMatrixL1Sum (I := I) (M := M) g α b := by
    unfold chartInvGramMatrixL1Sum
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h_sum_sq_nn : 0 ≤ ∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h_step_combined :
      g.inner b
        (gradFun (I := I) g
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b)
        (gradFun (I := I) g
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b) ≤
      M_Ginv * (2 * raw_z ^ 2 * M_dρ +
        (4 * C_proj ^ 2 * Tcov_sum + 4 * C_proj ^ 2 * Tchr_sum)) := by
    refine h_step_grad3.trans ?_
    have h1 : chartInvGramMatrixL1Sum (I := I) (M := M) g α b *
        ∑ k : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx)) z) ^ 2 ≤
        M_Ginv *
        ∑ k : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx)) z) ^ 2 :=
      mul_le_mul_of_nonneg_right h_l1Sum_le h_sum_sq_nn
    have h2 : M_Ginv *
        ∑ k : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx)) z) ^ 2 ≤
        M_Ginv * (2 * raw_z ^ 2 * M_dρ +
          (4 * C_proj ^ 2 * Tcov_sum + 4 * C_proj ^ 2 * Tchr_sum)) :=
      mul_le_mul_of_nonneg_left h_sum_sq_final hM_Ginv_nn
    linarith
  have h_rhs_arith : M_Ginv * (2 * raw_z ^ 2 * M_dρ +
        (4 * C_proj ^ 2 * Tcov_sum + 4 * C_proj ^ 2 * Tchr_sum)) =
      (2 * M_Ginv * M_dρ) * raw_z ^ 2 +
        (4 * M_Ginv * C_proj ^ 2) * Tcov_sum +
        (4 * M_Ginv * C_proj ^ 2) * Tchr_sum := by ring
  have h_step_rearranged :
      g.inner b
        (gradFun (I := I) g
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b)
        (gradFun (I := I) g
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b) ≤
      (2 * M_Ginv * M_dρ) * raw_z ^ 2 +
        (4 * M_Ginv * C_proj ^ 2) * Tcov_sum +
        (4 * M_Ginv * C_proj ^ 2) * Tchr_sum := by
    rw [← h_rhs_arith]; exact h_step_combined
  have h_coef1_term : (2 * M_Ginv * M_dρ) * raw_z ^ 2 ≤ C * raw_z ^ 2 :=
    mul_le_mul_of_nonneg_right h_coef1_le_C hraw_sq_nn
  have h_coef2_term : (4 * M_Ginv * C_proj ^ 2) * Tcov_sum ≤ C * Tcov_sum :=
    mul_le_mul_of_nonneg_right h_coef2_le_C hTcov_sum_nn
  have h_coef3_term : (4 * M_Ginv * C_proj ^ 2) * Tchr_sum ≤ C * Tchr_sum :=
    mul_le_mul_of_nonneg_right h_coef2_le_C hTchr_sum_nn
  have h_target_arith :
      C * (Tcov_sum + Tchr_sum + raw_z ^ 2) =
        C * Tcov_sum + C * Tchr_sum + C * raw_z ^ 2 := by ring
  calc g.inner b
        (gradFun (I := I) g
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b)
        (gradFun (I := I) g
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b)
      ≤ (2 * M_Ginv * M_dρ) * raw_z ^ 2 +
          (4 * M_Ginv * C_proj ^ 2) * Tcov_sum +
          (4 * M_Ginv * C_proj ^ 2) * Tchr_sum := h_step_rearranged
    _ ≤ C * raw_z ^ 2 + C * Tcov_sum + C * Tchr_sum := by
        linarith [h_coef1_term, h_coef2_term, h_coef3_term]
    _ = C * (Tcov_sum + Tchr_sum + raw_z ^ 2) := by rw [h_target_arith]; ring

end PointwiseGradientBound

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/NormEstimates/Gradient/ChartBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/NormEstimates/Gradient/PartitionOfUnityWeightedBound.lean ======
section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

section PointwiseGradientBoundPouWeighted

variable [CompactSpace M] [I.Boundaryless] [NeZero (Module.finrank ℝ E)]

private lemma sq_add_le_two_mul_sq_add_sq_pou (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h : (a + b) ^ 2 + (a - b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by ring
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  linarith

omit [NeZero (Module.finrank ℝ E)] in
theorem g_inner_gradFun_le_pou_weighted_atoms_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (S : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)) (b : M),
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        g.inner b
            (gradFun (I := I) g
              (tensorChartComponentScalar (I := I) (M := M)
                g r s S α Idx Jdx) b)
            (gradFun (I := I) g
              (tensorChartComponentScalar (I := I) (M := M)
                g r s S α Idx Jdx) b) ≤
          A * (scalarOnE (I := I) α
                (tensorChartComponentRaw (I := I) (M := M)
                  g r s S α Idx Jdx) (extChartAt I α b)) ^ 2 +
          B * (((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b) ^ 2 *
              ((∑ k : Fin (Module.finrank ℝ E),
                  ‖(trivializationAt (TensorRSModel r s ℝ E)
                      (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                        ℝ b
                    (chartTensorRSCovariantDerivative (I := I) r s g α
                      (fun b' => S.toSection b')
                      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b)‖ ^ 2)
                + (∑ k : Fin (Module.finrank ℝ E),
                  ‖(trivializationAt (TensorRSModel r s ℝ E)
                      (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                        ℝ b
                    (- (∑ i : Fin r,
                        chartTensorRSInputSlotCorrection (I := I) r s g α
                          (fun b' => S.toSection b')
                          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
                      + (∑ l : Fin s,
                          chartTensorRSOutputSlotCorrection (I := I) r s g α
                            (fun b' => S.toSection b')
                            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l))‖ ^ 2)) := by
  classical
  obtain ⟨M_Ginv, hM_Ginv_nn, hM_Ginv_le⟩ :=
    exists_chartInvGramMatrix_l1Sum_sup_on_pouTsupport (I := I) (M := M) g α
  obtain ⟨M_dρ, hM_dρ_nn, hM_dρ_le⟩ :=
    exists_sum_sq_partialDeriv_scalarOnE_chartAtlasPOU_sup (I := I) (M := M) α
  set C_proj : ℝ := chartComponentProjectionUniformBound (E := E) r s
    with hC_proj_def
  have hC_proj_nn : 0 ≤ C_proj :=
    chartComponentProjectionUniformBound_nonneg (E := E) r s
  set A : ℝ := 2 * M_Ginv * M_dρ with hA_def
  set B : ℝ := 4 * M_Ginv * C_proj ^ 2 with hB_def
  have hA_nn : 0 ≤ A := by
    rw [hA_def]; positivity
  have hB_nn : 0 ≤ B := by
    rw [hB_def]; positivity
  refine ⟨A, B, hA_nn, hB_nn, ?_⟩
  intro S Idx Jdx b hb
  set z : E := extChartAt I α b with hz_def
  have hb_chart_source : b ∈ (chartAt H α).source :=
    chartAtlasPOU_isSubordinate (I := I) (M := M) α hb
  have hb_goodSet : b ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α,
        extChartAt_source_eq_chartAt_source (I := I)]
    exact hb_chart_source
  have hb_extSource : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hb_chart_source
  have hu_mdiff_at : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b :=
    ((tensorChartComponentScalar_contMDiff (I := I) (M := M)
        g r s S α Idx Jdx).contMDiffAt).mdifferentiableAt (by simp)
  set Tcov : Fin (Module.finrank ℝ E) → ℝ := fun k =>
    ‖(trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
      (chartTensorRSCovariantDerivative (I := I) r s g α
        (fun b' => S.toSection b')
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b)‖ ^ 2
    with hTcov_def
  set Tchr : Fin (Module.finrank ℝ E) → ℝ := fun k =>
    ‖(trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
      (- (∑ i : Fin r,
          chartTensorRSInputSlotCorrection (I := I) r s g α
            (fun b' => S.toSection b')
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
        + (∑ l : Fin s,
            chartTensorRSOutputSlotCorrection (I := I) r s g α
              (fun b' => S.toSection b')
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l))‖ ^ 2
    with hTchr_def
  set Tcov_sum : ℝ := ∑ k : Fin (Module.finrank ℝ E), Tcov k with hTcov_sum_def
  set Tchr_sum : ℝ := ∑ k : Fin (Module.finrank ℝ E), Tchr k with hTchr_sum_def
  have hTcov_nn : ∀ k, 0 ≤ Tcov k := fun k => by rw [hTcov_def]; exact sq_nonneg _
  have hTchr_nn : ∀ k, 0 ≤ Tchr k := fun k => by rw [hTchr_def]; exact sq_nonneg _
  have hTcov_sum_nn : 0 ≤ Tcov_sum :=
    Finset.sum_nonneg (fun k _ => hTcov_nn k)
  have hTchr_sum_nn : 0 ≤ Tchr_sum :=
    Finset.sum_nonneg (fun k _ => hTchr_nn k)
  set raw_z : ℝ := scalarOnE (I := I) α
      (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) z
    with hraw_z_def
  have hraw_sq_nn : 0 ≤ raw_z ^ 2 := sq_nonneg _
  set ρ_z : ℝ := scalarOnE (I := I) α
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) z
    with hρ_z_def
  have hρ_z_eq_b : ρ_z = ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b := by
    rw [hρ_z_def, hz_def]
    exact scalarOnE_extChartAt (I := I) α _ hb_extSource
  have h_step_grad3 :
      g.inner b
        (gradFun (I := I) g
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b)
        (gradFun (I := I) g
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b) ≤
      chartInvGramMatrixL1Sum (I := I) (M := M) g α b *
        ∑ k : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx)) z) ^ 2 := by
    have := g_inner_gradFun_le_chartInvGramMatrix_l1Sum_mul_sum_sq_partials
      (I := I) (M := M) g α
      (f := tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx)
      (x := b) hu_mdiff_at hb_chart_source
    rw [hz_def]
    exact this
  have h_l1Sum_le : chartInvGramMatrixL1Sum (I := I) (M := M) g α b ≤ M_Ginv :=
    hM_Ginv_le b hb
  have h_leibniz : ∀ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx)) z =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
            (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) z *
          raw_z +
        ρ_z *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
            (tensorChartComponentRaw (I := I) (M := M)
              g r s S α Idx Jdx)) z := by
    intro k
    have h := partialDeriv_scalarOnE_tensorChartComponentScalar_leibniz
      (I := I) (M := M) g r s S α Idx Jdx hb_chart_source k
    rw [hraw_z_def, hρ_z_def, hz_def]
    exact h
  have h_sq_le : ∀ k : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 ≤
        2 * ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
              (fun x : M =>
                ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) z) ^ 2 *
            raw_z ^ 2) +
        2 * (ρ_z ^ 2 *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
              (tensorChartComponentRaw (I := I) (M := M)
                g r s S α Idx Jdx)) z) ^ 2) := by
    intro k
    rw [h_leibniz k]
    have h_tri := sq_add_le_two_mul_sq_add_sq_pou
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
        (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) z *
          raw_z)
      (ρ_z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentRaw (I := I) (M := M)
            g r s S α Idx Jdx)) z)
    have h_eq1 : (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
        (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) z *
          raw_z) ^ 2 =
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) z) ^ 2
        * raw_z ^ 2 := by ring
    have h_eq2 : (ρ_z *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentRaw (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 =
        ρ_z ^ 2 *
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentRaw (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 := by ring
    linarith [h_tri, h_eq1.le, h_eq1.symm.le, h_eq2.le, h_eq2.symm.le]
  set Sρ : ℝ := ∑ k : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) z) ^ 2
    with hSρ_def
  set Sraw : ℝ := ∑ k : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
      (tensorChartComponentRaw (I := I) (M := M)
        g r s S α Idx Jdx)) z) ^ 2
    with hSraw_def
  have hSρ_nn : 0 ≤ Sρ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSraw_nn : 0 ≤ Sraw := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hSρ_le_M_dρ : Sρ ≤ M_dρ := by
    rw [hSρ_def, hz_def]
    exact hM_dρ_le b hb
  have h_sum_sq_le :
      ∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 ≤
      2 * raw_z ^ 2 * Sρ + 2 * ρ_z ^ 2 * Sraw := by
    have hRHS_eq :
        2 * raw_z ^ 2 * Sρ + 2 * ρ_z ^ 2 * Sraw =
        ∑ k : Fin (Module.finrank ℝ E),
          (2 * ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
                (fun x : M =>
                  ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) z) ^ 2 *
              raw_z ^ 2) +
          2 * (ρ_z ^ 2 *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
                (tensorChartComponentRaw (I := I) (M := M)
                  g r s S α Idx Jdx)) z) ^ 2)) := by
      rw [hSρ_def, hSraw_def]
      rw [Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    rw [hRHS_eq]
    exact Finset.sum_le_sum (fun k _ => h_sq_le k)
  have h_sum_sq_le' :
      ∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 ≤
      2 * raw_z ^ 2 * M_dρ + 2 * ρ_z ^ 2 * Sraw := by
    have h1 : 2 * raw_z ^ 2 * Sρ ≤ 2 * raw_z ^ 2 * M_dρ := by
      have hcoef_nn : 0 ≤ 2 * raw_z ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left hSρ_le_M_dρ hcoef_nn
    linarith
  have h_twoTerm_per_k : ∀ k : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentRaw (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 ≤
        2 * ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ ^ 2 *
          Tcov k +
        2 * ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ ^ 2 *
          Tchr k := by
    intro k
    have h_lhs_eq :
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentRaw (I := I) (M := M)
            g r s S α Idx Jdx)) z =
        fderiv ℝ
          (tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx ∘
            (extChartAt I α).symm) z
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) := rfl
    rw [h_lhs_eq]
    have hXb : DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k b =
        trivFromE (I := I) α b ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) := rfl
    have h_split :=
      fderiv_tensorChartComponentRaw_pullback_norm_sq_two_term_split
        (I := I) (M := M) g r s α S Idx Jdx
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) hb_goodSet
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k) hXb
    rw [hz_def]
    rw [hTcov_def, hTchr_def]
    exact h_split
  set Pnorm_sq : ℝ := ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ ^ 2
    with hPnorm_sq_def
  have hPnorm_sq_nn : 0 ≤ Pnorm_sq := sq_nonneg _
  have h_Sraw_le :
      Sraw ≤ 2 * Pnorm_sq * Tcov_sum + 2 * Pnorm_sq * Tchr_sum := by
    rw [hSraw_def, hTcov_sum_def, hTchr_sum_def]
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun k _ => ?_)
    rw [hPnorm_sq_def]
    exact h_twoTerm_per_k k
  have h_Pnorm_le_C_proj : Pnorm_sq ≤ C_proj ^ 2 := by
    rw [hPnorm_sq_def, hC_proj_def]
    have hP_nn : 0 ≤ ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ :=
      norm_nonneg _
    have hP_le : ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ ≤
        chartComponentProjectionUniformBound (E := E) r s :=
      tensorChartComponentProjection_norm_le_uniform (E := E) r s Idx Jdx
    have h := mul_self_le_mul_self hP_nn hP_le
    have h_lhs : ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ *
        ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ =
        ‖tensorChartComponentProjection (E := E) r s Idx Jdx‖ ^ 2 := by rw [sq]
    have h_rhs : chartComponentProjectionUniformBound (E := E) r s *
        chartComponentProjectionUniformBound (E := E) r s =
        chartComponentProjectionUniformBound (E := E) r s ^ 2 := by rw [sq]
    linarith
  have h_Sraw_le' :
      Sraw ≤ 2 * C_proj ^ 2 * Tcov_sum + 2 * C_proj ^ 2 * Tchr_sum := by
    refine h_Sraw_le.trans ?_
    have h_2P_le : 2 * Pnorm_sq ≤ 2 * C_proj ^ 2 :=
      mul_le_mul_of_nonneg_left h_Pnorm_le_C_proj (by norm_num)
    have h1 : 2 * Pnorm_sq * Tcov_sum ≤ 2 * C_proj ^ 2 * Tcov_sum :=
      mul_le_mul_of_nonneg_right h_2P_le hTcov_sum_nn
    have h2 : 2 * Pnorm_sq * Tchr_sum ≤ 2 * C_proj ^ 2 * Tchr_sum :=
      mul_le_mul_of_nonneg_right h_2P_le hTchr_sum_nn
    linarith
  have hρ_z_sq_nn : 0 ≤ ρ_z ^ 2 := sq_nonneg _
  have h_2ρSraw_le :
      2 * ρ_z ^ 2 * Sraw ≤
        ρ_z ^ 2 * (4 * C_proj ^ 2 * Tcov_sum + 4 * C_proj ^ 2 * Tchr_sum) := by
    have h_2Sraw_le : 2 * Sraw ≤
        4 * C_proj ^ 2 * Tcov_sum + 4 * C_proj ^ 2 * Tchr_sum := by
      have := mul_le_mul_of_nonneg_left h_Sraw_le' (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have h_step :=
      mul_le_mul_of_nonneg_left h_2Sraw_le hρ_z_sq_nn
    have h_arith :
        ρ_z ^ 2 * (2 * Sraw) = 2 * ρ_z ^ 2 * Sraw := by ring
    linarith [h_step, h_arith.le, h_arith.symm.le]
  have h_sum_sq_final :
      ∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 ≤
      2 * raw_z ^ 2 * M_dρ +
        ρ_z ^ 2 * (4 * C_proj ^ 2 * Tcov_sum + 4 * C_proj ^ 2 * Tchr_sum) := by
    refine h_sum_sq_le'.trans ?_
    linarith
  have h_l1Sum_nn : 0 ≤ chartInvGramMatrixL1Sum (I := I) (M := M) g α b := by
    unfold chartInvGramMatrixL1Sum
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h_sum_sq_nn : 0 ≤ ∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
          (tensorChartComponentScalar (I := I) (M := M)
            g r s S α Idx Jdx)) z) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h_step_combined :
      g.inner b
        (gradFun (I := I) g
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b)
        (gradFun (I := I) g
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b) ≤
      M_Ginv * (2 * raw_z ^ 2 * M_dρ +
        ρ_z ^ 2 *
          (4 * C_proj ^ 2 * Tcov_sum + 4 * C_proj ^ 2 * Tchr_sum)) := by
    refine h_step_grad3.trans ?_
    have h1 : chartInvGramMatrixL1Sum (I := I) (M := M) g α b *
        ∑ k : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx)) z) ^ 2 ≤
        M_Ginv *
        ∑ k : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx)) z) ^ 2 :=
      mul_le_mul_of_nonneg_right h_l1Sum_le h_sum_sq_nn
    have h2 : M_Ginv *
        ∑ k : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α
            (tensorChartComponentScalar (I := I) (M := M)
              g r s S α Idx Jdx)) z) ^ 2 ≤
        M_Ginv * (2 * raw_z ^ 2 * M_dρ +
          ρ_z ^ 2 *
            (4 * C_proj ^ 2 * Tcov_sum + 4 * C_proj ^ 2 * Tchr_sum)) :=
      mul_le_mul_of_nonneg_left h_sum_sq_final hM_Ginv_nn
    linarith
  have hρ_z_pow : ρ_z ^ 2 =
      (((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b) ^ 2 := by
    rw [hρ_z_eq_b]
  have h_RHS_eq :
      M_Ginv * (2 * raw_z ^ 2 * M_dρ +
        ρ_z ^ 2 *
          (4 * C_proj ^ 2 * Tcov_sum + 4 * C_proj ^ 2 * Tchr_sum)) =
      A * raw_z ^ 2 +
        B * (((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b) ^ 2 *
            (Tcov_sum + Tchr_sum) := by
    rw [hA_def, hB_def, ← hρ_z_pow]
    ring
  calc g.inner b
        (gradFun (I := I) g
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b)
        (gradFun (I := I) g
          (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) b)
      ≤ M_Ginv * (2 * raw_z ^ 2 * M_dρ +
          ρ_z ^ 2 *
            (4 * C_proj ^ 2 * Tcov_sum + 4 * C_proj ^ 2 * Tchr_sum)) :=
        h_step_combined
    _ = A * raw_z ^ 2 +
        B * (((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b) ^ 2 *
            (Tcov_sum + Tchr_sum) := h_RHS_eq

omit [NeZero (Module.finrank ℝ E)] in
theorem g_inner_gradFun_le_pou_weighted_atoms_on_pouTsupport_h1
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (S : SmoothCcTensorH1 g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)) (b : M),
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        g.inner b
            (gradFun (I := I) g
              (tensorChartComponentScalar (I := I) (M := M)
                g r s S.toCcTensor α Idx Jdx) b)
            (gradFun (I := I) g
              (tensorChartComponentScalar (I := I) (M := M)
                g r s S.toCcTensor α Idx Jdx) b) ≤
          A * (scalarOnE (I := I) α
                (tensorChartComponentRaw (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx) (extChartAt I α b)) ^ 2 +
          B * (((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b) ^ 2 *
              ((∑ k : Fin (Module.finrank ℝ E),
                  ‖(trivializationAt (TensorRSModel r s ℝ E)
                      (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                        ℝ b
                    (chartTensorRSCovariantDerivative (I := I) r s g α
                      (fun b' => S.toCcTensor.toSection b')
                      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b)‖ ^ 2)
                + (∑ k : Fin (Module.finrank ℝ E),
                  ‖(trivializationAt (TensorRSModel r s ℝ E)
                      (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                        ℝ b
                    (- (∑ i : Fin r,
                        chartTensorRSInputSlotCorrection (I := I) r s g α
                          (fun b' => S.toCcTensor.toSection b')
                          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
                      + (∑ l : Fin s,
                          chartTensorRSOutputSlotCorrection (I := I) r s g α
                            (fun b' => S.toCcTensor.toSection b')
                            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l))‖ ^ 2)) := by
  obtain ⟨A, B, hA_nn, hB_nn, h⟩ :=
    g_inner_gradFun_le_pou_weighted_atoms_on_pouTsupport
      (I := I) (M := M) g r s α
  exact ⟨A, B, hA_nn, hB_nn, fun S Idx Jdx b hb => h S.toCcTensor Idx Jdx b hb⟩

end PointwiseGradientBoundPouWeighted

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/NormEstimates/Gradient/PartitionOfUnityWeightedBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/NormEstimates/TensorComponent/GradientLpNormPerIndex.lean ======
section

open DifferentialGeometry.TensorMetric
  (tensorInnerPointwise
    tensorInnerPointwise_nonneg)

open DifferentialGeometry.Analysis.Sobolev.HebeyBlock
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance tensorRSRiemannianNormedAddCommGroup
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h_sum_nn : 0 ≤ a + b := add_nonneg ha hb
  have h_sa_nn : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have h_sb_nn : 0 ≤ Real.sqrt b := Real.sqrt_nonneg _
  have h_sum_sq_nn : 0 ≤ Real.sqrt a + Real.sqrt b := add_nonneg h_sa_nn h_sb_nn
  have h_lhs_sq : Real.sqrt (a + b) ^ 2 = a + b := Real.sq_sqrt h_sum_nn
  have h_rhs_sq : (Real.sqrt a + Real.sqrt b) ^ 2 =
      a + b + 2 * (Real.sqrt a * Real.sqrt b) := by
    rw [add_pow_two, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
  have h_cross_nn : 0 ≤ 2 * (Real.sqrt a * Real.sqrt b) := by positivity
  have h_sq_le : Real.sqrt (a + b) ^ 2 ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [h_lhs_sq, h_rhs_sq]; linarith
  exact (abs_le_of_sq_le_sq' h_sq_le h_sum_sq_nn).2

lemma sqrt_add3_le_sum {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  have h_ab_nn : 0 ≤ a + b := add_nonneg ha hb
  have h_step1 : Real.sqrt (a + b + c) ≤ Real.sqrt (a + b) + Real.sqrt c :=
    sqrt_add_le_sqrt_add_sqrt h_ab_nn hc
  have h_step2 : Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
    sqrt_add_le_sqrt_add_sqrt ha hb
  linarith

lemma coe_nnnorm_eq_ofReal_norm {X : Type*} [SeminormedAddCommGroup X]
    (x : X) :
    (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖x‖ := by
  rw [show ((‖x‖₊ : ℝ≥0∞)) = ‖x‖ₑ from (enorm_eq_nnnorm x).symm,
    ← ofReal_norm x]

lemma sum_norm_sq_le_card_mul_sum_norm_sq
    {ι : Type*} {X : Type*} [SeminormedAddCommGroup X]
    (s : Finset ι) (x : ι → X) :
    ‖∑ i ∈ s, x i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 := by
  classical
  have h_tri : ‖∑ i ∈ s, x i‖ ≤ ∑ i ∈ s, ‖x i‖ := norm_sum_le _ _
  have h_lhs_nn : 0 ≤ ‖∑ i ∈ s, x i‖ := norm_nonneg _
  have h_rhs_nn : 0 ≤ ∑ i ∈ s, ‖x i‖ :=
    Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have h_sq_tri : ‖∑ i ∈ s, x i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖) ^ 2 := by
    have := mul_self_le_mul_self h_lhs_nn h_tri
    rw [← sq, ← sq] at this
    exact this
  have h_pmi : (∑ i ∈ s, ‖x i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖x i‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  exact h_sq_tri.trans h_pmi

lemma norm_sq_neg_sum_add_sum_le_two_mul
    {r' s' : ℕ} {X : Type*} [SeminormedAddCommGroup X]
    (x : Fin r' → X) (y : Fin s' → X) :
    ‖- (∑ i : Fin r', x i) + (∑ l : Fin s', y l)‖ ^ 2 ≤
      2 * (‖∑ i : Fin r', x i‖ ^ 2 + ‖∑ l : Fin s', y l‖ ^ 2) := by
  classical
  set u : X := ∑ i : Fin r', x i with hu_def
  set v : X := ∑ l : Fin s', y l with hv_def
  have h_tri : ‖- u + v‖ ≤ ‖u‖ + ‖v‖ := by
    calc ‖- u + v‖ ≤ ‖- u‖ + ‖v‖ := norm_add_le _ _
      _ = ‖u‖ + ‖v‖ := by rw [norm_neg]
  have h_lhs_nn : 0 ≤ ‖- u + v‖ := norm_nonneg _
  have h_rhs_nn : 0 ≤ ‖u‖ + ‖v‖ := by positivity
  have h_sq : ‖- u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
    have := mul_self_le_mul_self h_lhs_nn h_tri
    rw [← sq, ← sq] at this
    exact this
  have h_abc : (‖u‖ + ‖v‖) ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have h_id : (‖u‖ + ‖v‖) ^ 2 + (‖u‖ - ‖v‖) ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      ring
    have h_diff_nn : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
    linarith
  exact h_sq.trans h_abc

lemma sqrt_sum_le_sum_sqrt_fin {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ k, 0 ≤ a k) :
    Real.sqrt (∑ k : Fin n, a k) ≤ ∑ k : Fin n, Real.sqrt (a k) := by
  classical
  suffices h : ∀ (s : Finset (Fin n)),
      Real.sqrt (∑ k ∈ s, a k) ≤ ∑ k ∈ s, Real.sqrt (a k) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert k₀ s' hk_notin ih =>
      rw [Finset.sum_insert hk_notin, Finset.sum_insert hk_notin]
      have h_a_nn : 0 ≤ a k₀ := ha k₀
      have h_sum_nn : 0 ≤ ∑ k ∈ s', a k :=
        Finset.sum_nonneg (fun k _ => ha k)
      have h_sqrt_add :=
        sqrt_add_le_sqrt_add_sqrt h_a_nn h_sum_nn
      have h_sqrt_ind : Real.sqrt (∑ k ∈ s', a k) ≤ ∑ k ∈ s', Real.sqrt (a k) := ih
      linarith

private lemma norm_sq_map_neg_sum_add_sum_le
    {r' s' : ℕ} {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] (F : X → Y) (C M t : ℝ)
    (hF : ∀ x, ‖F x‖ ≤ C * ‖x‖)
    (a : Fin r' → X) (c : Fin s' → X)
    (ha : ∀ i, ‖a i‖ ≤ M * t) (hc : ∀ l, ‖c l‖ ≤ M * t) :
    ‖F (- (∑ i : Fin r', a i) + (∑ l : Fin s', c l))‖ ^ 2 ≤
      C ^ 2 * (2 * ((r' : ℝ) + (s' : ℝ))) * ((r' : ℝ) + (s' : ℝ)) *
        M ^ 2 * t ^ 2 := by
  classical
  set u : X := - (∑ i : Fin r', a i) + (∑ l : Fin s', c l) with hu_def
  have hFu_sq : ‖F u‖ ^ 2 ≤ C ^ 2 * ‖u‖ ^ 2 := by
    have hsq := mul_self_le_mul_self (norm_nonneg (F u)) (hF u)
    nlinarith [hsq, sq_nonneg C, norm_nonneg u]
  have hu_split : ‖u‖ ^ 2 ≤
      2 * (‖∑ i : Fin r', a i‖ ^ 2 + ‖∑ l : Fin s', c l‖ ^ 2) := by
    simpa [hu_def] using norm_sq_neg_sum_add_sum_le_two_mul a c
  have ha_sum : ‖∑ i : Fin r', a i‖ ^ 2 ≤
      (r' : ℝ) * ∑ i : Fin r', ‖a i‖ ^ 2 := by
    simpa using sum_norm_sq_le_card_mul_sum_norm_sq
      (s := (Finset.univ : Finset (Fin r'))) a
  have hc_sum : ‖∑ l : Fin s', c l‖ ^ 2 ≤
      (s' : ℝ) * ∑ l : Fin s', ‖c l‖ ^ 2 := by
    simpa using sum_norm_sq_le_card_mul_sum_norm_sq
      (s := (Finset.univ : Finset (Fin s'))) c
  have ha_each : ∀ i, ‖a i‖ ^ 2 ≤ M ^ 2 * t ^ 2 := by
    intro i
    have hsq := mul_self_le_mul_self (norm_nonneg (a i)) (ha i)
    nlinarith [hsq]
  have hc_each : ∀ l, ‖c l‖ ^ 2 ≤ M ^ 2 * t ^ 2 := by
    intro l
    have hsq := mul_self_le_mul_self (norm_nonneg (c l)) (hc l)
    nlinarith [hsq]
  have ha_total : ∑ i : Fin r', ‖a i‖ ^ 2 ≤
      (r' : ℝ) * (M ^ 2 * t ^ 2) := by
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r')))
      (fun i _ => ha_each i)
    simpa using hle
  have hc_total : ∑ l : Fin s', ‖c l‖ ^ 2 ≤
      (s' : ℝ) * (M ^ 2 * t ^ 2) := by
    have hle := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s')))
      (fun l _ => hc_each l)
    simpa using hle
  have hMt : 0 ≤ M ^ 2 * t ^ 2 := mul_nonneg (sq_nonneg M) (sq_nonneg t)
  have hu_bound : ‖u‖ ^ 2 ≤
      2 * ((r' : ℝ) + (s' : ℝ)) * (((r' : ℝ) + (s' : ℝ)) * M ^ 2 * t ^ 2) := by
    nlinarith [hu_split, ha_sum, hc_sum, ha_total, hc_total,
      Finset.sum_nonneg (s := (Finset.univ : Finset (Fin r')))
        (fun i _ => sq_nonneg ‖a i‖),
      Finset.sum_nonneg (s := (Finset.univ : Finset (Fin s')))
        (fun l _ => sq_nonneg ‖c l‖), hMt]
  calc
    ‖F (- (∑ i : Fin r', a i) + (∑ l : Fin s', c l))‖ ^ 2
        = ‖F u‖ ^ 2 := by rw [hu_def]
    _ ≤ C ^ 2 * ‖u‖ ^ 2 := hFu_sq
    _ ≤ C ^ 2 * (2 * ((r' : ℝ) + (s' : ℝ)) *
          (((r' : ℝ) + (s' : ℝ)) * M ^ 2 * t ^ 2)) :=
      mul_le_mul_of_nonneg_left hu_bound (sq_nonneg C)
    _ = C ^ 2 * (2 * ((r' : ℝ) + (s' : ℝ))) * ((r' : ℝ) + (s' : ℝ)) *
          M ^ 2 * t ^ 2 := by ring

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace
  Bundle.continuousMultilinearMap.instNormedAddCommGroup
  Bundle.continuousMultilinearMap.instNormedSpace in
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem tchr_model_triv_per_direction_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : SmoothCcTensor g r s) {b : M}
    (k : Fin (Module.finrank ℝ E)) (Cto M_F : ℝ) :
    letI : Bundle.RiemannianBundle (fun y : M => TensorRSSpace r s I y) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
    letI : NormedAddCommGroup (TensorRSSpace r s I b) :=
      tensorRSRiemannianNormedAddCommGroup r s b
    (∀ X : TensorRSSpace r s I b,
        ‖(trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b X‖ ≤
          Cto * ‖X‖) →
    (∀ i : Fin r,
        ‖chartTensorRSInputSlotCorrection (I := I) r s g α
            (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i‖ ≤
          M_F * ‖T.toSection b‖) →
    (∀ l : Fin s,
        ‖chartTensorRSOutputSlotCorrection (I := I) r s g α
            (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l‖ ≤
          M_F * ‖T.toSection b‖) →
      ‖(trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        (- (∑ i : Fin r,
            chartTensorRSInputSlotCorrection (I := I) r s g α
              (fun b' => T.toSection b')
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
          + (∑ l : Fin s,
              chartTensorRSOutputSlotCorrection (I := I) r s g α
                (fun b' => T.toSection b')
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l))‖ ^ 2 ≤
        Cto ^ 2 * (2 * ((r : ℝ) + (s : ℝ))) * ((r : ℝ) + (s : ℝ)) *
          M_F ^ 2 * ‖T.toSection b‖ ^ 2 := by
  classical
  let : Bundle.RiemannianBundle (fun y : M => TensorRSSpace r s I y) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
  let : NormedAddCommGroup (TensorRSSpace r s I b) :=
    tensorRSRiemannianNormedAddCommGroup r s b
  intro hCto hinput houtput
  exact norm_sq_map_neg_sum_add_sum_le
    (F := fun X =>
      (trivializationAt (TensorRSModel r s ℝ E)
        (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b X)
    Cto M_F ‖T.toSection b‖ hCto
    (fun i => chartTensorRSInputSlotCorrection (I := I) r s g α
      (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
    (fun l => chartTensorRSOutputSlotCorrection (I := I) r s g α
      (fun b' => T.toSection b') (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l)
    hinput houtput

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace
  Bundle.continuousMultilinearMap.instNormedAddCommGroup
  Bundle.continuousMultilinearMap.instNormedSpace in
omit [CompleteSpace E] in
private theorem tchr_model_triv_sum_le_const_mul_tensorInnerPointwise_on_pouTsupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g r s) {b : M},
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        (∑ k : Fin (Module.finrank ℝ E),
            ‖(trivializationAt (TensorRSModel r s ℝ E)
                (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
              (- (∑ i : Fin r,
                  chartTensorRSInputSlotCorrection (I := I) r s g α
                    (fun b' => T.toSection b')
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
                + (∑ l : Fin s,
                    chartTensorRSOutputSlotCorrection (I := I) r s g α
                      (fun b' => T.toSection b')
                      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l))‖ ^ 2) ≤
          C * tensorInnerPointwise (I := I) (M := M) g r s b (T.toFun b) (T.toFun b) := by
  classical
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
  set n : ℕ := Module.finrank ℝ E with hn_def
  obtain ⟨M_F_in, hM_F_in_nn, hM_F_in_le⟩ :=
    chartTensorRSInputSlotCorrection_riemannian_norm_le_on_pouTsupport_local
      (I := I) (M := M) g r s α
  obtain ⟨M_F_out, hM_F_out_nn, hM_F_out_le⟩ :=
    chartTensorRSOutputSlotCorrection_riemannian_norm_le_on_pouTsupport_local
      (I := I) (M := M) g r s α
  set M_F : ℝ := max M_F_in M_F_out with hM_F_def
  have hM_F_nn : 0 ≤ M_F := le_max_of_le_left hM_F_in_nn
  have hK_compact : IsCompact (tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)) :=
    pouTsupport_isCompact (I := I) (M := M) α
  have hK_sub : tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ⊆ (chartAt H α).source :=
    fun x hx => chartAtlasPOU_isSubordinate (I := I) (M := M) α hx
  obtain ⟨Cto, hCto_pos, hCto_bound⟩ :=
    tensorRSChartFiberToModel_opNorm_isBounded_on_compact
      (I := I) (M := M) g r s α hK_compact hK_sub
  have hCto_nn : 0 ≤ Cto := le_of_lt hCto_pos
  refine ⟨Cto ^ 2 * (2 * ((r : ℝ) + (s : ℝ))) * (n : ℝ) *
      ((r : ℝ) + (s : ℝ)) * M_F ^ 2, by positivity, ?_⟩
  intro T b hb
  let tensorNorm : NormedAddCommGroup (TensorRSSpace r s I b) :=
    tensorRSRiemannianNormedAddCommGroup r s b
  have h_sec_iso : ‖T.toSection b‖ ^ 2 =
      tensorInnerPointwise (I := I) (M := M) g r s b (T.toFun b) (T.toFun b) := by
    have h_inner : (⟪T.toSection b, T.toSection b⟫_ℝ : ℝ) =
        tensorInnerPointwise (I := I) (M := M) g r s b (T.toFun b) (T.toFun b) := by
      change DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g r s b (T.toSection b) (T.toSection b) = _
      rw [DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM_apply]
      rfl
    rw [← h_inner, real_inner_self_eq_norm_sq]
  have h_per_k : ∀ k : Fin n,
      ‖(trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        (- (∑ i : Fin r,
            chartTensorRSInputSlotCorrection (I := I) r s g α
              (fun b' => T.toSection b')
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
          + (∑ l : Fin s,
              chartTensorRSOutputSlotCorrection (I := I) r s g α
                (fun b' => T.toSection b')
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l))‖ ^ 2 ≤
        Cto ^ 2 * (2 * ((r : ℝ) + (s : ℝ))) * ((r : ℝ) + (s : ℝ)) *
          M_F ^ 2 * ‖T.toSection b‖ ^ 2 := by
    intro k
    apply tchr_model_triv_per_direction_le (I := I) (M := M) g r s α T k Cto M_F
    · exact hCto_bound b hb
    · intro i
      exact (hM_F_in_le (fun b' => T.toSection b') (b := b) hb k i).trans
        (mul_le_mul_of_nonneg_right (le_max_left M_F_in M_F_out)
          (norm_nonneg (T.toSection b)))
    · intro l
      exact (hM_F_out_le (fun b' => T.toSection b') (b := b) hb k l).trans
        (mul_le_mul_of_nonneg_right (le_max_right M_F_in M_F_out)
          (norm_nonneg (T.toSection b)))
  calc (∑ k : Fin n,
          ‖(trivializationAt (TensorRSModel r s ℝ E)
              (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
            (- (∑ i : Fin r,
                chartTensorRSInputSlotCorrection (I := I) r s g α
                  (fun b' => T.toSection b')
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
              + (∑ l : Fin s,
                  chartTensorRSOutputSlotCorrection (I := I) r s g α
                    (fun b' => T.toSection b')
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l))‖ ^ 2)
      ≤ ∑ _k : Fin n,
          (Cto ^ 2 * (2 * ((r : ℝ) + (s : ℝ))) * ((r : ℝ) + (s : ℝ)) *
            M_F ^ 2 * ‖T.toSection b‖ ^ 2) :=
        Finset.sum_le_sum (fun k _ => h_per_k k)
    _ = Cto ^ 2 * (2 * ((r : ℝ) + (s : ℝ))) * (n : ℝ) * ((r : ℝ) + (s : ℝ)) *
          M_F ^ 2 * ‖T.toSection b‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = Cto ^ 2 * (2 * ((r : ℝ) + (s : ℝ))) * (n : ℝ) * ((r : ℝ) + (s : ℝ)) *
          M_F ^ 2 *
          tensorInnerPointwise (I := I) (M := M) g r s b (T.toFun b) (T.toFun b) := by
        rw [h_sec_iso]

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace
  Bundle.continuousMultilinearMap.instNormedAddCommGroup
  Bundle.continuousMultilinearMap.instNormedSpace in
omit [CompleteSpace E] in
theorem exists_eLpNorm_sqrt_g_inner_gradFun_tensorChartComponentScalar_le_const_mul_h1Norm
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S : SmoothCcTensorH1 g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        eLpNorm (fun b : M => Real.sqrt
            (g.inner b
              (gradFun (I := I) g
                (tensorChartComponentScalar (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx) b)
              (gradFun (I := I) g
                (tensorChartComponentScalar (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx) b))) 2
            (riemannianVolumeMeasure (I := I) (M := M) g) ≤
          ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  classical
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r s
  obtain ⟨A, B, hA_nn, hB_nn, h_G1⟩ :=
    g_inner_gradFun_le_pou_weighted_atoms_on_pouTsupport_h1
      (I := I) (M := M) g r s α
  obtain ⟨C₂, hC₂_nn, h_G2⟩ :=
    exists_eLpNorm_sq_pou_mul_sum_triv_chart_cov_le_const_mul_h1NormSq
      (I := I) (M := M) g r s α
  obtain ⟨C₄, hC₄_nn, h_G4⟩ :=
    exists_integral_indicator_tsupp_raw_sq_le_const_mul_h1NormSq
      (I := I) (M := M) g r s α
  obtain ⟨Cchr, hCchr_nn, h_Tchr_TIP⟩ :=
    tchr_model_triv_sum_le_const_mul_tensorInnerPointwise_on_pouTsupport
      (I := I) (M := M) g r s α
  set C₃ : ℝ := B * Cchr with hC₃_def
  have hC₃_nn : 0 ≤ C₃ := by rw [hC₃_def]; positivity
  set C_sq : ℝ := A * C₄ ^ 2 + B * C₂ ^ 2 + C₃ with hC_sq_def
  have hC_sq_nn : 0 ≤ C_sq := by rw [hC_sq_def]; positivity
  set C : ℝ := Real.sqrt C_sq with hC_def
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨C, hC_nn, ?_⟩
  intro S Idx Jdx
  set μ : MeasureTheory.Measure M := riemannianVolumeMeasure (I := I) (M := M) g
    with hμ_def
  set u : M → ℝ := tensorChartComponentScalar (I := I) (M := M)
      g r s S.toCcTensor α Idx Jdx with hu_def
  set ρ : M → ℝ := fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x with hρ_def
  set Tinner : M → ℝ := fun b : M =>
      g.inner b (gradFun (I := I) g u b) (gradFun (I := I) g u b)
    with hTinner_def
  set TinnerSqrt : M → ℝ := fun b : M => Real.sqrt (Tinner b) with hTinnerSqrt_def
  have hTinner_nn : ∀ b, 0 ≤ Tinner b := fun b => by
    rw [hTinner_def]
    exact DifferentialGeometry.metric_inner_self_nonneg
      (I := I) (M := M) g b _
  change eLpNorm TinnerSqrt 2 μ ≤ ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞)
  set rawZ : M → ℝ := fun b : M =>
      scalarOnE (I := I) α
        (tensorChartComponentRaw (I := I) (M := M)
          g r s S.toCcTensor α Idx Jdx) (extChartAt I α b) with hrawZ_def
  set rawInd : M → ℝ := fun b : M =>
      (tsupport ρ).indicator rawZ b with hrawInd_def
  set Tcov : M → ℝ := fun b : M => ∑ k : Fin (Module.finrank ℝ E),
      ‖(trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        (chartTensorRSCovariantDerivative (I := I) r s g α
          (fun b' => S.toCcTensor.toSection b')
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b)‖ ^ 2
    with hTcov_def
  set Tchr : M → ℝ := fun b : M => ∑ k : Fin (Module.finrank ℝ E),
      ‖(trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        (- (∑ i : Fin r,
            chartTensorRSInputSlotCorrection (I := I) r s g α
              (fun b' => S.toCcTensor.toSection b')
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b i)
          + (∑ l : Fin s,
              chartTensorRSOutputSlotCorrection (I := I) r s g α
                (fun b' => S.toCcTensor.toSection b')
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b l))‖ ^ 2
    with hTchr_def
  have hρ_nn : ∀ b, 0 ≤ ρ b := fun b => by
    rw [hρ_def]; exact (chartAtlasPOU I M).nonneg α b
  have hTcov_nn : ∀ b, 0 ≤ Tcov b := fun b => by
    rw [hTcov_def]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hTchr_nn : ∀ b, 0 ≤ Tchr b := fun b => by
    rw [hTchr_def]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h_ptbound : ∀ b : M, Tinner b ≤
      A * (rawInd b) ^ 2 + B * (ρ b) ^ 2 * Tcov b + B * (ρ b) ^ 2 * Tchr b := by
    intro b
    by_cases hb : b ∈ tsupport ρ
    · have h_G1_b := h_G1 S Idx Jdx b hb
      have h_G1' : Tinner b ≤
          A * rawZ b ^ 2 + B * (ρ b) ^ 2 * (Tcov b + Tchr b) := h_G1_b
      have h_rawInd_eq : rawInd b = rawZ b := by
        change (tsupport ρ).indicator rawZ b = rawZ b
        exact Set.indicator_of_mem hb _
      calc Tinner b
          ≤ A * rawZ b ^ 2 + B * (ρ b) ^ 2 * (Tcov b + Tchr b) := h_G1'
        _ = A * rawInd b ^ 2 + B * (ρ b) ^ 2 * Tcov b + B * (ρ b) ^ 2 * Tchr b := by
            rw [h_rawInd_eq]; ring
    · have h_sqrt_zero :
          Real.sqrt (g.inner b
            (gradFun (I := I) g
              (tensorChartComponentScalar (I := I) (M := M)
                g r s S.toCcTensor α Idx Jdx) b)
            (gradFun (I := I) g
              (tensorChartComponentScalar (I := I) (M := M)
                g r s S.toCcTensor α Idx Jdx) b)) = 0 :=
        sqrt_g_inner_gradFun_tensorChartComponentScalar_eq_zero_outside_pouTsupport
          (I := I) (M := M) g r s S.toCcTensor α Idx Jdx hb
      have h_Tinner_zero : Tinner b = 0 := by
        rw [hTinner_def, hu_def]
        have h_nn := hTinner_nn b
        rw [hTinner_def, hu_def] at h_nn
        exact (Real.sqrt_eq_zero h_nn).mp h_sqrt_zero
      rw [h_Tinner_zero]
      have h_rawInd_zero : rawInd b = 0 := by
        change (tsupport ρ).indicator rawZ b = 0
        exact Set.indicator_of_notMem hb _
      have h_ρ_zero : ρ b = 0 := by
        by_contra hne; exact hb (subset_tsupport _ hne)
      rw [h_rawInd_zero, h_ρ_zero]; simp
  have h_TinnerSqrt_sq : ∀ b, (TinnerSqrt b) ^ 2 = Tinner b := fun b => by
    rw [hTinnerSqrt_def, Real.sq_sqrt (hTinner_nn b)]
  have h_pt_enn : ∀ b, (‖TinnerSqrt b‖ₑ : ℝ≥0∞) ^ 2 ≤
      ENNReal.ofReal (A * (rawInd b) ^ 2) +
        ENNReal.ofReal (B * (ρ b) ^ 2 * Tcov b) +
        ENNReal.ofReal (B * (ρ b) ^ 2 * Tchr b) := by
    intro b
    have h_lhs : (‖TinnerSqrt b‖ₑ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (Tinner b) := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        sq_abs, h_TinnerSqrt_sq]
    rw [h_lhs]
    have h_t1_nn : 0 ≤ A * (rawInd b) ^ 2 := mul_nonneg hA_nn (sq_nonneg _)
    have h_t2_nn : 0 ≤ B * (ρ b) ^ 2 * Tcov b :=
      mul_nonneg (mul_nonneg hB_nn (sq_nonneg _)) (hTcov_nn b)
    have h_t3_nn : 0 ≤ B * (ρ b) ^ 2 * Tchr b :=
      mul_nonneg (mul_nonneg hB_nn (sq_nonneg _)) (hTchr_nn b)
    have h_add :
        ENNReal.ofReal (A * (rawInd b) ^ 2 + B * (ρ b) ^ 2 * Tcov b +
            B * (ρ b) ^ 2 * Tchr b) =
          ENNReal.ofReal (A * (rawInd b) ^ 2) +
            ENNReal.ofReal (B * (ρ b) ^ 2 * Tcov b) +
            ENNReal.ofReal (B * (ρ b) ^ 2 * Tchr b) := by
      rw [ENNReal.ofReal_add (add_nonneg h_t1_nn h_t2_nn) h_t3_nn,
          ENNReal.ofReal_add h_t1_nn h_t2_nn]
    rw [← h_add]
    exact ENNReal.ofReal_le_ofReal (h_ptbound b)
  have h_sq_to_lint : (eLpNorm TinnerSqrt 2 μ) ^ 2 =
      ∫⁻ b, (‖TinnerSqrt b‖ₑ : ℝ≥0∞) ^ 2 ∂μ :=
    DifferentialGeometry.Analysis.Integration.eLpNorm_two_sq_eq_lintegral_enorm_sq TinnerSqrt
      (Sobolev.EquivalenceReverse.continuous_sqrt_g_inner_gradFun_self g
        (tensorChartComponentScalar_contMDiff g r s S.toCcTensor α Idx Jdx)).aestronglyMeasurable
  have h_sq_bound : (eLpNorm TinnerSqrt 2 μ) ^ 2 ≤
      ENNReal.ofReal (C_sq * ‖S‖ ^ 2) := by
    rw [h_sq_to_lint]
    set f1 : M → ℝ≥0∞ := fun b => ENNReal.ofReal (A * (rawInd b) ^ 2) with hf1_def
    set f2 : M → ℝ≥0∞ :=
      fun b => ENNReal.ofReal (B * (ρ b) ^ 2 * Tcov b) with hf2_def
    set f3 : M → ℝ≥0∞ :=
      fun b => ENNReal.ofReal (B * (ρ b) ^ 2 * Tchr b) with hf3_def
    have h_lint_mono :
        ∫⁻ b, (‖TinnerSqrt b‖ₑ : ℝ≥0∞) ^ 2 ∂μ ≤ ∫⁻ b, f1 b + f2 b + f3 b ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards with b using h_pt_enn b
    refine h_lint_mono.trans ?_
    have h_atom3 :
        AEStronglyMeasurable
          (fun b : M =>
            (tsupport (fun x : M =>
                ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)).indicator
              (fun b' : M => |scalarOnE (I := I) α
                (tensorChartComponentRaw (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx)
                (extChartAt I α b')|) b)
          μ :=
      aestronglyMeasurable_tsupport_indicator_abs_scalarOnE_raw
        (I := I) (M := M) g r s α S Idx Jdx
    have h_rawInd_sq_eq :
        ∀ b, (rawInd b) ^ 2 =
          ((tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)).indicator
            (fun b' : M => |scalarOnE (I := I) α
              (tensorChartComponentRaw (I := I) (M := M)
                g r s S.toCcTensor α Idx Jdx)
              (extChartAt I α b')|) b) ^ 2 := by
      intro b
      by_cases hb : b ∈ tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
      · have h1 : rawInd b = rawZ b := by
          change (tsupport _).indicator rawZ b = rawZ b
          exact Set.indicator_of_mem hb _
        have h2 :
            (tsupport (fun x : M =>
                ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)).indicator
              (fun b' : M => |scalarOnE (I := I) α
                (tensorChartComponentRaw (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx)
                (extChartAt I α b')|) b = |rawZ b| :=
          Set.indicator_of_mem hb _
        rw [h1, h2, sq_abs]
      · have h1 : rawInd b = 0 := by
          change (tsupport _).indicator rawZ b = 0
          exact Set.indicator_of_notMem hb _
        have h2 :
            (tsupport (fun x : M =>
                ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)).indicator
              (fun b' : M => |scalarOnE (I := I) α
                (tensorChartComponentRaw (I := I) (M := M)
                  g r s S.toCcTensor α Idx Jdx)
                (extChartAt I α b')|) b = 0 :=
          Set.indicator_of_notMem hb _
        rw [h1, h2]
    have h_f1_ae_str : AEStronglyMeasurable f1 μ := by
      have h_sq : AEStronglyMeasurable (fun b : M => (rawInd b) ^ 2) μ := by
        have : (fun b : M => (rawInd b) ^ 2) =
            (fun b : M =>
              ((tsupport (fun x : M =>
                  ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)).indicator
                (fun b' : M => |scalarOnE (I := I) α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s S.toCcTensor α Idx Jdx)
                  (extChartAt I α b')|) b) ^ 2) := by
          funext b; exact h_rawInd_sq_eq b
        rw [this]
        exact (continuous_pow 2).comp_aestronglyMeasurable h_atom3
      have h_A_sq : AEStronglyMeasurable (fun b : M => A * (rawInd b) ^ 2) μ :=
        h_sq.const_mul A
      exact (ENNReal.continuous_ofReal.comp_aestronglyMeasurable h_A_sq :
        AEStronglyMeasurable (fun b : M => ENNReal.ofReal (A * (rawInd b) ^ 2)) μ)
    have h_f1_aemeas : AEMeasurable f1 μ := h_f1_ae_str.aemeasurable
    have h_atom1 :
        AEStronglyMeasurable
          (fun b : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b *
              Real.sqrt
                (∑ k : Fin (Module.finrank ℝ E),
                  ‖(trivializationAt (TensorRSModel r s ℝ E)
                      (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                        ℝ b
                    (chartTensorRSCovariantDerivative (I := I) r s g α
                      (fun b' => S.toCcTensor.toSection b')
                      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b)‖ ^ 2))
          μ :=
      aestronglyMeasurable_pou_mul_sqrt_sum_triv_chart_cov
        (I := I) (M := M) g r s α S
    have h_rho_Tcov_sq_eq : ∀ b,
        (ρ b) ^ 2 * Tcov b =
          (((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b *
            Real.sqrt
              (∑ k : Fin (Module.finrank ℝ E),
                ‖(trivializationAt (TensorRSModel r s ℝ E)
                    (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                      ℝ b
                  (chartTensorRSCovariantDerivative (I := I) r s g α
                    (fun b' => S.toCcTensor.toSection b')
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b)‖ ^ 2)) ^ 2 := by
      intro b
      have h_sum_eq :
          (∑ k : Fin (Module.finrank ℝ E),
              ‖(trivializationAt (TensorRSModel r s ℝ E)
                  (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                    ℝ b
                (chartTensorRSCovariantDerivative (I := I) r s g α
                  (fun b' => S.toCcTensor.toSection b')
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b)‖ ^ 2) = Tcov b := by
        rw [hTcov_def]
      have h_eq_inside :
          Real.sqrt
              (∑ k : Fin (Module.finrank ℝ E),
                ‖(trivializationAt (TensorRSModel r s ℝ E)
                    (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                      ℝ b
                  (chartTensorRSCovariantDerivative (I := I) r s g α
                    (fun b' => S.toCcTensor.toSection b')
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b)‖ ^ 2) =
            Real.sqrt (Tcov b) := by
        rw [h_sum_eq]
      rw [hρ_def, h_eq_inside, mul_pow,
        show Real.sqrt (Tcov b) ^ 2 = Tcov b from Real.sq_sqrt (hTcov_nn b)]
    have h_f2_ae_str : AEStronglyMeasurable f2 μ := by
      have h_sq : AEStronglyMeasurable (fun b : M => (ρ b) ^ 2 * Tcov b) μ := by
        have hfun_eq :
            (fun b : M => (ρ b) ^ 2 * Tcov b) =
              (fun b : M =>
                (((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b *
                  Real.sqrt
                    (∑ k : Fin (Module.finrank ℝ E),
                      ‖(trivializationAt (TensorRSModel r s ℝ E)
                          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                            ℝ b
                        (chartTensorRSCovariantDerivative (I := I) r s g α
                          (fun b' => S.toCcTensor.toSection b')
                          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b)‖ ^ 2)) ^ 2) := by
          funext b; exact h_rho_Tcov_sq_eq b
        rw [hfun_eq]
        exact (continuous_pow 2).comp_aestronglyMeasurable h_atom1
      have h_B_sq : AEStronglyMeasurable
          (fun b : M => B * ((ρ b) ^ 2 * Tcov b)) μ := h_sq.const_mul B
      have hrearr : (fun b : M => B * ((ρ b) ^ 2 * Tcov b)) =
          (fun b : M => B * (ρ b) ^ 2 * Tcov b) := by
        funext b; ring
      rw [hrearr] at h_B_sq
      exact ENNReal.continuous_ofReal.comp_aestronglyMeasurable h_B_sq
    have h_f2_aemeas : AEMeasurable f2 μ := h_f2_ae_str.aemeasurable
    have h_split12 :
        ∫⁻ b, f1 b + f2 b + f3 b ∂μ =
          ∫⁻ b, f1 b ∂μ + ∫⁻ b, f2 b + f3 b ∂μ := by
      have hg_eq :
          (fun b : M => f1 b + f2 b + f3 b) =
            (fun b : M => f1 b + (f2 b + f3 b)) := by
        funext b; rw [add_assoc]
      rw [show (∫⁻ b, f1 b + f2 b + f3 b ∂μ) =
          ∫⁻ b, f1 b + (f2 b + f3 b) ∂μ from by rw [hg_eq]]
      exact lintegral_add_left' h_f1_aemeas _
    have h_split23 :
        ∫⁻ b, f2 b + f3 b ∂μ = ∫⁻ b, f2 b ∂μ + ∫⁻ b, f3 b ∂μ :=
      lintegral_add_left' h_f2_aemeas _
    rw [h_split12, h_split23]
    have h_G4_S : eLpNorm rawInd 2 μ ≤ ENNReal.ofReal C₄ * (‖S‖₊ : ℝ≥0∞) := by
      have := h_G4 S Idx Jdx
      have h_fun_eq :
          (fun b : M =>
            (tsupport (fun x : M =>
                ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)).indicator
              (fun b' : M =>
                scalarOnE (I := I) α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s S.toCcTensor α Idx Jdx)
                  (extChartAt I α b')) b) = rawInd := by
        funext b; rfl
      rw [h_fun_eq] at this
      exact this
    have h_f1_int : ∫⁻ b, f1 b ∂μ ≤ ENNReal.ofReal (A * C₄ ^ 2 * ‖S‖ ^ 2) := by
      have h_f1_eq :
          ∀ b, f1 b = ENNReal.ofReal A * (‖rawInd b‖ₑ : ℝ≥0∞) ^ 2 := by
        intro b
        have h_enn_sq : (‖rawInd b‖ₑ : ℝ≥0∞) ^ 2 =
            ENNReal.ofReal ((rawInd b) ^ 2) := by
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        change ENNReal.ofReal (A * (rawInd b) ^ 2) =
          ENNReal.ofReal A * (‖rawInd b‖ₑ : ℝ≥0∞) ^ 2
        rw [h_enn_sq, ENNReal.ofReal_mul hA_nn]
      have h_int_eq :
          ∫⁻ b, f1 b ∂μ =
            ENNReal.ofReal A * ∫⁻ b, (‖rawInd b‖ₑ : ℝ≥0∞) ^ 2 ∂μ := by
        rw [show (∫⁻ b, f1 b ∂μ) =
            ∫⁻ b, ENNReal.ofReal A * (‖rawInd b‖ₑ : ℝ≥0∞) ^ 2 ∂μ from by
          refine lintegral_congr ?_; intro b; exact h_f1_eq b]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have h_G4_sq : (eLpNorm rawInd 2 μ) ^ 2 ≤
          ENNReal.ofReal (C₄ ^ 2 * ‖S‖ ^ 2) := by
        have h_pow_mono := pow_le_pow_left' h_G4_S 2
        have h_pow_rhs :
            (ENNReal.ofReal C₄ * (‖S‖₊ : ℝ≥0∞)) ^ 2 =
              ENNReal.ofReal (C₄ ^ 2 * ‖S‖ ^ 2) := by
          rw [mul_pow, ← ENNReal.ofReal_pow hC₄_nn,
            show ((‖S‖₊ : ℝ≥0∞)) ^ 2 = ENNReal.ofReal (‖S‖ ^ 2) from by
              rw [show ((‖S‖₊ : ℝ≥0∞)) = ENNReal.ofReal ‖S‖ from
                  coe_nnnorm_eq_ofReal_norm S,
                ← ENNReal.ofReal_pow (norm_nonneg _)],
            ← ENNReal.ofReal_mul (by positivity)]
        rw [h_pow_rhs] at h_pow_mono
        exact h_pow_mono
      have h_G4_sq_lint :
          ∫⁻ b, (‖rawInd b‖ₑ : ℝ≥0∞) ^ 2 ∂μ ≤
            ENNReal.ofReal (C₄ ^ 2 * ‖S‖ ^ 2) := by
        rw [← DifferentialGeometry.Analysis.Integration.eLpNorm_two_sq_eq_lintegral_enorm_sq
          rawInd (aestronglyMeasurable_of_eLpNorm_ne_top
            (h_G4_S.trans_lt (by finiteness)).ne)]
        exact h_G4_sq
      calc ∫⁻ b, f1 b ∂μ
          = ENNReal.ofReal A * ∫⁻ b, (‖rawInd b‖ₑ : ℝ≥0∞) ^ 2 ∂μ := h_int_eq
        _ ≤ ENNReal.ofReal A * ENNReal.ofReal (C₄ ^ 2 * ‖S‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h_G4_sq_lint (zero_le)
        _ = ENNReal.ofReal (A * (C₄ ^ 2 * ‖S‖ ^ 2)) :=
            (ENNReal.ofReal_mul hA_nn).symm
        _ = ENNReal.ofReal (A * C₄ ^ 2 * ‖S‖ ^ 2) := by congr 1; ring
    have h_G2_S := h_G2 S
    have h_f2_int : ∫⁻ b, f2 b ∂μ ≤ ENNReal.ofReal (B * C₂ ^ 2 * ‖S‖ ^ 2) := by
      set h2 : M → ℝ := fun b : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) b *
          Real.sqrt
            (∑ k : Fin (Module.finrank ℝ E),
              ‖(trivializationAt (TensorRSModel r s ℝ E)
                  (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt
                    ℝ b
                (chartTensorRSCovariantDerivative (I := I) r s g α
                  (fun b' => S.toCcTensor.toSection b')
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k) b)‖ ^ 2)
        with hh2_def
      have h_f2_eq :
          ∀ b, f2 b = ENNReal.ofReal B * (‖h2 b‖ₑ : ℝ≥0∞) ^ 2 := by
        intro b
        have h_rho_Tcov : (ρ b) ^ 2 * Tcov b = (h2 b) ^ 2 := h_rho_Tcov_sq_eq b
        have h_enn_sq : (‖h2 b‖ₑ : ℝ≥0∞) ^ 2 =
            ENNReal.ofReal ((h2 b) ^ 2) := by
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        change ENNReal.ofReal (B * (ρ b) ^ 2 * Tcov b) =
          ENNReal.ofReal B * (‖h2 b‖ₑ : ℝ≥0∞) ^ 2
        rw [h_enn_sq, show B * (ρ b) ^ 2 * Tcov b = B * ((ρ b) ^ 2 * Tcov b)
          from by ring, h_rho_Tcov, ENNReal.ofReal_mul hB_nn]
      have h_int_eq :
          ∫⁻ b, f2 b ∂μ =
            ENNReal.ofReal B * ∫⁻ b, (‖h2 b‖ₑ : ℝ≥0∞) ^ 2 ∂μ := by
        rw [show (∫⁻ b, f2 b ∂μ) =
            ∫⁻ b, ENNReal.ofReal B * (‖h2 b‖ₑ : ℝ≥0∞) ^ 2 ∂μ from by
          refine lintegral_congr ?_; intro b; exact h_f2_eq b]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have h_G2_sq : (eLpNorm h2 2 μ) ^ 2 ≤
          ENNReal.ofReal (C₂ ^ 2 * ‖S‖ ^ 2) := by
        have h_pow_mono := pow_le_pow_left' h_G2_S 2
        have h_pow_rhs :
            (ENNReal.ofReal C₂ * (‖S‖₊ : ℝ≥0∞)) ^ 2 =
              ENNReal.ofReal (C₂ ^ 2 * ‖S‖ ^ 2) := by
          rw [mul_pow, ← ENNReal.ofReal_pow hC₂_nn,
            show ((‖S‖₊ : ℝ≥0∞)) ^ 2 = ENNReal.ofReal (‖S‖ ^ 2) from by
              rw [show ((‖S‖₊ : ℝ≥0∞)) = ENNReal.ofReal ‖S‖ from
                  coe_nnnorm_eq_ofReal_norm S,
                ← ENNReal.ofReal_pow (norm_nonneg _)],
            ← ENNReal.ofReal_mul (by positivity)]
        rw [h_pow_rhs] at h_pow_mono
        exact h_pow_mono
      have h_G2_sq_lint :
          ∫⁻ b, (‖h2 b‖ₑ : ℝ≥0∞) ^ 2 ∂μ ≤
            ENNReal.ofReal (C₂ ^ 2 * ‖S‖ ^ 2) := by
        rw [← DifferentialGeometry.Analysis.Integration.eLpNorm_two_sq_eq_lintegral_enorm_sq
          h2 h_atom1]
        exact h_G2_sq
      calc ∫⁻ b, f2 b ∂μ
          = ENNReal.ofReal B * ∫⁻ b, (‖h2 b‖ₑ : ℝ≥0∞) ^ 2 ∂μ := h_int_eq
        _ ≤ ENNReal.ofReal B * ENNReal.ofReal (C₂ ^ 2 * ‖S‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h_G2_sq_lint (zero_le)
        _ = ENNReal.ofReal (B * (C₂ ^ 2 * ‖S‖ ^ 2)) :=
            (ENNReal.ofReal_mul hB_nn).symm
        _ = ENNReal.ofReal (B * C₂ ^ 2 * ‖S‖ ^ 2) := by congr 1; ring
    have h_f3_int : ∫⁻ b, f3 b ∂μ ≤ ENNReal.ofReal (C₃ * ‖S‖ ^ 2) := by
      set TIP : M → ℝ := fun b : M =>
        tensorInnerPointwise (I := I) (M := M) g r s b
          (S.toCcTensor.toFun b) (S.toCcTensor.toFun b) with hTIP_def
      have hTIP_nn : ∀ b, 0 ≤ TIP b := fun b =>
        tensorInnerPointwise_nonneg (I := I) (M := M) g r s b _
      have h_pt_f3 : ∀ b, B * (ρ b) ^ 2 * Tchr b ≤ C₃ * TIP b := by
        intro b
        by_cases hb : b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
        · have h_rho_le_one : ρ b ≤ 1 := by
            rw [hρ_def]; exact (chartAtlasPOU I M).le_one α b
          have h_rho_nn_b : 0 ≤ ρ b := hρ_nn b
          have h_rho_sq_le_one : (ρ b) ^ 2 ≤ 1 := by
            rw [sq]
            calc ρ b * ρ b ≤ 1 * 1 :=
                  mul_le_mul h_rho_le_one h_rho_le_one h_rho_nn_b zero_le_one
              _ = 1 := by ring
          have h_Tchr_TIP_b : Tchr b ≤ Cchr * TIP b := by
            rw [hTchr_def, hTIP_def]; exact h_Tchr_TIP S.toCcTensor hb
          have h_Tchr_nn_b : 0 ≤ Tchr b := hTchr_nn b
          have h_B_rho_sq_le : B * (ρ b) ^ 2 ≤ B := by
            have : B * (ρ b) ^ 2 ≤ B * 1 :=
              mul_le_mul_of_nonneg_left h_rho_sq_le_one hB_nn
            linarith
          calc B * (ρ b) ^ 2 * Tchr b
              ≤ B * Tchr b := mul_le_mul_of_nonneg_right h_B_rho_sq_le h_Tchr_nn_b
            _ ≤ B * (Cchr * TIP b) := mul_le_mul_of_nonneg_left h_Tchr_TIP_b hB_nn
            _ = C₃ * TIP b := by rw [hC₃_def]; ring
        · have h_ρ_zero : ρ b = 0 := by
            by_contra hne; exact hb (subset_tsupport _ hne)
          have hRHS_nn : 0 ≤ C₃ * TIP b := mul_nonneg hC₃_nn (hTIP_nn b)
          rw [h_ρ_zero]; simpa using hRHS_nn
      have h_pt_enn3 : ∀ b, f3 b ≤ ENNReal.ofReal (C₃ * TIP b) := by
        intro b
        rw [hf3_def]
        exact ENNReal.ofReal_le_ofReal (h_pt_f3 b)
      have h_mono : ∫⁻ b, f3 b ∂μ ≤ ∫⁻ b, ENNReal.ofReal (C₃ * TIP b) ∂μ :=
        lintegral_mono h_pt_enn3
      have h_TIP_int : Integrable TIP μ := by
        rw [hμ_def, hTIP_def]
        exact SmoothCcTensor.integrable_inner_cross (I := I) (M := M)
          S.toCcTensor S.toCcTensor
      have h_CTIP_int : Integrable (fun b => C₃ * TIP b) μ := h_TIP_int.const_mul C₃
      have h_CTIP_ae_nn : 0 ≤ᵐ[μ] (fun b => C₃ * TIP b) :=
        Filter.Eventually.of_forall (fun b => mul_nonneg hC₃_nn (hTIP_nn b))
      have h_lint_to_int :
          ∫⁻ b, ENNReal.ofReal (C₃ * TIP b) ∂μ =
            ENNReal.ofReal (∫ b, C₃ * TIP b ∂μ) :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_CTIP_int h_CTIP_ae_nn).symm
      have h_int_TIP_le : ∫ b, TIP b ∂μ ≤ ‖S‖ ^ 2 := by
        have h_l2_eq : ∫ b, TIP b ∂μ = ‖S.toCcTensor‖ ^ 2 := by
          rw [hTIP_def, hμ_def]
          have h_eq : ∫ b,
              tensorInnerPointwise (I := I) (M := M) g r s b
                (S.toCcTensor.toFun b) (S.toCcTensor.toFun b)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
            tensorL2Inner (I := I) (M := M) g r s
              S.toCcTensor.toFun S.toCcTensor.toFun := rfl
          rw [h_eq, ← SmoothCcTensor.norm_sq_eq_inner_self
            (I := I) (M := M) S.toCcTensor]
        rw [h_l2_eq]
        exact SmoothCcTensorH1.l2NormSq_le_h1NormSq S
      have h_int_CTIP_le : ∫ b, C₃ * TIP b ∂μ ≤ C₃ * ‖S‖ ^ 2 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left h_int_TIP_le hC₃_nn
      calc ∫⁻ b, f3 b ∂μ
          ≤ ∫⁻ b, ENNReal.ofReal (C₃ * TIP b) ∂μ := h_mono
        _ = ENNReal.ofReal (∫ b, C₃ * TIP b ∂μ) := h_lint_to_int
        _ ≤ ENNReal.ofReal (C₃ * ‖S‖ ^ 2) :=
            ENNReal.ofReal_le_ofReal h_int_CTIP_le
    have h_sum_le :
        ∫⁻ b, f1 b ∂μ + (∫⁻ b, f2 b ∂μ + ∫⁻ b, f3 b ∂μ) ≤
          ENNReal.ofReal (A * C₄ ^ 2 * ‖S‖ ^ 2) +
            (ENNReal.ofReal (B * C₂ ^ 2 * ‖S‖ ^ 2) +
              ENNReal.ofReal (C₃ * ‖S‖ ^ 2)) :=
      add_le_add h_f1_int (add_le_add h_f2_int h_f3_int)
    refine h_sum_le.trans ?_
    have hA_sq_nn : 0 ≤ A * C₄ ^ 2 * ‖S‖ ^ 2 :=
      mul_nonneg (mul_nonneg hA_nn (sq_nonneg _)) (sq_nonneg _)
    have hB_sq_nn : 0 ≤ B * C₂ ^ 2 * ‖S‖ ^ 2 :=
      mul_nonneg (mul_nonneg hB_nn (sq_nonneg _)) (sq_nonneg _)
    have hC3_sq_nn : 0 ≤ C₃ * ‖S‖ ^ 2 := mul_nonneg hC₃_nn (sq_nonneg _)
    rw [← ENNReal.ofReal_add hB_sq_nn hC3_sq_nn,
      ← ENNReal.ofReal_add hA_sq_nn (add_nonneg hB_sq_nn hC3_sq_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hC_sq_def]; exact le_of_eq (by ring)
  have h_eLpNorm_le := eLpNorm_two_le_ofReal_sqrt
    (μ := μ) (f := TinnerSqrt) (mul_nonneg hC_sq_nn (sq_nonneg _)) h_sq_bound
  refine h_eLpNorm_le.trans ?_
  have hS_nn : 0 ≤ ‖S‖ := norm_nonneg _
  have h_sqrt_fact : Real.sqrt (C_sq * ‖S‖ ^ 2) = C * ‖S‖ := by
    rw [hC_def, Real.sqrt_mul hC_sq_nn,
      show ‖S‖ ^ 2 = ‖S‖ * ‖S‖ from by ring, Real.sqrt_mul_self hS_nn]
  rw [h_sqrt_fact, ENNReal.ofReal_mul hC_nn,
    show ENNReal.ofReal ‖S‖ = (‖S‖₊ : ℝ≥0∞) from
      (coe_nnnorm_eq_ofReal_norm S).symm]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/NormEstimates/TensorComponent/GradientLpNormPerIndex.lean ======
