-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Local/IntegrationByParts.lean, DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Local/ChartInvariance.lean, DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Global/PartitionOfUnity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Algebra.Support
import Submission.DG.Analysis.Integration.DivergenceTheorem.Local.Formula
import Submission.DG.Geometry.Operator.DirectionalDerivative
import Submission.DG.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import Submission.DG.Analysis.Integration.Measure.Family.Basic
import Submission.DG.Analysis.Calculus.Cutoff.Compact
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Basic.ENNReal.Basic
import Submission.DG.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Submission.DG.Analysis.Integration.Measure.Riemannian.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Local/IntegrationByParts.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def chartImageOfTsupport (α : M) (φ : M → ℝ) : Set E :=
  (extChartAt I α) '' tsupport φ

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma chartImageOfTsupport_isCompact
    (α : M) {φ : M → ℝ}
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    IsCompact (chartImageOfTsupport (I := I) α φ) := by
  unfold chartImageOfTsupport
  have hcontOn : ContinuousOn (extChartAt I α) (tsupport φ) := by
    refine (continuousOn_extChartAt (I := I) α).mono ?_
    intro x hx
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact hφ_support hx
  exact (hφ_compactSupport : IsCompact (tsupport φ)).image_of_continuousOn hcontOn

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma chartImageOfTsupport_subset_target
    (α : M) {φ : M → ℝ}
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    chartImageOfTsupport (I := I) α φ ⊆ (extChartAt I α).target := by
  intro y hy
  rcases hy with ⟨x, hxsupp, hxy⟩
  have hxsrc : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact hφ_support hxsupp
  have : (extChartAt I α) x ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hxsrc
  rwa [hxy] at this

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma chartImageOfTsupport_isClosed
    (α : M) {φ : M → ℝ}
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    IsClosed (chartImageOfTsupport (I := I) α φ) :=
  (chartImageOfTsupport_isCompact (I := I) α hφ_compactSupport hφ_support).isClosed

private def vwIntegrandOnE
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) : E → ℝ :=
  fun y => (extChartAt I α).target.indicator
    (fun z => chartCoeffOnE (I := I) α X i z * chartDensityOnE (I := I) g α z) y

private lemma vwIntegrandOnE_apply_of_mem
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    vwIntegrandOnE (I := I) g α X i y =
      chartCoeffOnE (I := I) α X i y * chartDensityOnE (I := I) g α y :=
  Set.indicator_of_mem hy _

private lemma vwIntegrandOnE_apply_of_notMem
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∉ (extChartAt I α).target) :
    vwIntegrandOnE (I := I) g α X i y = 0 :=
  Set.indicator_of_notMem hy _

private lemma vwIntegrandOnE_contDiffOn_target
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (vwIntegrandOnE (I := I) g α X i) (extChartAt I α).target := by
  have hsmooth : ContDiffOn ℝ ∞
      (fun y : E => chartCoeffOnE (I := I) α X i y * chartDensityOnE (I := I) g α y)
      (extChartAt I α).target :=
    chartCoeffOnE_mul_chartDensityOnE_contDiffOn (I := I) g α X i
  refine hsmooth.congr ?_
  intro y hy
  rw [vwIntegrandOnE_apply_of_mem (I := I) g α X i hy]

private abbrev phiOnE (α : M) (φ : M → ℝ) : E → ℝ :=
  chartPullZero (I := I) α φ

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_apply_of_mem (α : M) (φ : M → ℝ) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    phiOnE (I := I) α φ y = φ ((extChartAt I α).symm y) :=
  Set.indicator_of_mem hy _

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_apply_of_notMem (α : M) (φ : M → ℝ) {y : E}
    (hy : y ∉ (extChartAt I α).target) :
    phiOnE (I := I) α φ y = 0 :=
  Set.indicator_of_notMem hy _

private noncomputable def coeffZero
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) : E → ℝ :=
  by
    classical
    exact (extChartAt I α).target.piecewise
      (chartCoeffOnE (I := I) α X i) (fun _ => 0)

private def chartActionE
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : M → ℝ) : E → ℝ := fun y =>
  ∑ i : Fin (Module.finrank ℝ E),
    coeffZero (I := I) α X i y *
      lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)

private noncomputable def chartCoordZero (α : M) : M → E :=
  by
    classical
    exact (chartAt H α).source.piecewise (fun x => extChartAt I α x) (fun _ => 0)

private noncomputable def chartActionM
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : M → ℝ) : M → ℝ :=
  by
    classical
    exact (chartAt H α).source.indicator
      (fun x => chartActionE (I := I) α X φ (chartCoordZero (I := I) α x))

private lemma coeffZero_meas
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) :
    Measurable (coeffZero (I := I) α X i) := by
  classical
  unfold coeffZero
  exact ContinuousOn.measurable_piecewise
    (chartCoeffOnE_contDiffOn (I := I) α X i).continuousOn
    continuousOn_const (measurableSet_extChartAt_target (I := I) α)

private lemma chartActionE_meas
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : Continuous (phiOnE (I := I) α φ)) :
    Measurable (chartActionE (I := I) α X φ) := by
  unfold chartActionE
  refine Finset.measurable_sum _ (fun i _ => ?_)
  exact (coeffZero_meas (I := I) α X i).mul (measurable_lineDeriv hφ)
omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma chartCoordZero_meas (α : M) :
    Measurable (chartCoordZero (I := I) α) := by
  classical
  unfold chartCoordZero
  have hsource : MeasurableSet (chartAt H α).source :=
    (chartAt H α).open_source.measurableSet
  have hext : ContinuousOn (fun x : M => extChartAt I α x)
      (chartAt H α).source := by
    rw [← extChartAt_source_eq_chartAt_source (I := I)]
    exact continuousOn_extChartAt α
  exact ContinuousOn.measurable_piecewise hext continuousOn_const hsource

private lemma chartActionM_meas
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : Continuous (phiOnE (I := I) α φ)) :
    Measurable (chartActionM (I := I) α X φ) := by
  unfold chartActionM
  exact ((chartActionE_meas (I := I) α X hφ).comp
    (chartCoordZero_meas (I := I) α)).indicator
      (chartAt H α).open_source.measurableSet

private lemma tangent_ae_chart [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} {C : NNReal}
    (hφ_lip : LipschitzWith C (phiOnE (I := I) α φ))
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    tangentSectionAction (I := I) X φ =ᵐ[chartLocalMeasure (I := I) g α]
      chartActionM (I := I) α X φ := by
  classical
  have hdiff : ∀ᵐ y ∂(modelHaar (E := E)),
      DifferentiableAt ℝ (phiOnE (I := I) α φ) y :=
    hφ_lip.ae_differentiableAt
  have hchart : ∀ᵐ x ∂(chartLocalMeasure (I := I) g α),
      x ∈ (chartAt H α).source →
        DifferentiableAt ℝ (phiOnE (I := I) α φ) (extChartAt I α x) :=
    ae_chart_of_haar (I := I) g α
      (measurableSet_of_differentiableAt ℝ (phiOnE (I := I) α φ)) hdiff
  filter_upwards [hchart] with x hx
  by_cases hxsrc : x ∈ (chartAt H α).source
  · have hxext : x ∈ (extChartAt I α).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]
      exact hxsrc
    have hxy : extChartAt I α x ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source hxext
    rw [tangent_chart_diff (I := I) α X hxsrc (hx hxsrc)]
    unfold chartActionM
    rw [Set.indicator_of_mem hxsrc]
    unfold chartCoordZero
    rw [Set.piecewise_eq_of_mem _ _ _ hxsrc]
    unfold chartActionE
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold coeffZero
    rw [Set.piecewise_eq_of_mem _ _ _ hxy]
    unfold chartCoeffOnE
    rw [(extChartAt I α).left_inv hxext]
  · have hxsupp : x ∉ tsupport φ := fun h => hxsrc (hφ_support h)
    have hev : φ =ᶠ[𝓝 x] (fun _ : M => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp hxsupp
    have hmf : mfderiv I 𝓘(ℝ) φ x = 0 := by
      rw [hev.mfderiv_eq, mfderiv_const]
      rfl
    unfold tangentSectionAction chartActionM
    rw [hmf, Set.indicator_of_notMem hxsrc]
    rfl

theorem tangent_aesm [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} {C : NNReal}
    (hφ_lip : LipschitzWith C (chartPullZero (I := I) α φ))
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    AEStronglyMeasurable (tangentSectionAction (I := I) X φ)
      (chartLocalMeasure (I := I) g α) := by
  exact (chartActionM_meas (I := I) α X hφ_lip.continuous).aestronglyMeasurable.congr
    (tangent_ae_chart (I := I) g α X hφ_lip hφ_support).symm
omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phi_cont_of_lip
    (α : M) {φ : M → ℝ} {C : NNReal}
    (hφ_lip : LipschitzWith C (phiOnE (I := I) α φ))
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    Continuous φ := by
  have hext : ContinuousOn (extChartAt I α) (chartAt H α).source := by
    rw [← extChartAt_source_eq_chartAt_source (I := I)]
    exact continuousOn_extChartAt α
  have hcomp : ContinuousOn
      (fun x => phiOnE (I := I) α φ (extChartAt I α x))
      (chartAt H α).source :=
    hφ_lip.continuous.comp_continuousOn hext
  have hφ_on : ContinuousOn φ (chartAt H α).source := by
    refine hcomp.congr ?_
    intro x hx
    have hxext : x ∈ (extChartAt I α).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]
      exact hx
    have hxy : extChartAt I α x ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source hxext
    change φ x = phiOnE (I := I) α φ (extChartAt I α x)
    rw [phiOnE_apply_of_mem (I := I) α φ hxy,
      (extChartAt I α).left_inv hxext]
  exact hφ_on.continuous_of_tsupport_subset
    (chartAt H α).open_source hφ_support
omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_eq_scalarOnE_on_target
    (α : M) (φ : M → ℝ) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    phiOnE (I := I) α φ y = scalarOnE (I := I) α φ y := by
  rw [phiOnE_apply_of_mem (I := I) α φ hy]
  rfl

omit [Module.Finite ℝ E] in
private lemma phiOnE_contDiffOn_target
    (α : M) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    ContDiffOn ℝ ∞ (phiOnE (I := I) α φ) (extChartAt I α).target := by
  have hsmooth : ContDiffOn ℝ ∞
      (scalarOnE (I := I) α φ) (extChartAt I α).target :=
    scalarOnE_contDiffOn (I := I) α hφ
  refine hsmooth.congr ?_
  intro y hy
  exact phiOnE_eq_scalarOnE_on_target (I := I) α φ hy

omit [Module.Finite ℝ E] in
private lemma contDiff_of_smooth_on_open_zero_outside
    {U : Set E} (hU : IsOpen U) {K : Set E} (hK : IsClosed K)
    (hKU : K ⊆ U) {f : E → ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f U)
    (hf_zero : ∀ y, y ∉ K → f y = 0) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact (hf_smooth.contDiffWithinAt hy).contDiffAt (hU.mem_nhds hy)
  · have hyK : y ∉ K := fun h => hy (hKU h)
    have hKc_open : IsOpen Kᶜ := hK.isOpen_compl
    have hf_zero_on : Kᶜ ∈ 𝓝 y := hKc_open.mem_nhds hyK
    have hzero_at : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) y :=
      (contDiff_const).contDiffAt
    refine hzero_at.congr_of_eventuallyEq ?_
    filter_upwards [hf_zero_on] with z hz
    exact hf_zero z hz

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_support_subset_chartImage
    (α : M) (φ : M → ℝ) :
    Function.support (phiOnE (I := I) α φ) ⊆ chartImageOfTsupport (I := I) α φ := by
  intro y hy
  rw [Function.mem_support] at hy
  by_cases hyT : y ∈ (extChartAt I α).target
  · rw [phiOnE_apply_of_mem (I := I) α φ hyT] at hy
    refine ⟨(extChartAt I α).symm y, ?_, ?_⟩
    · exact subset_tsupport _ hy
    · exact (extChartAt I α).right_inv hyT
  · rw [phiOnE_apply_of_notMem (I := I) α φ hyT] at hy
    exact (hy rfl).elim

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_tsupport_subset_chartImage
    (α : M) {φ : M → ℝ}
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    tsupport (phiOnE (I := I) α φ) ⊆ chartImageOfTsupport (I := I) α φ := by
  refine closure_minimal (phiOnE_support_subset_chartImage (I := I) α φ) ?_
  exact chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma phiOnE_hasCompactSupport
    (α : M) {φ : M → ℝ}
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    HasCompactSupport (phiOnE (I := I) α φ) := by
  refine HasCompactSupport.intro
    (chartImageOfTsupport_isCompact (I := I) α hφ_compactSupport hφ_support) ?_
  intro y hy
  by_cases hyT : y ∈ (extChartAt I α).target
  · rw [phiOnE_apply_of_mem (I := I) α φ hyT]
    by_contra hne
    have : (extChartAt I α).symm y ∈ tsupport φ := subset_tsupport _ hne
    have : y ∈ chartImageOfTsupport (I := I) α φ :=
      ⟨(extChartAt I α).symm y, this, (extChartAt I α).right_inv hyT⟩
    exact hy this
  · exact phiOnE_apply_of_notMem (I := I) α φ hyT

omit [Module.Finite ℝ E] in
private lemma phiOnE_contDiff [I.Boundaryless]
    (α : M) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    ContDiff ℝ ∞ (phiOnE (I := I) α φ) := by
  refine contDiff_of_smooth_on_open_zero_outside (U := (extChartAt I α).target)
    (isOpen_extChartAt_target (I := I) α)
    (K := chartImageOfTsupport (I := I) α φ)
    (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
    (chartImageOfTsupport_subset_target (I := I) α hφ_support) ?_ ?_
  · exact phiOnE_contDiffOn_target (I := I) α hφ
  · intro y hy
    by_cases hyT : y ∈ (extChartAt I α).target
    · rw [phiOnE_apply_of_mem (I := I) α φ hyT]
      by_contra hne
      have : (extChartAt I α).symm y ∈ tsupport φ := subset_tsupport _ hne
      have : y ∈ chartImageOfTsupport (I := I) α φ :=
        ⟨(extChartAt I α).symm y, this, (extChartAt I α).right_inv hyT⟩
      exact hy this
    · exact phiOnE_apply_of_notMem (I := I) α φ hyT

private lemma vwIntegrandOnE_differentiableOn_target [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) :
    ∀ y ∈ (extChartAt I α).target,
      DifferentiableAt ℝ (vwIntegrandOnE (I := I) g α X i) y := by
  intro y hy
  have hOpen := isOpen_extChartAt_target (I := I) α
  have h_at : ContDiffWithinAt ℝ ∞
      (vwIntegrandOnE (I := I) g α X i) (extChartAt I α).target y :=
    vwIntegrandOnE_contDiffOn_target (I := I) g α X i y hy
  exact ((h_at.contDiffAt (hOpen.mem_nhds hy)).differentiableAt (by simp))

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma fderiv_phiOnE_eq_fderiv_scalarOnE [I.Boundaryless]
    (α : M) (φ : M → ℝ)
    {y : E} (hy : y ∈ (extChartAt I α).target) :
    fderiv ℝ (phiOnE (I := I) α φ) y =
      fderiv ℝ (scalarOnE (I := I) α φ) y := by
  have hOpen : IsOpen (extChartAt I α).target := isOpen_extChartAt_target (I := I) α
  have h_eq : phiOnE (I := I) α φ =ᶠ[𝓝 y] scalarOnE (I := I) α φ := by
    filter_upwards [hOpen.mem_nhds hy] with z hz
    exact phiOnE_eq_scalarOnE_on_target (I := I) α φ hz
  exact Filter.EventuallyEq.fderiv_eq h_eq

private theorem ibp_per_index [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (i : Fin (Module.finrank ℝ E)) :
    ∫ y, vwIntegrandOnE (I := I) g α X i y *
        fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
        ∂(modelHaar (E := E)) =
      -∫ y, fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) *
          phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) := by
  have hphi_smooth : ContDiff ℝ ∞ (phiOnE (I := I) α φ) :=
    phiOnE_contDiff (I := I) α hφ hφ_compactSupport hφ_support
  have hphi_compactSupport : HasCompactSupport (phiOnE (I := I) α φ) :=
    phiOnE_hasCompactSupport (I := I) α hφ_compactSupport hφ_support
  have hvw_diff_on_target := vwIntegrandOnE_differentiableOn_target (I := I) g α X i
  have hphi_tsupp_in_target : tsupport (phiOnE (I := I) α φ) ⊆
      (extChartAt I α).target := by
    refine (phiOnE_tsupport_subset_chartImage (I := I) α hφ_compactSupport hφ_support).trans ?_
    exact chartImageOfTsupport_subset_target (I := I) α hφ_support
  have hvw_diff_tsupp_phi : ∀ y ∈ tsupport (phiOnE (I := I) α φ),
      DifferentiableAt ℝ (vwIntegrandOnE (I := I) g α X i) y :=
    fun y hy => hvw_diff_on_target y (hphi_tsupp_in_target hy)
  have hphi_diff : ∀ y, DifferentiableAt ℝ (phiOnE (I := I) α φ) y :=
    fun y => hphi_smooth.differentiable (by simp) |>.differentiableAt
  have hphi_diff_tsupp_vw : ∀ y ∈ tsupport (vwIntegrandOnE (I := I) g α X i),
      DifferentiableAt ℝ (phiOnE (I := I) α φ) y :=
    fun y _ => hphi_diff y
  have hvw_cont : ContinuousOn (vwIntegrandOnE (I := I) g α X i)
      (extChartAt I α).target :=
    (vwIntegrandOnE_contDiffOn_target (I := I) g α X i).continuousOn
  have hphi_cont : Continuous (phiOnE (I := I) α φ) := hphi_smooth.continuous
  have hvw_cont_on_tsupp : ContinuousOn (vwIntegrandOnE (I := I) g α X i)
      (tsupport (phiOnE (I := I) α φ)) :=
    hvw_cont.mono hphi_tsupp_in_target
  have : IsFiniteMeasureOnCompacts (modelHaar (E := E)) := by infer_instance
  have hI1_smooth : ContDiff ℝ ∞
      (fun y => vwIntegrandOnE (I := I) g α X i y * phiOnE (I := I) α φ y) := by
    refine contDiff_of_smooth_on_open_zero_outside (U := (extChartAt I α).target)
      (isOpen_extChartAt_target (I := I) α)
      (K := chartImageOfTsupport (I := I) α φ)
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
      (chartImageOfTsupport_subset_target (I := I) α hφ_support) ?_ ?_
    · exact (vwIntegrandOnE_contDiffOn_target (I := I) g α X i).mul
        ((phiOnE_contDiff (I := I) α hφ hφ_compactSupport hφ_support).contDiffOn)
    · intro y hy
      have hphi_zero : phiOnE (I := I) α φ y = 0 := by
        by_cases hyT : y ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hyT]
          by_contra hne
          have : (extChartAt I α).symm y ∈ tsupport φ := subset_tsupport _ hne
          exact hy ⟨(extChartAt I α).symm y, this, (extChartAt I α).right_inv hyT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hyT
      rw [hphi_zero, mul_zero]
  have hI1_compactSupport : HasCompactSupport
      (fun y => vwIntegrandOnE (I := I) g α X i y * phiOnE (I := I) α φ y) :=
    hphi_compactSupport.mul_left
  have hfg_int : Integrable
      (fun y => vwIntegrandOnE (I := I) g α X i y * phiOnE (I := I) α φ y)
      (modelHaar (E := E)) :=
    hI1_smooth.continuous.integrable_of_hasCompactSupport hI1_compactSupport
  have hI2_smooth : ContDiff ℝ ∞
      (fun y => fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) * phiOnE (I := I) α φ y) := by
    refine contDiff_of_smooth_on_open_zero_outside (U := (extChartAt I α).target)
      (isOpen_extChartAt_target (I := I) α)
      (K := chartImageOfTsupport (I := I) α φ)
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
      (chartImageOfTsupport_subset_target (I := I) α hφ_support) ?_ ?_
    · have hvw_fderiv : ContDiffOn ℝ ∞
          (fderiv ℝ (vwIntegrandOnE (I := I) g α X i))
          (extChartAt I α).target :=
        (vwIntegrandOnE_contDiffOn_target (I := I) g α X i).fderiv_of_isOpen
          (isOpen_extChartAt_target (I := I) α) (by rw [ENat.coe_top_add_one])
      have hbasis_const : ContDiffOn ℝ ∞ (fun _ : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          (extChartAt I α).target := contDiffOn_const
      have hpartial : ContDiffOn ℝ ∞
          (fun y => fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) (extChartAt I α).target :=
        hvw_fderiv.clm_apply hbasis_const
      exact hpartial.mul ((phiOnE_contDiff (I := I) α hφ hφ_compactSupport hφ_support).contDiffOn)
    · intro y hy
      have hphi_zero : phiOnE (I := I) α φ y = 0 := by
        by_cases hyT : y ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hyT]
          by_contra hne
          have : (extChartAt I α).symm y ∈ tsupport φ := subset_tsupport _ hne
          exact hy ⟨(extChartAt I α).symm y, this, (extChartAt I α).right_inv hyT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hyT
      rw [hphi_zero, mul_zero]
  have hI2_compactSupport : HasCompactSupport
      (fun y => fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) * phiOnE (I := I) α φ y) :=
    hphi_compactSupport.mul_left
  have hf'g_int : Integrable
      (fun y => fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i) * phiOnE (I := I) α φ y)
      (modelHaar (E := E)) :=
    hI2_smooth.continuous.integrable_of_hasCompactSupport hI2_compactSupport
  have hI3_smooth : ContDiff ℝ ∞
      (fun y => vwIntegrandOnE (I := I) g α X i y *
          fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) := by
    refine contDiff_of_smooth_on_open_zero_outside (U := (extChartAt I α).target)
      (isOpen_extChartAt_target (I := I) α)
      (K := chartImageOfTsupport (I := I) α φ)
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
      (chartImageOfTsupport_subset_target (I := I) α hφ_support) ?_ ?_
    · have hphi_smooth_total : ContDiff ℝ ∞ (phiOnE (I := I) α φ) := hphi_smooth
      have hphi_fderiv_total : ContDiff ℝ ∞ (fderiv ℝ (phiOnE (I := I) α φ)) := by
        have := hphi_smooth_total.fderiv_right (m := ∞) (by rw [ENat.coe_top_add_one])
        exact this
      have hphi_fderiv : ContDiffOn ℝ ∞ (fderiv ℝ (phiOnE (I := I) α φ))
          (extChartAt I α).target := hphi_fderiv_total.contDiffOn
      have hbasis_const : ContDiffOn ℝ ∞ (fun _ : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          (extChartAt I α).target := contDiffOn_const
      have hpartial : ContDiffOn ℝ ∞
          (fun y => fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
          (extChartAt I α).target :=
        hphi_fderiv.clm_apply hbasis_const
      exact (vwIntegrandOnE_contDiffOn_target (I := I) g α X i).mul hpartial
    · intro y hy
      have hKc_open : IsOpen (chartImageOfTsupport (I := I) α φ)ᶜ :=
        (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support).isOpen_compl
      have hphi_zero_on_nhd : phiOnE (I := I) α φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [hKc_open.mem_nhds hy] with z hz
        by_cases hzT : z ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hzT]
          by_contra hne
          have : (extChartAt I α).symm z ∈ tsupport φ := subset_tsupport _ hne
          exact hz ⟨(extChartAt I α).symm z, this, (extChartAt I α).right_inv hzT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hzT
      have hfderiv_zero : fderiv ℝ (phiOnE (I := I) α φ) y =
          fderiv ℝ (fun _ : E => (0 : ℝ)) y :=
        hphi_zero_on_nhd.fderiv_eq
      rw [hfderiv_zero]
      have hfderiv_const_zero : fderiv ℝ (fun _ : E => (0 : ℝ)) y = 0 := by
        rw [show (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) from rfl]
        rw [fderiv_const]
        rfl
      rw [hfderiv_const_zero]
      simp
  have hI3_compactSupport : HasCompactSupport
      (fun y => vwIntegrandOnE (I := I) g α X i y *
          fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) := by
    refine HasCompactSupport.intro
      (chartImageOfTsupport_isCompact (I := I) α hφ_compactSupport hφ_support) ?_
    intro y hy
    have hKc_open : IsOpen (chartImageOfTsupport (I := I) α φ)ᶜ :=
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support).isOpen_compl
    have hphi_zero_on_nhd : phiOnE (I := I) α φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [hKc_open.mem_nhds hy] with z hz
      by_cases hzT : z ∈ (extChartAt I α).target
      · rw [phiOnE_apply_of_mem (I := I) α φ hzT]
        by_contra hne
        have : (extChartAt I α).symm z ∈ tsupport φ := subset_tsupport _ hne
        exact hz ⟨(extChartAt I α).symm z, this, (extChartAt I α).right_inv hzT⟩
      · exact phiOnE_apply_of_notMem (I := I) α φ hzT
    have hfderiv_zero : fderiv ℝ (phiOnE (I := I) α φ) y =
        fderiv ℝ (fun _ : E => (0 : ℝ)) y :=
      hphi_zero_on_nhd.fderiv_eq
    rw [hfderiv_zero]
    have hfderiv_const_zero : fderiv ℝ (fun _ : E => (0 : ℝ)) y = 0 := by
      rw [show (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) from rfl]
      rw [fderiv_const]
      rfl
    rw [hfderiv_const_zero]
    simp
  have hfg'_int : Integrable
      (fun y => vwIntegrandOnE (I := I) g α X i y *
          fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
      (modelHaar (E := E)) :=
    hI3_smooth.continuous.integrable_of_hasCompactSupport hI3_compactSupport
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g_int hfg'_int hfg_int
    hvw_diff_tsupp_phi hphi_diff_tsupp_vw

private theorem ibp_lip_index [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} {C : NNReal}
    (hφ_lip : LipschitzWith C (phiOnE (I := I) α φ))
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (i : Fin (Module.finrank ℝ E)) :
    (∫ y, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
            phiOnE (I := I) α φ y ∂(modelHaar (E := E)) =
        -∫ y, vwIntegrandOnE (I := I) g α X i y *
            lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          ∂(modelHaar (E := E))) ∧
      Integrable (fun y =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
          phiOnE (I := I) α φ y) (modelHaar (E := E)) ∧
      Integrable (fun y => vwIntegrandOnE (I := I) g α X i y *
        lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
        (modelHaar (E := E)) := by
  let K : Set E := chartImageOfTsupport (I := I) α φ
  let U : Set E := (extChartAt I α).target
  have hK : IsCompact K := by
    simpa only [K] using
      chartImageOfTsupport_isCompact (I := I) α hφ_compactSupport hφ_support
  have hU : IsOpen U := by
    simpa only [U] using isOpen_extChartAt_target (I := I) α
  have hKU : K ⊆ U := by
    simpa only [K, U] using
      chartImageOfTsupport_subset_target (I := I) α hφ_support
  obtain ⟨χ, hχ_smooth, hχ_compact, hχ_one, hχ_support, _hχ_range⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact hK hU hKU
  let q : E → ℝ := fun y => χ y * vwIntegrandOnE (I := I) g α X i y
  have hq_smooth : ContDiff ℝ ∞ q := by
    have hsmul := DifferentialGeometry.Analysis.contDiff_cutoff_smul
      hU hχ_smooth hχ_support
        (vwIntegrandOnE_contDiffOn_target (I := I) g α X i)
    simpa only [q, smul_eq_mul] using hsmul
  have hq_compact : HasCompactSupport q := by
    rw [show q = χ * vwIntegrandOnE (I := I) g α X i by rfl]
    exact hχ_compact.mul_right
  obtain ⟨D, hq_lip⟩ : ∃ D, LipschitzWith D q :=
    ContDiff.lipschitzWith_of_hasCompactSupport hq_compact hq_smooth (by simp)
  let v : E := (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i
  have hq_vw_nhds {y : E} (hy : y ∈ K) :
      q =ᶠ[𝓝 y] vwIntegrandOnE (I := I) g α X i := by
    have hχ_one_y : χ =ᶠ[𝓝 y] (1 : E → ℝ) :=
      hχ_one.filter_mono (nhds_le_nhdsSet hy)
    filter_upwards [hχ_one_y] with z hz
    simp only [q, hz, Pi.one_apply, one_mul]
  have hleft_ae :
      (fun y => lineDeriv ℝ (phiOnE (I := I) α φ) y v * q y) =ᵐ[
        modelHaar (E := E)]
      (fun y => vwIntegrandOnE (I := I) g α X i y *
        lineDeriv ℝ (phiOnE (I := I) α φ) y v) :=
    Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ tsupport (phiOnE (I := I) α φ)
      · have hyK : y ∈ K := by
          simpa only [K] using
            phiOnE_tsupport_subset_chartImage (I := I) α hφ_compactSupport hφ_support hy
        change lineDeriv ℝ (phiOnE (I := I) α φ) y v * q y =
          vwIntegrandOnE (I := I) g α X i y *
            lineDeriv ℝ (phiOnE (I := I) α φ) y v
        rw [(hq_vw_nhds hyK).self_of_nhds]
        ring
      · have hline :=
          ((HasFDerivAt.of_notMem_tsupport ℝ hy).hasLineDerivAt v).lineDeriv
        simp only [zero_apply] at hline
        change lineDeriv ℝ (phiOnE (I := I) α φ) y v * q y =
          vwIntegrandOnE (I := I) g α X i y *
            lineDeriv ℝ (phiOnE (I := I) α φ) y v
        rw [hline]
        simp only [zero_mul, mul_zero]
  have hleft := integral_congr_ae hleft_ae
  have hright_ae :
      (fun y => lineDeriv ℝ q y (-v) * phiOnE (I := I) α φ y) =ᵐ[
        modelHaar (E := E)]
      (fun y => -(DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (vwIntegrandOnE (I := I) g α X i) y * phiOnE (I := I) α φ y)) :=
    Filter.Eventually.of_forall fun y => by
      by_cases hy : y ∈ tsupport (phiOnE (I := I) α φ)
      · have hyK : y ∈ K := by
          simpa only [K] using
            phiOnE_tsupport_subset_chartImage (I := I) α hφ_compactSupport hφ_support hy
        have hvw_diff : DifferentiableAt ℝ
            (vwIntegrandOnE (I := I) g α X i) y :=
          vwIntegrandOnE_differentiableOn_target (I := I) g α X i y (hKU hyK)
        have hline : lineDeriv ℝ q y (-v) =
            -DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y := by
          rw [(hq_vw_nhds hyK).lineDeriv_eq]
          rw [hvw_diff.lineDeriv_eq_fderiv]
          simp only [v, DifferentialGeometry.Tensor.Coordinates.partialDeriv, map_neg]
        change lineDeriv ℝ q y (-v) * phiOnE (I := I) α φ y =
          -(DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
            phiOnE (I := I) α φ y)
        rw [hline]
        ring
      · have hφ_zero : phiOnE (I := I) α φ y = 0 :=
          image_eq_zero_of_notMem_tsupport hy
        change lineDeriv ℝ q y (-v) * phiOnE (I := I) α φ y =
          -(DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
            phiOnE (I := I) α φ y)
        rw [hφ_zero]
        simp only [mul_zero, neg_zero]
  have hright :
      ∫ y, lineDeriv ℝ q y (-v) * phiOnE (I := I) α φ y
          ∂(modelHaar (E := E)) =
        -∫ y, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (vwIntegrandOnE (I := I) g α X i) y *
            phiOnE (I := I) α φ y
          ∂(modelHaar (E := E)) := by
    rw [← integral_neg]
    exact integral_congr_ae hright_ae
  have hibp := LipschitzWith.integral_lineDeriv_mul_eq
    (μ := modelHaar (E := E)) hφ_lip hq_lip hq_compact v
  rw [hleft, hright] at hibp
  have heq :
      ∫ y, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
            phiOnE (I := I) α φ y ∂(modelHaar (E := E)) =
        -∫ y, vwIntegrandOnE (I := I) g α X i y *
            lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          ∂(modelHaar (E := E)) := by
    simpa only [v] using (show
      ∫ y, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
            phiOnE (I := I) α φ y ∂(modelHaar (E := E)) =
        -∫ y, vwIntegrandOnE (I := I) g α X i y *
            lineDeriv ℝ (phiOnE (I := I) α φ) y v
          ∂(modelHaar (E := E)) by linarith)
  have hq_int : Integrable q (modelHaar (E := E)) :=
    hq_smooth.continuous.integrable_of_hasCompactSupport hq_compact
  have hphi_int : Integrable (phiOnE (I := I) α φ) (modelHaar (E := E)) :=
    hφ_lip.continuous.integrable_of_hasCompactSupport
      (phiOnE_hasCompactSupport (I := I) α hφ_compactSupport hφ_support)
  have hleft0 : Integrable
      (fun y => lineDeriv ℝ (phiOnE (I := I) α φ) y v * q y)
      (modelHaar (E := E)) := by
    refine (hq_int.smul_of_top_left
      (hφ_lip.memLp_lineDeriv (μ := modelHaar (E := E)) v)).congr ?_
    exact Filter.Eventually.of_forall fun y => by
      change q y * lineDeriv ℝ (phiOnE (I := I) α φ) y v = _
      exact mul_comm _ _
  have hrhs : Integrable
      (fun y => vwIntegrandOnE (I := I) g α X i y *
        lineDeriv ℝ (phiOnE (I := I) α φ) y v)
      (modelHaar (E := E)) :=
    hleft0.congr hleft_ae
  have hright0 : Integrable
      (fun y => lineDeriv ℝ q y (-v) * phiOnE (I := I) α φ y)
      (modelHaar (E := E)) := by
    refine (hphi_int.smul_of_top_left
      (hq_lip.memLp_lineDeriv (μ := modelHaar (E := E)) (-v))).congr ?_
    exact Filter.Eventually.of_forall fun y => by
      change phiOnE (I := I) α φ y * lineDeriv ℝ q y (-v) = _
      exact mul_comm _ _
  have hneg_lhs : Integrable
      (fun y => -(DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (vwIntegrandOnE (I := I) g α X i) y * phiOnE (I := I) α φ y))
      (modelHaar (E := E)) :=
    hright0.congr hright_ae
  have hlhs : Integrable
      (fun y => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (vwIntegrandOnE (I := I) g α X i) y * phiOnE (I := I) α φ y)
      (modelHaar (E := E)) :=
    integrable_neg_iff.mp (hneg_lhs.congr <|
      Filter.Eventually.of_forall fun _ => rfl)
  refine ⟨heq, hlhs, ?_⟩
  simpa only [v] using hrhs

private lemma partialDeriv_vwIntegrandOnE_eq_on_target [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (fun z : E => chartCoeffOnE (I := I) α X i z * chartDensityOnE (I := I) g α z) y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  have hOpen : IsOpen (extChartAt I α).target := isOpen_extChartAt_target (I := I) α
  have h_eq : vwIntegrandOnE (I := I) g α X i =ᶠ[𝓝 y]
      (fun z : E => chartCoeffOnE (I := I) α X i z * chartDensityOnE (I := I) g α z) := by
    filter_upwards [hOpen.mem_nhds hy] with z hz
    exact vwIntegrandOnE_apply_of_mem (I := I) g α X i hz
  rw [h_eq.fderiv_eq]

omit [IsManifold I ∞ M] in
private lemma partialDeriv_phiOnE_eq_on_target [I.Boundaryless]
    (α : M) (φ : M → ℝ) (i : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (scalarOnE (I := I) α φ) y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  rw [fderiv_phiOnE_eq_fderiv_scalarOnE (I := I) α φ hy]

private lemma localDivergence_mul_chartDensity_chart_target_apply [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    chartDensity (I := I) g α ((extChartAt I α).symm y) *
      localDivergence (I := I) g α X ((extChartAt I α).symm y) =
      ∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y := by
  classical
  have hsymm : (extChartAt I α) ((extChartAt I α).symm y) = y :=
    (extChartAt I α).right_inv hy
  have hsymmsrc : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hy
  have hsymmbase : (extChartAt I α).symm y ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hsymmsrc
    exact hsymmsrc
  have hρ_pos : 0 < chartDensity (I := I) g α ((extChartAt I α).symm y) :=
    chartDensity_pos (I := I) g α hsymmbase
  rw [localDivergence_def]
  field_simp
  rw [hsymm]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact (partialDeriv_vwIntegrandOnE_eq_on_target (I := I) g α X i hy).symm

private lemma tangentSectionAction_chart_target_apply [I.Boundaryless]
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {y : E} (hy : y ∈ (extChartAt I α).target) :
    tangentSectionAction (I := I) X φ ((extChartAt I α).symm y) =
      ∑ i : Fin (Module.finrank ℝ E),
        chartCoeff (I := I) α X i ((extChartAt I α).symm y) *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (scalarOnE (I := I) α φ) y := by
  classical
  have hsymmsrc : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hy
  have hsymmchart : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hsymmsrc
    exact hsymmsrc
  have htsa := tangentSectionAction_chartLocal_of_boundaryless (I := I) α X hφ hsymmchart
  rw [htsa]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [(extChartAt I α).right_inv hy]

lemma localDivergence_continuousOn_baseSet [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContinuousOn (localDivergence (I := I) g α X) (chartAt H α).source := by
  have hsmooth : ContMDiffOn I 𝓘(ℝ) ∞ (localDivergence (I := I) g α X)
      ((extChartAt I α).source ∩
        (extChartAt I α) ⁻¹' interior (extChartAt I α).target) :=
    localDivergence_contMDiffOn (I := I) g α X
  have hdomain_eq : (extChartAt I α).source ∩
      (extChartAt I α) ⁻¹' interior (extChartAt I α).target = (chartAt H α).source := by
    ext x
    constructor
    · intro hx
      have h1 : x ∈ (extChartAt I α).source := hx.1
      rw [extChartAt_source_eq_chartAt_source (I := I)] at h1
      exact h1
    · intro hx
      refine ⟨?_, ?_⟩
      · rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx
      · rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
        have : x ∈ (extChartAt I α).source := by
          rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx
        exact (extChartAt I α).map_source this
  rw [← hdomain_eq]
  exact hsmooth.continuousOn

lemma localDivergence_mul_phi_measurable [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ_cont : Continuous φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    Measurable (fun x => localDivergence (I := I) g α X x * φ x) := by
  set s : Set M := (chartAt H α).source
  have hs_open : IsOpen s := (chartAt H α).open_source
  have hs_meas : MeasurableSet s := hs_open.measurableSet
  have hldiv_cont_s : ContinuousOn (localDivergence (I := I) g α X) s :=
    localDivergence_continuousOn_baseSet (I := I) g α X
  have hφ_cont_s : ContinuousOn φ s := hφ_cont.continuousOn
  have hprod_cont_s : ContinuousOn
      (fun x => localDivergence (I := I) g α X x * φ x) s :=
    hldiv_cont_s.mul hφ_cont_s
  have h_zero_off : ∀ x ∉ s, localDivergence (I := I) g α X x * φ x = 0 := by
    intro x hx
    have hxsupp : x ∉ tsupport φ := fun h => hx (hφ_support h)
    have : φ x = 0 := by
      by_contra hne
      exact hxsupp (subset_tsupport _ hne)
    rw [this, mul_zero]
  classical
  have hzero_cont : ContinuousOn (fun _ : M => (0 : ℝ)) sᶜ := continuousOn_const
  have hpiecewise_meas : Measurable (s.piecewise
      (fun x => localDivergence (I := I) g α X x * φ x)
      (fun _ : M => (0 : ℝ))) :=
    hprod_cont_s.measurable_piecewise hzero_cont hs_meas
  have h_eq : (fun x => localDivergence (I := I) g α X x * φ x) =
      s.piecewise (fun x => localDivergence (I := I) g α X x * φ x)
        (fun _ : M => (0 : ℝ)) := by
    funext x
    by_cases hx : x ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, h_zero_off x hx]
  rw [h_eq]
  exact hpiecewise_meas

private lemma lhs_chart_target [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ_cont : Continuous φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    ∫ x, localDivergence (I := I) g α X x * φ x ∂(chartLocalMeasure (I := I) g α) =
      ∫ y in (extChartAt I α).target,
        (∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y) *
            phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) := by
  classical
  set h : M → ℝ := fun x => localDivergence (I := I) g α X x * φ x with hh_def
  have hh_meas : Measurable h :=
    localDivergence_mul_phi_measurable (I := I) g α X hφ_cont hφ_support
  rw [integral_chartLocalMeasure (I := I) g α h hh_meas]
  refine setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α) ?_
  intro y hy
  have hρ_localDiv :=
    localDivergence_mul_chartDensity_chart_target_apply (I := I) g α X hy
  change chartDensity (I := I) g α ((extChartAt I α).symm y) *
        (localDivergence (I := I) g α X ((extChartAt I α).symm y)
          * φ ((extChartAt I α).symm y)) = _
  rw [show chartDensity (I := I) g α ((extChartAt I α).symm y) *
          (localDivergence (I := I) g α X ((extChartAt I α).symm y) *
            φ ((extChartAt I α).symm y)) =
        (chartDensity (I := I) g α ((extChartAt I α).symm y) *
          localDivergence (I := I) g α X ((extChartAt I α).symm y)) *
            φ ((extChartAt I α).symm y) from by ring]
  rw [hρ_localDiv]
  rw [← phiOnE_apply_of_mem (I := I) α φ hy]

private lemma rhs_chart_target [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    ∫ x, tangentSectionAction (I := I) X φ x ∂(chartLocalMeasure (I := I) g α) =
      ∫ y in (extChartAt I α).target,
        chartDensityOnE (I := I) g α y *
          (∑ i : Fin (Module.finrank ℝ E),
            chartCoeffOnE (I := I) α X i y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (scalarOnE (I := I) α φ) y)
        ∂(modelHaar (E := E)) := by
  classical
  have htsa_cont : Continuous (tangentSectionAction (I := I) X φ) :=
    (tangentSectionAction_contMDiff (I := I) X hφ).continuous
  rw [integral_chartLocalMeasure (I := I) g α (tangentSectionAction (I := I) X φ)
      htsa_cont.measurable]
  refine setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α) ?_
  intro y hy
  have htsa_eq := tangentSectionAction_chart_target_apply (I := I) α X hφ hy
  change chartDensity (I := I) g α ((extChartAt I α).symm y) *
      tangentSectionAction (I := I) X φ ((extChartAt I α).symm y) = _
  rw [htsa_eq]
  rfl

private lemma rhs_lip_target [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} {C : NNReal}
    (hφ_lip : LipschitzWith C (phiOnE (I := I) α φ))
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    ∫ x, tangentSectionAction (I := I) X φ x ∂(chartLocalMeasure (I := I) g α) =
      ∫ y in (extChartAt I α).target,
        ∑ i : Fin (Module.finrank ℝ E),
          vwIntegrandOnE (I := I) g α X i y *
            lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
        ∂(modelHaar (E := E)) := by
  classical
  calc
    ∫ x, tangentSectionAction (I := I) X φ x
          ∂(chartLocalMeasure (I := I) g α) =
        ∫ x, chartActionM (I := I) α X φ x
          ∂(chartLocalMeasure (I := I) g α) :=
      integral_congr_ae (tangent_ae_chart (I := I) g α X hφ_lip hφ_support)
    _ = _ := by
      rw [integral_chartLocalMeasure (I := I) g α
        (chartActionM (I := I) α X φ)
        (chartActionM_meas (I := I) α X hφ_lip.continuous)]
      refine setIntegral_congr_fun
        (measurableSet_extChartAt_target (I := I) α) ?_
      intro y hy
      have hsymmsrc : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
        (extChartAt I α).map_target hy
      have hsymmchart : (extChartAt I α).symm y ∈ (chartAt H α).source := by
        rw [← extChartAt_source_eq_chartAt_source (I := I)]
        exact hsymmsrc
      have hcoord : chartCoordZero (I := I) α ((extChartAt I α).symm y) = y := by
        unfold chartCoordZero
        rw [Set.piecewise_eq_of_mem _ _ _ hsymmchart,
          (extChartAt I α).right_inv hy]
      change chartDensity (I := I) g α ((extChartAt I α).symm y) *
          chartActionM (I := I) α X φ ((extChartAt I α).symm y) = _
      unfold chartActionM
      rw [Set.indicator_of_mem hsymmchart, hcoord]
      unfold chartActionE
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      unfold coeffZero
      rw [Set.piecewise_eq_of_mem _ _ _ hy,
        vwIntegrandOnE_apply_of_mem (I := I) g α X i hy]
      unfold chartDensityOnE
      ring

theorem tangent_lip_int [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} {C : NNReal}
    (hφ_lip : LipschitzWith C (chartPullZero (I := I) α φ))
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    Integrable (tangentSectionAction (I := I) X φ)
      (chartLocalMeasure (I := I) g α) := by
  classical
  let μ₀ : Measure E :=
    (modelHaar (E := E)).restrict (extChartAt I α).target
  let w : E → ENNReal := fun y =>
    ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y))
  let μ₁ : Measure E := μ₀.withDensity w
  have htarget : MeasurableSet (extChartAt I α).target :=
    measurableSet_extChartAt_target (I := I) α
  have hsymm : AEMeasurable (extChartAt I α).symm μ₁ := by
    have hbase : AEMeasurable (extChartAt I α).symm μ₀ := by
      simpa only [μ₀] using
        aemeasurable_extChartAt_symm_restrict_target (I := I) (E := E) α
    exact hbase.mono_ac (withDensity_absolutelyContinuous μ₀ w)
  have hw : AEMeasurable w μ₀ := by
    simpa only [w, μ₀] using
      aemeasurable_chartDensity_symm_pullback (I := I) g α
  have hw_top : ∀ᵐ y ∂μ₀, w y < (⊤ : ENNReal) :=
    Filter.Eventually.of_forall fun _ => by simp only [w, ENNReal.ofReal_lt_top]
  have hidx (i : Fin (Module.finrank ℝ E)) :=
    ibp_lip_index (I := I) g α X hφ_lip hφ_compactSupport hφ_support i
  have hsum : Integrable
      (fun y => ∑ i : Fin (Module.finrank ℝ E),
        vwIntegrandOnE (I := I) g α X i y *
          lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
      (modelHaar (E := E)) := by
    exact integrable_finsetSum _ fun i _ => (hidx i).2.2
  have hsum_on : Integrable
      (fun y => ∑ i : Fin (Module.finrank ℝ E),
        vwIntegrandOnE (I := I) g α X i y *
          lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) μ₀ := by
    change IntegrableOn
      (fun y => ∑ i : Fin (Module.finrank ℝ E),
        vwIntegrandOnE (I := I) g α X i y *
          lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
      (extChartAt I α).target (modelHaar (E := E))
    exact hsum.integrableOn
  have hweighted : Integrable
      (fun y => (w y).toReal •
        chartActionM (I := I) α X φ ((extChartAt I α).symm y)) μ₀ := by
    refine hsum_on.congr ?_
    filter_upwards [ae_restrict_mem htarget] with y hy
    have hsymmsrc : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
      (extChartAt I α).map_target hy
    have hsymmchart : (extChartAt I α).symm y ∈ (chartAt H α).source := by
      rw [← extChartAt_source_eq_chartAt_source (I := I)]
      exact hsymmsrc
    have hcoord : chartCoordZero (I := I) α ((extChartAt I α).symm y) = y := by
      unfold chartCoordZero
      rw [Set.piecewise_eq_of_mem _ _ _ hsymmchart,
        (extChartAt I α).right_inv hy]
    have hdens : (w y).toReal =
        chartDensity g α ((extChartAt I α).symm y) := by
      have hbase : (extChartAt I α).symm y ∈
          (trivializationAt E (TangentSpace I) α).baseSet := hsymmchart
      exact ENNReal.toReal_ofReal
        (chartDensity_pos (I := I) g α hbase).le
    symm
    change (w y).toReal *
        chartActionM (I := I) α X φ ((extChartAt I α).symm y) = _
    rw [hdens]
    unfold chartActionM
    rw [Set.indicator_of_mem hsymmchart, hcoord]
    unfold chartActionE
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold coeffZero
    rw [Set.piecewise_eq_of_mem _ _ _ hy,
      vwIntegrandOnE_apply_of_mem (I := I) g α X i hy]
    unfold chartDensityOnE
    ring
  have hrep : Integrable (chartActionM (I := I) α X φ)
      (chartLocalMeasure (I := I) g α) := by
    have hact := chartActionM_meas (I := I) α X hφ_lip.continuous
    have hmap : Integrable (chartActionM (I := I) α X φ)
        (Measure.map (extChartAt I α).symm μ₁) :=
      (integrable_map_measure hact.aestronglyMeasurable hsymm).2
        ((integrable_withDensity_iff_integrable_smul₀' hw hw_top).2 hweighted)
    simpa only [chartLocalMeasure, μ₁, μ₀, w] using hmap
  exact hrep.congr
    (tangent_ae_chart (I := I) g α X hφ_lip hφ_support).symm

private lemma summand_int [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (i : Fin (Module.finrank ℝ E)) :
    Integrable (fun y =>
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
        phiOnE (I := I) α φ y) (modelHaar (E := E)) := by
  have hphi_smooth : ContDiff ℝ ∞ (phiOnE (I := I) α φ) :=
    phiOnE_contDiff (I := I) α hφ hφ_compactSupport hφ_support
  have hphi_compactSupport : HasCompactSupport (phiOnE (I := I) α φ) :=
    phiOnE_hasCompactSupport (I := I) α hφ_compactSupport hφ_support
  have hI_smooth : ContDiff ℝ ∞
      (fun y => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
        phiOnE (I := I) α φ y) := by
    refine contDiff_of_smooth_on_open_zero_outside (U := (extChartAt I α).target)
      (isOpen_extChartAt_target (I := I) α)
      (K := chartImageOfTsupport (I := I) α φ)
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
      (chartImageOfTsupport_subset_target (I := I) α hφ_support) ?_ ?_
    · have hvw_fderiv : ContDiffOn ℝ ∞
          (fderiv ℝ (vwIntegrandOnE (I := I) g α X i))
          (extChartAt I α).target :=
        (vwIntegrandOnE_contDiffOn_target (I := I) g α X i).fderiv_of_isOpen
          (isOpen_extChartAt_target (I := I) α) (by rw [ENat.coe_top_add_one])
      have hbasis_const : ContDiffOn ℝ ∞ (fun _ : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          (extChartAt I α).target := contDiffOn_const
      have hpartial : ContDiffOn ℝ ∞
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i))
          (extChartAt I α).target := hvw_fderiv.clm_apply hbasis_const
      exact hpartial.mul hphi_smooth.contDiffOn
    · intro y hy
      have hphi_zero : phiOnE (I := I) α φ y = 0 := by
        by_cases hyT : y ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hyT]
          by_contra hne
          have : (extChartAt I α).symm y ∈ tsupport φ := subset_tsupport _ hne
          exact hy ⟨(extChartAt I α).symm y, this, (extChartAt I α).right_inv hyT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hyT
      rw [hphi_zero, mul_zero]
  have hI_compactSupport : HasCompactSupport
      (fun y => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
          phiOnE (I := I) α φ y) :=
    hphi_compactSupport.mul_left
  exact hI_smooth.continuous.integrable_of_hasCompactSupport hI_compactSupport

private lemma summand_int' [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source)
    (i : Fin (Module.finrank ℝ E)) :
    Integrable (fun y =>
      vwIntegrandOnE (I := I) g α X i y *
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y) (modelHaar (E := E)) := by
  have hphi_smooth : ContDiff ℝ ∞ (phiOnE (I := I) α φ) :=
    phiOnE_contDiff (I := I) α hφ hφ_compactSupport hφ_support
  have hI_smooth : ContDiff ℝ ∞
      (fun y => vwIntegrandOnE (I := I) g α X i y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y) := by
    refine contDiff_of_smooth_on_open_zero_outside (U := (extChartAt I α).target)
      (isOpen_extChartAt_target (I := I) α)
      (K := chartImageOfTsupport (I := I) α φ)
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support)
      (chartImageOfTsupport_subset_target (I := I) α hφ_support) ?_ ?_
    · have hphi_fderiv : ContDiffOn ℝ ∞ (fderiv ℝ (phiOnE (I := I) α φ))
          (extChartAt I α).target :=
        (hphi_smooth.fderiv_right (m := ∞) (by rw [ENat.coe_top_add_one])).contDiffOn
      have hbasis_const : ContDiffOn ℝ ∞ (fun _ : E => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          (extChartAt I α).target := contDiffOn_const
      have hpartial : ContDiffOn ℝ ∞
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ))
          (extChartAt I α).target := hphi_fderiv.clm_apply hbasis_const
      exact (vwIntegrandOnE_contDiffOn_target (I := I) g α X i).mul hpartial
    · intro y hy
      have hKc_open : IsOpen (chartImageOfTsupport (I := I) α φ)ᶜ :=
        (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support).isOpen_compl
      have hphi_zero_on_nhd : phiOnE (I := I) α φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
        filter_upwards [hKc_open.mem_nhds hy] with z hz
        by_cases hzT : z ∈ (extChartAt I α).target
        · rw [phiOnE_apply_of_mem (I := I) α φ hzT]
          by_contra hne
          have : (extChartAt I α).symm z ∈ tsupport φ := subset_tsupport _ hne
          exact hz ⟨(extChartAt I α).symm z, this, (extChartAt I α).right_inv hzT⟩
        · exact phiOnE_apply_of_notMem (I := I) α φ hzT
      have hpartial_zero : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y = 0 := by
        unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
        have hfderiv_eq : fderiv ℝ (phiOnE (I := I) α φ) y =
            fderiv ℝ (fun _ : E => (0 : ℝ)) y :=
          hphi_zero_on_nhd.fderiv_eq
        rw [hfderiv_eq]
        rw [show (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) from rfl, fderiv_const]
        rfl
      rw [hpartial_zero, mul_zero]
  have hI_compactSupport : HasCompactSupport
      (fun y => vwIntegrandOnE (I := I) g α X i y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y) := by
    refine HasCompactSupport.intro
      (chartImageOfTsupport_isCompact (I := I) α hφ_compactSupport hφ_support) ?_
    intro y hy
    have hKc_open : IsOpen (chartImageOfTsupport (I := I) α φ)ᶜ :=
      (chartImageOfTsupport_isClosed (I := I) α hφ_compactSupport hφ_support).isOpen_compl
    have hphi_zero_on_nhd : phiOnE (I := I) α φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [hKc_open.mem_nhds hy] with z hz
      by_cases hzT : z ∈ (extChartAt I α).target
      · rw [phiOnE_apply_of_mem (I := I) α φ hzT]
        by_contra hne
        have : (extChartAt I α).symm z ∈ tsupport φ := subset_tsupport _ hne
        exact hz ⟨(extChartAt I α).symm z, this, (extChartAt I α).right_inv hzT⟩
      · exact phiOnE_apply_of_notMem (I := I) α φ hzT
    have hpartial_zero : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y = 0 := by
      unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
      have hfderiv_eq : fderiv ℝ (phiOnE (I := I) α φ) y =
          fderiv ℝ (fun _ : E => (0 : ℝ)) y :=
        hphi_zero_on_nhd.fderiv_eq
      rw [hfderiv_eq]
      rw [show (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) from rfl, fderiv_const]
      rfl
    rw [hpartial_zero, mul_zero]
  exact hI_smooth.continuous.integrable_of_hasCompactSupport hI_compactSupport

theorem chart_local_ibp [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    ∫ x, localDivergence (I := I) g α X x * φ x ∂(chartLocalMeasure (I := I) g α) =
      -∫ x, tangentSectionAction (I := I) X φ x ∂(chartLocalMeasure (I := I) g α) := by
  classical
  rw [lhs_chart_target (I := I) g α X hφ.continuous hφ_support]
  rw [rhs_chart_target (I := I) g α X hφ]
  have hLHS_to_E :
      ∫ y in (extChartAt I α).target,
        (∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y) *
            phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) =
      ∫ y, (∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y) *
            phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (μ := modelHaar (E := E))
      (s := (extChartAt I α).target)
      (f := fun y => (∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y) *
            phiOnE (I := I) α φ y) ?_
    intro y hy
    have hphi_zero : phiOnE (I := I) α φ y = 0 :=
      phiOnE_apply_of_notMem (I := I) α φ hy
    simp only [hphi_zero, mul_zero]
  rw [hLHS_to_E]
  have h_sum_int :
      ∫ y, (∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y) *
            phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) =
      ∑ i : Fin (Module.finrank ℝ E),
        ∫ y, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
            phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) := by
    rw [show (fun y => (∑ i : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y) *
              phiOnE (I := I) α φ y)
          = (fun y => ∑ i : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
              phiOnE (I := I) α φ y) from
      by funext y; rw [Finset.sum_mul]]
    rw [integral_finsetSum]
    intro i _
    exact summand_int (I := I) g α X hφ hφ_compactSupport hφ_support i
  rw [h_sum_int]
  have h_each : ∀ i : Fin (Module.finrank ℝ E),
      ∫ y, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
          phiOnE (I := I) α φ y
        ∂(modelHaar (E := E))
      = -∫ y, vwIntegrandOnE (I := I) g α X i y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y
          ∂(modelHaar (E := E)) := by
    intro i
    have h_ibp := ibp_per_index (I := I) g α X hφ hφ_compactSupport hφ_support i
    change ∫ y, fderiv ℝ (vwIntegrandOnE (I := I) g α X i) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
        * phiOnE (I := I) α φ y
      ∂(modelHaar (E := E))
      = -∫ y, vwIntegrandOnE (I := I) g α X i y *
          fderiv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
        ∂(modelHaar (E := E))
    linarith [h_ibp]
  rw [Finset.sum_congr rfl (fun i _ => h_each i)]
  rw [show (∑ i : Fin (Module.finrank ℝ E),
          -∫ y, vwIntegrandOnE (I := I) g α X i y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y
            ∂(modelHaar (E := E))) =
        - ∑ i : Fin (Module.finrank ℝ E),
          ∫ y, vwIntegrandOnE (I := I) g α X i y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y
            ∂(modelHaar (E := E)) from by
      rw [← Finset.sum_neg_distrib]]
  have h_sum_back :
      ∑ i : Fin (Module.finrank ℝ E),
        ∫ y, vwIntegrandOnE (I := I) g α X i y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y
          ∂(modelHaar (E := E)) =
      ∫ y, (∑ i : Fin (Module.finrank ℝ E),
          vwIntegrandOnE (I := I) g α X i y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y)
        ∂(modelHaar (E := E)) := by
    rw [← integral_finsetSum]
    intro i _
    exact summand_int' (I := I) g α X hφ hφ_compactSupport hφ_support i
  rw [h_sum_back]
  have hE_to_target :
      ∫ y, (∑ i : Fin (Module.finrank ℝ E),
          vwIntegrandOnE (I := I) g α X i y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y)
        ∂(modelHaar (E := E)) =
      ∫ y in (extChartAt I α).target,
        (∑ i : Fin (Module.finrank ℝ E),
          vwIntegrandOnE (I := I) g α X i y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y)
        ∂(modelHaar (E := E)) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (μ := modelHaar (E := E))
      (s := (extChartAt I α).target)
      (f := fun y => ∑ i : Fin (Module.finrank ℝ E),
          vwIntegrandOnE (I := I) g α X i y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y) ?_]
    intro y hy
    refine Finset.sum_eq_zero ?_
    intro i _
    rw [vwIntegrandOnE_apply_of_notMem (I := I) g α X i hy, zero_mul]
  rw [hE_to_target]
  refine congrArg Neg.neg ?_
  refine setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α) ?_
  intro y hy
  change (∑ i : Fin (Module.finrank ℝ E),
      vwIntegrandOnE (I := I) g α X i y *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (phiOnE (I := I) α φ) y) =
      chartDensityOnE (I := I) g α y *
        ∑ i : Fin (Module.finrank ℝ E),
          chartCoeffOnE (I := I) α X i y *
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (scalarOnE (I := I) α φ) y
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [vwIntegrandOnE_apply_of_mem (I := I) g α X i hy]
  rw [partialDeriv_phiOnE_eq_on_target (I := I) α φ i hy]
  ring

theorem chart_local_ibp_lip [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} {C : NNReal}
    (hφ_lip : LipschitzWith C (chartPullZero (I := I) α φ))
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source) :
    ∫ x, localDivergence (I := I) g α X x * φ x
        ∂(chartLocalMeasure (I := I) g α) =
      -∫ x, tangentSectionAction (I := I) X φ x
        ∂(chartLocalMeasure (I := I) g α) := by
  classical
  have hφ_cont : Continuous φ :=
    phi_cont_of_lip (I := I) α hφ_lip hφ_support
  rw [lhs_chart_target (I := I) g α X hφ_cont hφ_support]
  rw [rhs_lip_target (I := I) g α X hφ_lip hφ_support]
  have hidx (i : Fin (Module.finrank ℝ E)) :=
    ibp_lip_index (I := I) g α X hφ_lip hφ_compactSupport hφ_support i
  have hLHS_to_E :
      ∫ y in (extChartAt I α).target,
        (∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y) *
            phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) =
      ∫ y, (∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y) *
            phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := modelHaar (E := E)) (s := (extChartAt I α).target)
      (f := fun y => (∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y) *
          phiOnE (I := I) α φ y) ?_
    intro y hy
    change (∑ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y) *
        phiOnE (I := I) α φ y = 0
    rw [phiOnE_apply_of_notMem (I := I) α φ hy, mul_zero]
  rw [hLHS_to_E]
  have h_sum_int :
      ∫ y, (∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y) *
            phiOnE (I := I) α φ y
        ∂(modelHaar (E := E)) =
      ∑ i : Fin (Module.finrank ℝ E),
        ∫ y, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
            phiOnE (I := I) α φ y
          ∂(modelHaar (E := E)) := by
    rw [show (fun y => (∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y) *
            phiOnE (I := I) α φ y) =
        (fun y => ∑ i : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (vwIntegrandOnE (I := I) g α X i) y *
            phiOnE (I := I) α φ y) from by
      funext y
      rw [Finset.sum_mul]]
    rw [integral_finsetSum]
    intro i _
    exact (hidx i).2.1
  rw [h_sum_int]
  rw [Finset.sum_congr rfl (fun i _ => (hidx i).1)]
  rw [show (∑ i : Fin (Module.finrank ℝ E),
        -∫ y, vwIntegrandOnE (I := I) g α X i y *
            lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          ∂(modelHaar (E := E))) =
      -∑ i : Fin (Module.finrank ℝ E),
        ∫ y, vwIntegrandOnE (I := I) g α X i y *
            lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          ∂(modelHaar (E := E)) from by
    rw [← Finset.sum_neg_distrib]]
  have h_sum_back :
      ∑ i : Fin (Module.finrank ℝ E),
        ∫ y, vwIntegrandOnE (I := I) g α X i y *
            lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
          ∂(modelHaar (E := E)) =
      ∫ y, ∑ i : Fin (Module.finrank ℝ E),
          vwIntegrandOnE (I := I) g α X i y *
            lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
        ∂(modelHaar (E := E)) := by
    rw [← integral_finsetSum]
    intro i _
    exact (hidx i).2.2
  rw [h_sum_back]
  have hE_to_target :
      ∫ y, ∑ i : Fin (Module.finrank ℝ E),
          vwIntegrandOnE (I := I) g α X i y *
            lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
        ∂(modelHaar (E := E)) =
      ∫ y in (extChartAt I α).target,
        ∑ i : Fin (Module.finrank ℝ E),
          vwIntegrandOnE (I := I) g α X i y *
            lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)
        ∂(modelHaar (E := E)) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := modelHaar (E := E)) (s := (extChartAt I α).target)
      (f := fun y => ∑ i : Fin (Module.finrank ℝ E),
        vwIntegrandOnE (I := I) g α X i y *
          lineDeriv ℝ (phiOnE (I := I) α φ) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) ?_]
    intro y hy
    refine Finset.sum_eq_zero ?_
    intro i _
    rw [vwIntegrandOnE_apply_of_notMem (I := I) g α X i hy, zero_mul]
  rw [hE_to_target]

end DivergenceTheorem
end Integral
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Local/IntegrationByParts.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Local/ChartInvariance.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix ENNReal

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_localDivergence_eq_of_overlap_support [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source ∩ (chartAt H β).source) :
    ∫ x, localDivergence (I := I) g α X x * φ x ∂(chartLocalMeasure (I := I) g α) =
      ∫ x, localDivergence (I := I) g β X x * φ x ∂(chartLocalMeasure (I := I) g β) := by
  have hsupp_α : tsupport φ ⊆ (chartAt H α).source := hφ_support.trans Set.inter_subset_left
  have hsupp_β : tsupport φ ⊆ (chartAt H β).source := hφ_support.trans Set.inter_subset_right
  have hibp_α := chart_local_ibp (I := I) g α X hφ hφ_compactSupport hsupp_α
  have hibp_β := chart_local_ibp (I := I) g β X hφ hφ_compactSupport hsupp_β
  rw [hibp_α, hibp_β]
  refine congrArg Neg.neg ?_
  set U : Set M := (chartAt H α).source ∩ (chartAt H β).source with hU_def
  have hU_open : IsOpen U := IsOpen.inter (chartAt H α).open_source (chartAt H β).open_source
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have htsa_support : ∀ x ∉ U, tangentSectionAction (I := I) X φ x = 0 := by
    intro x hx
    have hxsupp : x ∉ tsupport φ := fun h => hx (hφ_support h)
    have hOpen_compl : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport _).isOpen_compl
    have hphi_zero_on_nhd : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hOpen_compl.mem_nhds hxsupp] with z hz
      by_contra hne
      exact hz (subset_tsupport _ hne)
    have hmfderiv_zero : mfderiv I 𝓘(ℝ) φ x = 0 := by
      have h_eq : mfderiv I 𝓘(ℝ) φ x = mfderiv I 𝓘(ℝ) (fun _ : M => (0 : ℝ)) x :=
        Filter.EventuallyEq.mfderiv_eq hphi_zero_on_nhd
      rw [h_eq, mfderiv_const]; rfl
    change mfderiv I 𝓘(ℝ) φ x (X x) = 0
    rw [hmfderiv_zero]
    rfl
  have htsa_α : ∫ x, tangentSectionAction (I := I) X φ x ∂(chartLocalMeasure (I := I) g α) =
      ∫ x in U, tangentSectionAction (I := I) X φ x ∂(chartLocalMeasure (I := I) g α) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero htsa_support]
  have htsa_β : ∫ x, tangentSectionAction (I := I) X φ x ∂(chartLocalMeasure (I := I) g β) =
      ∫ x in U, tangentSectionAction (I := I) X φ x ∂(chartLocalMeasure (I := I) g β) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero htsa_support]
  rw [htsa_α, htsa_β]
  have h_meas_eq : (chartLocalMeasure (I := I) g α).restrict U =
      (chartLocalMeasure (I := I) g β).restrict U :=
    chartLocalMeasure_restrict_overlap_eq (I := I) g α β
  rw [show ∫ x in U, tangentSectionAction (I := I) X φ x ∂(chartLocalMeasure (I := I) g α) =
        ∫ x, tangentSectionAction (I := I) X φ x ∂((chartLocalMeasure (I := I) g α).restrict U) from
      rfl]
  rw [show ∫ x in U, tangentSectionAction (I := I) X φ x ∂(chartLocalMeasure (I := I) g β) =
        ∫ x, tangentSectionAction (I := I) X φ x ∂((chartLocalMeasure (I := I) g β).restrict U) from
      rfl]
  rw [h_meas_eq]

private lemma chartLocalMeasure_open_pos_under_boundaryless [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {V : Set M} (hVopen : IsOpen V) (hVne : V.Nonempty)
    (hVsub : V ⊆ (chartAt H α).source) :
    0 < chartLocalMeasure (I := I) g α V := by
  classical
  obtain ⟨x₁, hx₁V⟩ := hVne
  have hx₁_chart : x₁ ∈ (chartAt H α).source := hVsub hx₁V
  have hx₁_ext : x₁ ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx₁_chart
  have hx₁_target : extChartAt I α x₁ ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hx₁_ext
  have hx₁_int : extChartAt I α x₁ ∈ interior (range I) := by
    rw [I.range_eq_univ, interior_univ]; trivial
  have hVmeas : MeasurableSet V := hVopen.measurableSet
  have hind_meas : Measurable (V.indicator (fun _ : M => (1 : ℝ≥0∞))) :=
    (measurable_const).indicator hVmeas
  have hlint := chartLocalMeasure_lintegral (I := I) g α hind_meas
  have hVvol : chartLocalMeasure (I := I) g α V =
      ∫⁻ x, V.indicator (fun _ => (1 : ℝ≥0∞)) x ∂ chartLocalMeasure (I := I) g α := by
    rw [lintegral_indicator hVmeas, setLIntegral_const, one_mul]
  rw [hVvol, hlint]
  set W : Set E := (extChartAt I α) '' V with hW_def
  have hW_open : IsOpen W :=
    extChartAt_image_isOpen_of_open_subset_source_of_boundaryless (I := I) α hVopen hVsub
  have hW_meas : MeasurableSet W := hW_open.measurableSet
  have hW_ne : W.Nonempty := ⟨extChartAt I α x₁, x₁, hx₁V, rfl⟩
  have hW_pos : 0 < (modelHaar (E := E)) W := hW_open.measure_pos _ hW_ne
  have hW_sub_T : W ⊆ (extChartAt I α).target := by
    intro y hy
    rcases hy with ⟨x, hxV, hxy⟩
    have hxsrc : x ∈ (extChartAt I α).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]
      exact hVsub hxV
    have : (extChartAt I α) x ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source hxsrc
    rwa [hxy] at this
  have hdensity_on_W : ∀ y ∈ W, 0 < chartDensity g α ((extChartAt I α).symm y) := by
    intro y hyW
    rcases hyW with ⟨x, hxV, hxy⟩
    have hxsrc : x ∈ (extChartAt I α).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]
      exact hVsub hxV
    have hleft : (extChartAt I α).symm y = x := by
      rw [← hxy]; exact (extChartAt I α).left_inv hxsrc
    rw [hleft]
    have hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source]
      exact hVsub hxV
    exact chartDensity_pos (I := I) g α hxbase
  have hind_on_W : ∀ y ∈ W,
      V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y) = 1 := by
    intro y hyW
    rcases hyW with ⟨x, hxV, hxy⟩
    have hxsrc : x ∈ (extChartAt I α).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]
      exact hVsub hxV
    have hleft : (extChartAt I α).symm y = x := by
      rw [← hxy]; exact (extChartAt I α).left_inv hxsrc
    rw [hleft, Set.indicator_of_mem hxV]
  have h_restrict_subset :
      ∫⁻ y in W, ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)) *
            V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y)
              ∂(modelHaar (E := E))
        ≤ ∫⁻ y in (extChartAt I α).target,
            ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)) *
            V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y)
              ∂(modelHaar (E := E)) :=
    lintegral_mono_set hW_sub_T
  refine lt_of_lt_of_le ?_ h_restrict_subset
  by_contra h0
  have h0' : ¬ (0 < ∫⁻ y in W,
      ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)) *
        V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y)
        ∂(modelHaar (E := E))) := h0
  have h0 : ∫⁻ y in W, ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)) *
        V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y)
          ∂(modelHaar (E := E)) ≤ 0 := not_lt.mp h0'
  have h0_eq : ∫⁻ y in W, ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)) *
        V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y)
          ∂(modelHaar (E := E)) = 0 :=
    le_antisymm h0 bot_le
  have hT_meas : MeasurableSet (extChartAt I α).target :=
    measurableSet_extChartAt_target (I := I) α
  have haem_density_T : AEMeasurable
      (fun y : E => chartDensity g α ((extChartAt I α).symm y))
      ((modelHaar (E := E)).restrict (extChartAt I α).target) := by
    have hcontOn : ContinuousOn
        (fun y : E => chartDensity g α ((extChartAt I α).symm y)) (extChartAt I α).target := by
      refine (chartDensity_continuousOn (I := I) g α).comp
        (continuousOn_extChartAt_symm (I := I) α) ?_
      intro y hy
      have : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
        (extChartAt I α).map_target hy
      rw [extChartAt_source_eq_chartAt_source (I := I)] at this
      exact this
    exact hcontOn.aemeasurable hT_meas
  have haem_density_W : AEMeasurable
      (fun y : E => chartDensity g α ((extChartAt I α).symm y))
      ((modelHaar (E := E)).restrict W) :=
    haem_density_T.mono_measure (Measure.restrict_mono hW_sub_T le_rfl)
  have h1 : AEMeasurable
      (fun y : E => ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)))
      ((modelHaar (E := E)).restrict W) :=
    ENNReal.measurable_ofReal.comp_aemeasurable haem_density_W
  have hsymm_aem_T : AEMeasurable (extChartAt I α).symm
      ((modelHaar (E := E)).restrict (extChartAt I α).target) :=
    (continuousOn_extChartAt_symm (I := I) α).aemeasurable hT_meas
  have hsymm_aem_W : AEMeasurable (extChartAt I α).symm
      ((modelHaar (E := E)).restrict W) :=
    hsymm_aem_T.mono_measure (Measure.restrict_mono hW_sub_T le_rfl)
  have h2 : AEMeasurable
      (fun y : E => V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y))
      ((modelHaar (E := E)).restrict W) :=
    hind_meas.comp_aemeasurable hsymm_aem_W
  have haem_integrand : AEMeasurable
      (fun y : E => ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)) *
        V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y))
      ((modelHaar (E := E)).restrict W) := h1.mul h2
  have hae_zero := (MeasureTheory.lintegral_eq_zero_iff' haem_integrand).mp h0_eq
  have hW_ae_zero :
      ∀ᵐ y ∂(modelHaar (E := E)), y ∈ W →
        ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)) *
          V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y) = 0 :=
    (MeasureTheory.ae_restrict_iff' hW_meas).mp hae_zero
  have hW_zero : (modelHaar (E := E)) W = 0 := by
    have hyNotW : ∀ᵐ y ∂(modelHaar (E := E)), y ∉ W := by
      filter_upwards [hW_ae_zero] with y hy
      intro hyW
      have hpos : 0 < ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)) *
          V.indicator (fun _ => (1 : ℝ≥0∞)) ((extChartAt I α).symm y) := by
        rw [hind_on_W y hyW, mul_one]
        exact ENNReal.ofReal_pos.mpr (hdensity_on_W y hyW)
      exact (ne_of_gt hpos) (hy hyW)
    exact measure_eq_zero_iff_ae_notMem.mpr hyNotW
  exact (ne_of_gt hW_pos) hW_zero

private lemma exists_open_neighborhood_positive
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) (hfcont : ContinuousOn f U)
    {x : M} (hxU : x ∈ U) (hfx : 0 < f x) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∀ y ∈ V, f x / 2 < f y := by
  classical
  have hfx2 : 0 < f x / 2 := by positivity
  have hfcont_at : ContinuousAt f x :=
    (hfcont x hxU).continuousAt (hU.mem_nhds hxU)
  have hfx_lt : f x / 2 < f x := by linarith
  obtain ⟨V₀, hV₀_nhd, hV₀⟩ : ∃ V₀ ∈ 𝓝 x, ∀ y ∈ V₀, f x / 2 < f y := by
    have := hfcont_at.eventually (p := fun y => f x / 2 < y) ?_
    · exact ⟨_, this, fun y hy => hy⟩
    · exact eventually_nhds_iff.mpr ⟨Ioi (f x / 2), fun _ => id, isOpen_Ioi, hfx_lt⟩
  rcases mem_nhds_iff.mp hV₀_nhd with ⟨W, hW_sub, hW_open, hxW⟩
  refine ⟨W ∩ U, hW_open.inter hU, ⟨hxW, hxU⟩, Set.inter_subset_right, ?_⟩
  intro y hy
  exact hV₀ y (hW_sub hy.1)

private lemma exists_smooth_bump_in_open [T2Space M]
    {V : Set M} (hVopen : IsOpen V) {x : M} (hxV : x ∈ V) :
    ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ V ∧ (∀ y, 0 ≤ φ y) ∧ 0 < φ x := by
  classical
  have hVnhd : V ∈ 𝓝 x := hVopen.mem_nhds hxV
  obtain ⟨f, _, hfsupp_subset⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp hVnhd
  refine ⟨f, f.contMDiff, f.hasCompactSupport, hfsupp_subset, ?_, ?_⟩
  · intro y
    exact f.nonneg
  · rw [f.eq_one]
    exact one_pos

private theorem localDivergence_chart_invariance_pos [I.Boundaryless]
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (α β : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx_α : x ∈ (chartAt H α).source) (hx_β : x ∈ (chartAt H β).source)
    (hΔpos : 0 < localDivergence (I := I) g α X x - localDivergence (I := I) g β X x) :
    False := by
  classical
  set U : Set M := (chartAt H α).source ∩ (chartAt H β).source with hU_def
  have hUopen : IsOpen U := IsOpen.inter (chartAt H α).open_source (chartAt H β).open_source
  have hxU : x ∈ U := ⟨hx_α, hx_β⟩
  set Δ : M → ℝ := fun y => localDivergence (I := I) g α X y - localDivergence (I := I) g β X y
    with hΔ_def
  have hα_contOn : ContinuousOn (localDivergence (I := I) g α X) U :=
    (localDivergence_continuousOn_baseSet (I := I) g α X).mono Set.inter_subset_left
  have hβ_contOn : ContinuousOn (localDivergence (I := I) g β X) U :=
    (localDivergence_continuousOn_baseSet (I := I) g β X).mono Set.inter_subset_right
  have hΔ_contOn : ContinuousOn Δ U := hα_contOn.sub hβ_contOn
  obtain ⟨V, hVopen, hxV, hVU, hΔ_pos⟩ :=
    exists_open_neighborhood_positive (M := M) hUopen hΔ_contOn hxU hΔpos
  obtain ⟨φ, hφ_smooth, hφ_compactSupport, hφ_support, hφ_nonneg, hφx_pos⟩ :=
    exists_smooth_bump_in_open (I := I) hVopen hxV
  have hsupp_overlap : tsupport φ ⊆ U := hφ_support.trans hVU
  have hint_eq := integral_localDivergence_eq_of_overlap_support (I := I) g α β X
    hφ_smooth hφ_compactSupport hsupp_overlap
  have hrestrict_eq := chartLocalMeasure_restrict_overlap_eq (I := I) g α β
  have hβ_int_via_restrict :
      ∫ y, localDivergence (I := I) g β X y * φ y ∂(chartLocalMeasure (I := I) g β) =
        ∫ y, localDivergence (I := I) g β X y * φ y ∂(chartLocalMeasure (I := I) g α) := by
    have hzero_off : ∀ y ∉ U, localDivergence (I := I) g β X y * φ y = 0 := by
      intro y hy
      have hy_support : y ∉ tsupport φ := fun h => hy (hsupp_overlap h)
      have : φ y = 0 := by
        by_contra hne
        exact hy_support (subset_tsupport _ hne)
      rw [this, mul_zero]
    have hβ_to_U : ∫ y, localDivergence (I := I) g β X y * φ y
          ∂(chartLocalMeasure (I := I) g β) =
        ∫ y in U, localDivergence (I := I) g β X y * φ y
          ∂(chartLocalMeasure (I := I) g β) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_off).symm
    have hα_to_U : ∫ y, localDivergence (I := I) g β X y * φ y
          ∂(chartLocalMeasure (I := I) g α) =
        ∫ y in U, localDivergence (I := I) g β X y * φ y
          ∂(chartLocalMeasure (I := I) g α) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_off).symm
    rw [hβ_to_U, hα_to_U]
    change ∫ y, localDivergence (I := I) g β X y * φ y
          ∂((chartLocalMeasure (I := I) g β).restrict U) =
        ∫ y, localDivergence (I := I) g β X y * φ y
          ∂((chartLocalMeasure (I := I) g α).restrict U)
    rw [← hrestrict_eq]
  have h1_int : Integrable
      (fun y => localDivergence (I := I) g α X y * φ y)
      (chartLocalMeasure (I := I) g α) := by
      have hsupp_α : tsupport φ ⊆ (chartAt H α).source := hsupp_overlap.trans Set.inter_subset_left
      have hmeas := localDivergence_mul_phi_measurable (I := I) g α X hφ_smooth.continuous hsupp_α
      have hsmooth : ContinuousOn (fun y => localDivergence (I := I) g α X y * φ y) U :=
        hα_contOn.mul hφ_smooth.continuous.continuousOn
      have h_cont_total : Continuous (fun y => localDivergence (I := I) g α X y * φ y) := by
        rw [continuous_iff_continuousAt]
        intro y
        by_cases hy : y ∈ (chartAt H α).source
        · have hy_cont_source : ContinuousAt
              (fun z => localDivergence (I := I) g α X z * φ z) y := by
            have hα_at : ContinuousAt (localDivergence (I := I) g α X) y :=
              ((localDivergence_continuousOn_baseSet (I := I) g α X) y hy).continuousAt
                ((chartAt H α).open_source.mem_nhds hy)
            exact hα_at.mul hφ_smooth.continuous.continuousAt
          exact hy_cont_source
        · have hy_support : y ∉ tsupport φ := fun h => hy (hsupp_α h)
          have h_open : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport _).isOpen_compl
          have hphi_zero_nhd : φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
            filter_upwards [h_open.mem_nhds hy_support] with z hz
            by_contra hne
            exact hz (subset_tsupport _ hne)
          have hzero_nhd : (fun z => localDivergence (I := I) g α X z * φ z) =ᶠ[𝓝 y]
              (fun _ => (0 : ℝ)) := by
            filter_upwards [hphi_zero_nhd] with z hz
            rw [hz, mul_zero]
          rw [show (fun z => localDivergence (I := I) g α X z * φ z) =
                (fun z => localDivergence (I := I) g α X z * φ z) from rfl]
          exact (continuous_const.continuousAt.congr hzero_nhd.symm)
      have h_compact_support : HasCompactSupport (fun y =>
          localDivergence (I := I) g α X y * φ y) :=
        hφ_compactSupport.mul_left
      have hsupp_α' : tsupport (fun y => localDivergence (I := I) g α X y * φ y) ⊆
          (chartAt H α).source := by
        refine subset_trans ?_ hsupp_α
        refine closure_minimal ?_ (isClosed_tsupport φ)
        intro y hy
        rw [Function.mem_support] at hy
        by_contra hne
        have : φ y = 0 := by
          by_contra hne'
          exact hne (subset_tsupport _ hne')
        exact hy (by rw [this, mul_zero])
      have hμ_support_bound : chartLocalMeasure (I := I) g α
            (tsupport (fun y => localDivergence (I := I) g α X y * φ y)) < ⊤ :=
        chartLocalMeasure_compact_lt_top (I := I) g α h_compact_support hsupp_α'
      have hbounded : ∃ C, ∀ y, ‖localDivergence (I := I) g α X y * φ y‖ ≤ C := by
        rcases (h_compact_support.exists_bound_of_continuous h_cont_total) with ⟨C, hC⟩
        exact ⟨C, fun y => hC y⟩
      obtain ⟨C, hC⟩ := hbounded
      refine ⟨h_cont_total.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have hbnd : ∀ᵐ y ∂(chartLocalMeasure (I := I) g α),
          ENNReal.ofReal (‖localDivergence (I := I) g α X y * φ y‖) ≤
          ENNReal.ofReal C *
            (tsupport (fun y => localDivergence (I := I) g α X y * φ y)).indicator
              (fun _ => (1 : ℝ≥0∞)) y := by
        refine Filter.Eventually.of_forall (fun y => ?_)
        by_cases hy : y ∈ tsupport (fun y => localDivergence (I := I) g α X y * φ y)
        · rw [Set.indicator_of_mem hy, mul_one]
          exact ENNReal.ofReal_le_ofReal (hC y)
        · rw [Set.indicator_of_notMem hy, mul_zero]
          have : localDivergence (I := I) g α X y * φ y = 0 := by
            by_contra hne
            exact hy (subset_tsupport _ hne)
          rw [this]; simp
      calc ∫⁻ y, ENNReal.ofReal ‖localDivergence (I := I) g α X y * φ y‖
            ∂(chartLocalMeasure (I := I) g α)
          ≤ ∫⁻ y, ENNReal.ofReal C *
              (tsupport (fun y => localDivergence (I := I) g α X y * φ y)).indicator
                (fun _ => (1 : ℝ≥0∞)) y
            ∂(chartLocalMeasure (I := I) g α) := lintegral_mono_ae hbnd
        _ = ENNReal.ofReal C * chartLocalMeasure (I := I) g α
              (tsupport (fun y => localDivergence (I := I) g α X y * φ y)) := by
              rw [lintegral_const_mul _ ((measurable_const).indicator
                (isClosed_tsupport _).measurableSet)]
              rw [lintegral_indicator (isClosed_tsupport _).measurableSet]
              rw [setLIntegral_const, one_mul]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_support_bound
  have h2_int : Integrable
      (fun y => localDivergence (I := I) g β X y * φ y)
      (chartLocalMeasure (I := I) g α) := by
    have hsupp_β : tsupport φ ⊆ (chartAt H β).source := hsupp_overlap.trans Set.inter_subset_right
    have h_cont_total : Continuous (fun y => localDivergence (I := I) g β X y * φ y) := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ (chartAt H β).source
      · have hβ_at : ContinuousAt (localDivergence (I := I) g β X) y :=
          ((localDivergence_continuousOn_baseSet (I := I) g β X) y hy).continuousAt
            ((chartAt H β).open_source.mem_nhds hy)
        exact hβ_at.mul hφ_smooth.continuous.continuousAt
      · have hy_support : y ∉ tsupport φ := fun h => hy (hsupp_β h)
        have h_open : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport _).isOpen_compl
        have hphi_zero_nhd : φ =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [h_open.mem_nhds hy_support] with z hz
          by_contra hne
          exact hz (subset_tsupport _ hne)
        have hzero_nhd : (fun z => localDivergence (I := I) g β X z * φ z) =ᶠ[𝓝 y]
            (fun _ => (0 : ℝ)) := by
          filter_upwards [hphi_zero_nhd] with z hz
          rw [hz, mul_zero]
        exact (continuous_const.continuousAt.congr hzero_nhd.symm)
    have h_compact_support : HasCompactSupport
        (fun y => localDivergence (I := I) g β X y * φ y) := hφ_compactSupport.mul_left
    have hsupp_α' : tsupport (fun y => localDivergence (I := I) g β X y * φ y) ⊆
        (chartAt H α).source := by
      refine subset_trans ?_ (hsupp_overlap.trans Set.inter_subset_left)
      refine closure_minimal ?_ (isClosed_tsupport φ)
      intro y hy
      rw [Function.mem_support] at hy
      by_contra hne
      have : φ y = 0 := by
        by_contra hne'
        exact hne (subset_tsupport _ hne')
      exact hy (by rw [this, mul_zero])
    have hμ_support_bound : chartLocalMeasure (I := I) g α
          (tsupport (fun y => localDivergence (I := I) g β X y * φ y)) < ⊤ :=
      chartLocalMeasure_compact_lt_top (I := I) g α h_compact_support hsupp_α'
    have hbounded : ∃ C, ∀ y, ‖localDivergence (I := I) g β X y * φ y‖ ≤ C := by
      rcases (h_compact_support.exists_bound_of_continuous h_cont_total) with ⟨C, hC⟩
      exact ⟨C, fun y => hC y⟩
    obtain ⟨C, hC⟩ := hbounded
    refine ⟨h_cont_total.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hbnd : ∀ᵐ y ∂(chartLocalMeasure (I := I) g α),
        ENNReal.ofReal (‖localDivergence (I := I) g β X y * φ y‖) ≤
        ENNReal.ofReal C *
          (tsupport (fun y => localDivergence (I := I) g β X y * φ y)).indicator
            (fun _ => (1 : ℝ≥0∞)) y := by
      refine Filter.Eventually.of_forall (fun y => ?_)
      by_cases hy : y ∈ tsupport (fun y => localDivergence (I := I) g β X y * φ y)
      · rw [Set.indicator_of_mem hy, mul_one]
        exact ENNReal.ofReal_le_ofReal (hC y)
      · rw [Set.indicator_of_notMem hy, mul_zero]
        have : localDivergence (I := I) g β X y * φ y = 0 := by
          by_contra hne
          exact hy (subset_tsupport _ hne)
        rw [this]
        simp
    calc ∫⁻ y, ENNReal.ofReal ‖localDivergence (I := I) g β X y * φ y‖
          ∂(chartLocalMeasure (I := I) g α)
        ≤ ∫⁻ y, ENNReal.ofReal C *
            (tsupport (fun y => localDivergence (I := I) g β X y * φ y)).indicator
              (fun _ => (1 : ℝ≥0∞)) y
          ∂(chartLocalMeasure (I := I) g α) := lintegral_mono_ae hbnd
      _ = ENNReal.ofReal C * chartLocalMeasure (I := I) g α
            (tsupport (fun y => localDivergence (I := I) g β X y * φ y)) := by
            rw [lintegral_const_mul _ ((measurable_const).indicator
              (isClosed_tsupport _).measurableSet)]
            rw [lintegral_indicator (isClosed_tsupport _).measurableSet]
            rw [setLIntegral_const, one_mul]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ_support_bound
  have hΔ_int_zero :
      ∫ y, Δ y * φ y ∂(chartLocalMeasure (I := I) g α) = 0 := by
    have hexpand : (fun y => Δ y * φ y) =
        fun y => localDivergence (I := I) g α X y * φ y -
          localDivergence (I := I) g β X y * φ y := by
      funext y; simp [Δ, sub_mul]
    rw [hexpand]
    rw [integral_sub h1_int h2_int]
    rw [hint_eq]
    rw [← hβ_int_via_restrict]
    ring
  have hΔ_int_pos :
      0 < ∫ y, Δ y * φ y ∂(chartLocalMeasure (I := I) g α) := by
    have hV_sub_α : V ⊆ (chartAt H α).source := hVU.trans Set.inter_subset_left
    have hφx_half_pos : 0 < φ x / 2 := by linarith
    obtain ⟨V₀, hV₀_open, hxV₀, hV₀_sub_V, hφ_pos_V₀⟩ :
        ∃ V₀ : Set M, IsOpen V₀ ∧ x ∈ V₀ ∧ V₀ ⊆ V ∧ ∀ y ∈ V₀, φ x / 2 < φ y :=
      exists_open_neighborhood_positive (M := M) hVopen hφ_smooth.continuous.continuousOn
        hxV hφx_pos
    have hV₀_sub_α : V₀ ⊆ (chartAt H α).source := hV₀_sub_V.trans hV_sub_α
    have hμ_V₀_pos : 0 < chartLocalMeasure (I := I) g α V₀ :=
      chartLocalMeasure_open_pos_under_boundaryless (I := I) g α hV₀_open ⟨x, hxV₀⟩ hV₀_sub_α
    have hLC : LocallyCompactSpace M := by
      have _hE : ProperSpace E := FiniteDimensional.proper ℝ E
      have _hH : LocallyCompactSpace H := I.locallyCompactSpace
      exact ChartedSpace.locallyCompactSpace H M
    obtain ⟨K, hK_compact, hxK_int, hK_sub_V₀⟩ :=
      exists_compact_subset hV₀_open hxV₀
    set V₁ : Set M := interior K with hV₁_def
    have hV₁_open : IsOpen V₁ := isOpen_interior
    have hxV₁ : x ∈ V₁ := hxK_int
    have hV₁_sub_V₀ : V₁ ⊆ V₀ := interior_subset.trans hK_sub_V₀
    have hV₁_sub_K : V₁ ⊆ K := interior_subset
    have hV₁_sub_α : V₁ ⊆ (chartAt H α).source := hV₁_sub_V₀.trans hV₀_sub_α
    have hμ_V₁_pos : 0 < chartLocalMeasure (I := I) g α V₁ :=
      chartLocalMeasure_open_pos_under_boundaryless (I := I) g α hV₁_open ⟨x, hxV₁⟩ hV₁_sub_α
    have hμ_V₁_lt_top : chartLocalMeasure (I := I) g α V₁ < ⊤ := by
      apply lt_of_le_of_lt (measure_mono hV₁_sub_K)
      have hK_chart_α : K ⊆ (chartAt H α).source := hK_sub_V₀.trans hV₀_sub_α
      exact chartLocalMeasure_compact_lt_top (I := I) g α hK_compact hK_chart_α
    have hΔ_int : Integrable (fun y => Δ y * φ y) (chartLocalMeasure (I := I) g α) := by
      have hexpand : (fun y => Δ y * φ y) =
          fun y => localDivergence (I := I) g α X y * φ y -
            localDivergence (I := I) g β X y * φ y := by
        funext y; simp [Δ, sub_mul]
      rw [hexpand]
      exact Integrable.sub h1_int h2_int
    set c : ℝ := Δ x / 2 * (φ x / 2) with hc_def
    have hc_pos : 0 < c := by
      have h1 : 0 < Δ x / 2 := by linarith
      exact mul_pos h1 hφx_half_pos
    have hbound_V₁ : ∀ y ∈ V₁, c ≤ Δ y * φ y := by
      intro y hy
      have hy_V₀ : y ∈ V₀ := hV₁_sub_V₀ hy
      have hy_V : y ∈ V := hV₀_sub_V hy_V₀
      have hΔy : Δ x / 2 < Δ y := hΔ_pos y hy_V
      have hφy : φ x / 2 < φ y := hφ_pos_V₀ y hy_V₀
      have hΔy_pos : 0 < Δ y := by linarith
      have hφy_pos : 0 < φ y := by linarith
      calc c = Δ x / 2 * (φ x / 2) := rfl
        _ ≤ Δ y * (φ x / 2) := by
            apply mul_le_mul_of_nonneg_right hΔy.le; linarith
        _ ≤ Δ y * φ y := by
            apply mul_le_mul_of_nonneg_left hφy.le; linarith
    have hΔphi_nonneg : ∀ y, 0 ≤ Δ y * φ y := by
      intro y
      by_cases hy : y ∈ V
      · have hΔy : Δ x / 2 < Δ y := hΔ_pos y hy
        have hΔy_pos : 0 < Δ y := by linarith
        exact mul_nonneg hΔy_pos.le (hφ_nonneg y)
      · have hy_support : y ∉ tsupport φ := fun h => hy (hφ_support h)
        have hφy : φ y = 0 := by
          by_contra hne
          exact hy_support (subset_tsupport _ hne)
        rw [hφy, mul_zero]
    have hV₁_meas : MeasurableSet V₁ := hV₁_open.measurableSet
    have hint_const : ∫ _ in V₁, c ∂(chartLocalMeasure (I := I) g α) =
        (chartLocalMeasure (I := I) g α V₁).toReal * c := by
      rw [setIntegral_const]
      change (chartLocalMeasure (I := I) g α).real V₁ * c = _
      rw [Measure.real]
    have hΔphi_int_on_V₁ : IntegrableOn (fun y => Δ y * φ y) V₁
        (chartLocalMeasure (I := I) g α) := hΔ_int.integrableOn
    have hc_int_on_V₁ : IntegrableOn (fun _ => c) V₁
        (chartLocalMeasure (I := I) g α) :=
      integrableOn_const (hs := hμ_V₁_lt_top.ne)
    have hLB_V₁ : ∫ _ in V₁, c ∂(chartLocalMeasure (I := I) g α) ≤
        ∫ y in V₁, Δ y * φ y ∂(chartLocalMeasure (I := I) g α) := by
      refine setIntegral_mono_on hc_int_on_V₁ hΔphi_int_on_V₁ hV₁_meas ?_
      intro y hy
      exact hbound_V₁ y hy
    have hLB_total : ∫ y in V₁, Δ y * φ y ∂(chartLocalMeasure (I := I) g α) ≤
        ∫ y, Δ y * φ y ∂(chartLocalMeasure (I := I) g α) :=
      MeasureTheory.setIntegral_le_integral hΔ_int
        (Filter.Eventually.of_forall hΔphi_nonneg)
    calc 0 < (chartLocalMeasure (I := I) g α V₁).toReal * c := by
            apply mul_pos
            · rw [ENNReal.toReal_pos_iff]
              exact ⟨hμ_V₁_pos, hμ_V₁_lt_top⟩
            · exact hc_pos
      _ = ∫ _ in V₁, c ∂(chartLocalMeasure (I := I) g α) := hint_const.symm
      _ ≤ ∫ y in V₁, Δ y * φ y ∂(chartLocalMeasure (I := I) g α) := hLB_V₁
      _ ≤ ∫ y, Δ y * φ y ∂(chartLocalMeasure (I := I) g α) := hLB_total
  linarith

theorem localDivergence_chart_invariance [I.Boundaryless]
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (α β : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx_α : x ∈ (chartAt H α).source) (hx_β : x ∈ (chartAt H β).source) :
    localDivergence (I := I) g α X x = localDivergence (I := I) g β X x := by
  classical
  by_contra hne
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hΔneg | hΔpos
  · refine localDivergence_chart_invariance_pos (I := I) g β α X hx_β hx_α ?_
    linarith
  · exact localDivergence_chart_invariance_pos (I := I) g α β X hx_α hx_β hΔpos

theorem voss_weyl_divergence_formula [I.Boundaryless]
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx_α : x ∈ (chartAt H α).source) :
    divergenceG (I := I) g X x = localDivergence (I := I) g α X x := by
  unfold divergenceG
  exact localDivergence_chart_invariance (I := I) g x α X (mem_chart_source H x) hx_α

theorem localDivergence_contMDiffOn_baseSet [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn I 𝓘(ℝ) ∞ (localDivergence (I := I) g α X) (chartAt H α).source := by
  refine (localDivergence_contMDiffOn (I := I) g α X).mono ?_
  intro x hx
  refine ⟨?_, ?_⟩
  · rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx
  · rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
    have hx_ext : x ∈ (extChartAt I α).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx
    exact (extChartAt I α).map_source hx_ext

theorem divergence_g_contMDiff [I.Boundaryless]
    [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ) ∞ (divergenceG (I := I) g X) := by
  intro x
  have hsmooth : ContMDiffOn I 𝓘(ℝ) ∞ (localDivergence (I := I) g x X)
      (chartAt H x).source :=
    localDivergence_contMDiffOn_baseSet (I := I) g x X
  have hxsrc : x ∈ (chartAt H x).source := mem_chart_source H x
  have hsrc_open : IsOpen (chartAt H x).source := (chartAt H x).open_source
  have h_eq : ∀ y ∈ (chartAt H x).source,
      divergenceG (I := I) g X y = localDivergence (I := I) g x X y := by
    intro y hy
    exact voss_weyl_divergence_formula (I := I) g x X hy
  refine ((hsmooth x hxsrc).contMDiffAt (hsrc_open.mem_nhds hxsrc)).congr_of_eventuallyEq ?_
  filter_upwards [hsrc_open.mem_nhds hxsrc] with y hy
  exact h_eq y hy

end DivergenceTheorem
end Integral
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Local/ChartInvariance.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Global/PartitionOfUnity.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

def smoothSmul (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨fun x : M => φ x • X x, hφ.smul_section X.contMDiff⟩

omit [Module.Finite ℝ E] in
@[simp] lemma smoothSmul_apply (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (smoothSmul (I := I) φ hφ X) x = φ x • X x := rfl

lemma chartCoeff_smoothSmul (α : M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E))
    {x : M} (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    chartCoeff (I := I) α (smoothSmul (I := I) φ hφ X) i x =
      φ x * chartCoeff (I := I) α X i x := by
  classical
  set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
    trivializationAt E (TangentSpace I) α
  have hlin : (T ⟨x, (smoothSmul (I := I) φ hφ X) x⟩).2 =
      φ x • (T ⟨x, X x⟩).2 := by
    have h := (T.linear ℝ hx).map_smul (φ x) (X x)
    change (T ⟨x, φ x • X x⟩).2 = φ x • (T ⟨x, X x⟩).2
    exact h
  unfold chartCoeff
  rw [hlin]
  rw [LinearEquiv.map_smul]
  rw [Finsupp.smul_apply, smul_eq_mul]

lemma chartCoeffOnE_smoothSmul (α : M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ (extChartAt I α).target) :
    chartCoeffOnE (I := I) α (smoothSmul (I := I) φ hφ X) i y =
      scalarOnE (I := I) α φ y * chartCoeffOnE (I := I) α X i y := by
  have hsymm_source : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hy
  have hsymm_chart : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hsymm_source
    exact hsymm_source
  have hsymm_base : (extChartAt I α).symm y ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact hsymm_chart
  unfold chartCoeffOnE scalarOnE
  exact chartCoeff_smoothSmul (I := I) α φ hφ X i hsymm_base

private lemma localDivergence_at_self_smoothSmul [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    localDivergence (I := I) g x (smoothSmul (I := I) φ hφ X) x =
      φ x * localDivergence (I := I) g x X x +
        tangentSectionAction (I := I) X φ x := by
  classical
  set y₀ : E := extChartAt I x x with hy₀_def
  have hxsrc : x ∈ (extChartAt I x).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact mem_chart_source H x
  have hy₀_target : y₀ ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source hxsrc
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact mem_chart_source H x
  have hρ_pos : 0 < chartDensity (I := I) g x x :=
    chartDensity_pos (I := I) g x hbase
  have hρ_ne : chartDensity (I := I) g x x ≠ 0 := ne_of_gt hρ_pos
  rw [localDivergence_def, localDivergence_def]
  set u : E → ℝ := scalarOnE (I := I) x φ with hu_def
  set v : Fin (Module.finrank ℝ E) → E → ℝ :=
    fun i y => chartCoeffOnE (I := I) x X i y * chartDensityOnE (I := I) g x y with hv_def
  have hintegrand_eq : ∀ y ∈ (extChartAt I x).target,
      ∀ i : Fin (Module.finrank ℝ E),
        chartCoeffOnE (I := I) x (smoothSmul (I := I) φ hφ X) i y *
          chartDensityOnE (I := I) g x y =
        u y * v i y := by
    intro y hy i
    rw [chartCoeffOnE_smoothSmul (I := I) x φ hφ X i hy]
    change scalarOnE (I := I) x φ y * chartCoeffOnE (I := I) x X i y *
        chartDensityOnE (I := I) g x y =
      u y * (chartCoeffOnE (I := I) x X i y * chartDensityOnE (I := I) g x y)
    ring
  have htarget_open : IsOpen (extChartAt I x).target := isOpen_extChartAt_target (I := I) x
  have htarget_nhd : (extChartAt I x).target ∈ 𝓝 y₀ := htarget_open.mem_nhds hy₀_target
  have hpartial_eq : ∀ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (fun y => chartCoeffOnE (I := I) x (smoothSmul (I := I) φ hφ X) i y *
          chartDensityOnE (I := I) g x y) y₀ =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun y => u y * v i y) y₀ := by
    intro i
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    have hev : (fun y => chartCoeffOnE (I := I) x
            (smoothSmul (I := I) φ hφ X) i y * chartDensityOnE (I := I) g x y) =ᶠ[𝓝 y₀]
        (fun y => u y * v i y) := by
      filter_upwards [htarget_nhd] with y hy
      exact hintegrand_eq y hy i
    rw [hev.fderiv_eq]
  have hu_diff : DifferentiableAt ℝ u y₀ := by
    have hu_smooth : ContDiffOn ℝ ∞ u (extChartAt I x).target :=
      scalarOnE_contDiffOn (I := I) x hφ
    have hu_at : ContDiffAt ℝ ∞ u y₀ := by
      have h_within := hu_smooth y₀ hy₀_target
      exact h_within.contDiffAt htarget_nhd
    exact hu_at.differentiableAt (by simp)
  have hv_diff : ∀ i : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (v i) y₀ := by
    intro i
    have hv_smooth : ContDiffOn ℝ ∞ (v i) (extChartAt I x).target :=
      chartCoeffOnE_mul_chartDensityOnE_contDiffOn (I := I) g x X i
    have hv_at : ContDiffAt ℝ ∞ (v i) y₀ := by
      have h_within := hv_smooth y₀ hy₀_target
      exact h_within.contDiffAt htarget_nhd
    exact hv_at.differentiableAt (by simp)
  have hLeibniz : ∀ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (fun y => u y * v i y) y₀ =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u y₀ * v i y₀ +
          u y₀ * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (v i) y₀ := by
    intro i
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    have hmul : fderiv ℝ (fun y => u y * v i y) y₀ =
        u y₀ • fderiv ℝ (v i) y₀ + v i y₀ • fderiv ℝ u y₀ :=
      fderiv_fun_mul hu_diff (hv_diff i)
    rw [hmul]
    rw [add_apply,
        smul_apply, smul_apply]
    simp only [smul_eq_mul]
    ring
  have hLHS_num :
      ∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
          (fun y => chartCoeffOnE (I := I) x (smoothSmul (I := I) φ hφ X) i y *
            chartDensityOnE (I := I) g x y) y₀ =
      ∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u y₀ * v i y₀ +
          u y₀ * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (v i) y₀) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hpartial_eq i, hLeibniz i]
  rw [hLHS_num]
  rw [Finset.sum_add_distrib]
  rw [show (∑ i : Fin (Module.finrank ℝ E),
            u y₀ * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (v i) y₀) =
          u y₀ *
            ∑ i : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (v i) y₀ from
        (Finset.mul_sum _ _ _).symm]
  rw [add_div]
  rw [add_comm]
  have hsymm_inv : (extChartAt I x).symm y₀ = x := (extChartAt I x).left_inv hxsrc
  have hu_eq_φ : u y₀ = φ x := by
    change scalarOnE (I := I) x φ y₀ = φ x
    exact scalarOnE_extChartAt (I := I) x φ hxsrc
  congr 1
  · rw [hu_eq_φ]
    rw [mul_div_assoc]
  · have hρOnE : chartDensityOnE (I := I) g x y₀ = chartDensity (I := I) g x x := by
      change chartDensity (I := I) g x ((extChartAt I x).symm y₀) = _
      rw [hsymm_inv]
    have heach : ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u y₀ * v i y₀ =
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u y₀ * chartCoeffOnE (I := I) x X i y₀) *
            chartDensity (I := I) g x x := by
      intro i
      change DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u y₀ *
          (chartCoeffOnE (I := I) x X i y₀ * chartDensityOnE (I := I) g x y₀) =
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u y₀ * chartCoeffOnE (I := I) x X i y₀) *
          chartDensity (I := I) g x x
      rw [hρOnE]
      ring
    rw [show (∑ i : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u y₀ * v i y₀) =
            ∑ i : Fin (Module.finrank ℝ E),
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i u y₀ * chartCoeffOnE (I := I) x X i y₀) *
                chartDensity (I := I) g x x from
          Finset.sum_congr rfl (fun i _ => heach i)]
    rw [← Finset.sum_mul]
    rw [mul_div_assoc, div_self hρ_ne, mul_one]
    have hchartCoeff : ∀ i : Fin (Module.finrank ℝ E),
        chartCoeffOnE (I := I) x X i y₀ = chartCoeff (I := I) x X i x := by
      intro i
      change chartCoeff (I := I) x X i ((extChartAt I x).symm y₀) = _
      rw [hsymm_inv]
    have htsa := tangentSectionAction_chartLocal_of_boundaryless (I := I) x X hφ
      (mem_chart_source H x)
    rw [htsa]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hchartCoeff i]
    change DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (scalarOnE (I := I) x φ) y₀ * chartCoeff (I := I) x X i x =
      chartCoeff (I := I) x X i x * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (scalarOnE (I := I) x φ)
        (extChartAt I x x)
    ring

theorem divergence_g_smoothSmul [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ x : M, divergenceG (I := I) g (smoothSmul (I := I) φ hφ X) x =
      φ x * divergenceG (I := I) g X x +
        tangentSectionAction (I := I) X φ x := by
  intro x
  rw [divergence_g_def, divergence_g_def]
  exact localDivergence_at_self_smoothSmul (I := I) g x φ hφ X

omit [Module.Finite ℝ E] in
theorem tangentSectionAction_finset_sum
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {ι : Type*} (s : Finset ι) (f : ι → M → ℝ) (x : M)
    (hf : ∀ α ∈ s, MDifferentiableAt I 𝓘(ℝ) (f α) x) :
    tangentSectionAction (I := I) X (∑ α ∈ s, f α) x =
      ∑ α ∈ s, tangentSectionAction (I := I) X (f α) x := by
  classical
  have heq : ∀ g : M → ℝ, ∀ y : M, ∀ v : TangentSpace I y,
      (mfderiv I 𝓘(ℝ, ℝ) g y) v = mvfderiv (I := I) g y v := by
    intro g y v
    rfl
  simp only [tangentSectionAction_def, heq]
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change (mvfderiv (I := I) (fun _ : M => (0 : ℝ)) x) (X x) = 0
    change (((NormedSpace.fromTangentSpace ((fun _ : M => (0 : ℝ)) x)).toContinuousLinearMap ∘L
        (mfderiv I 𝓘(ℝ, ℝ) (fun _ : M => (0 : ℝ)) x)) (X x) : ℝ) = 0
    rw [mfderiv_const]
    rfl
  | insert α s hα ih =>
    have hmem_α : α ∈ insert α s := Finset.mem_insert_self α s
    have hmem_rest : ∀ β ∈ s, MDifferentiableAt I 𝓘(ℝ) (f β) x := by
      intro β hβ
      exact hf β (Finset.mem_insert_of_mem hβ)
    have ih_eq := ih hmem_rest
    rw [Finset.sum_insert hα, Finset.sum_insert hα]
    have hsum_diff : MDifferentiableAt I 𝓘(ℝ, ℝ) (∑ β ∈ s, f β) x := by
      have aux : ∀ (t : Finset ι), (∀ β ∈ t, MDifferentiableAt I 𝓘(ℝ) (f β) x) →
          MDifferentiableAt I 𝓘(ℝ, ℝ) (∑ β ∈ t, f β) x := by
        intro t ht
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact mdifferentiable_const ..
        | insert γ t' hγ ih' =>
          have hmem_γ : γ ∈ insert γ t' := Finset.mem_insert_self γ t'
          have ht_rest : ∀ β ∈ t', MDifferentiableAt I 𝓘(ℝ) (f β) x := by
            intro β hβ
            exact ht β (Finset.mem_insert_of_mem hβ)
          rw [Finset.sum_insert hγ]
          exact (ht γ hmem_γ).add (ih' ht_rest)
      exact aux s hmem_rest
    rw [mvfderiv_add (hf α hmem_α) hsum_diff]
    rw [add_apply]
    rw [ih_eq]

omit [Module.Finite ℝ E] in
theorem sum_tangentSectionAction_partitionOfUnity_eq_zero
    {ι : Type*} {s : Set M}
    (rho : SmoothPartitionOfUnity ι I M s)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx : x ∈ interior s) :
    ∑ i ∈ rho.fintsupport x, tangentSectionAction X (rho i) x = 0 := by
  have hd (i : ι) (_ : i ∈ rho.fintsupport x) : MDifferentiableAt I 𝓘(Real) (rho i) x :=
    (rho i).contMDiff.mdifferentiableAt (by simp)
  rw [← tangentSectionAction_finset_sum X (rho.fintsupport x) (fun i => (rho i : M → Real)) x hd]
  have heq : (∑ i ∈ rho.fintsupport x, (rho i : M → Real)) =ᶠ[𝓝 x]
      (fun _ : M => (1 : Real)) := by
    filter_upwards [rho.eventually_finsupport_subset x, mem_interior_iff_mem_nhds.mp hx] with y hy hys
    simpa only [Finset.sum_apply] using rho.sum_finsupport' y hys hy
  change mfderiv I 𝓘(Real) (∑ i ∈ rho.fintsupport x, (rho i : M → Real)) x (X x) = 0
  rw [heq.mfderiv_eq]
  change mfderiv I 𝓘(Real) (fun _ : M => (1 : Real)) x (X x) = 0
  rw [mfderiv_const]
  rfl

omit [Module.Finite ℝ E] in
theorem tsum_tangentSectionAction_partitionOfUnity_eq_zero
    {ι : Type*} {s : Set M}
    (rho : SmoothPartitionOfUnity ι I M s)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx : x ∈ interior s) :
    ∑' i, tangentSectionAction X (rho i) x = 0 := by
  classical
  rw [tsum_eq_sum (s := rho.fintsupport x)]
  · exact sum_tangentSectionAction_partitionOfUnity_eq_zero rho X hx
  · intro i hi
    have hxi : x ∉ tsupport (rho i : M → Real) :=
      fun h => hi ((rho.mem_fintsupport_iff x i).mpr h)
    change mfderiv I 𝓘(Real) (rho i : M → Real) x (X x) = 0
    rw [(notMem_tsupport_iff_eventuallyEq.mp hxi).mfderiv_eq]
    change mfderiv I 𝓘(Real) (fun _ : M => (0 : Real)) x (X x) = 0
    rw [mfderiv_const]
    rfl

omit [Module.Finite ℝ E] in
theorem tangentSectionAction_const
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (c : ℝ) (x : M) :
    tangentSectionAction (I := I) X (fun _ => c) x = 0 := by
  unfold tangentSectionAction
  rw [mfderiv_const]
  rfl

omit [Module.Finite ℝ E] in
theorem tangentSectionAction_zero_fun
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    tangentSectionAction (I := I) X (fun _ : M => (0 : ℝ)) x = 0 :=
  tangentSectionAction_const (I := I) X 0 x

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private lemma pou_tsum_eq_finset_sum_eventually
    (ρ : SmoothPartitionOfUnity M I M univ) (x : M) :
    (fun y : M => ∑' α : M, (ρ α : M → ℝ) y) =ᶠ[𝓝 x]
      (fun y : M => ∑ α ∈ ρ.fintsupport x, (ρ α : M → ℝ) y) := by
  classical
  filter_upwards [ρ.eventually_finsupport_subset x] with y hy
  refine tsum_eq_sum ?_
  intro α hα
  by_contra hne
  have hα_finsupp : α ∈ ρ.finsupport y := by
    rw [ρ.mem_finsupport]
    exact hne
  exact hα (hy hα_finsupp)

omit [Module.Finite ℝ E] in
theorem tangentSectionAction_pou_tsum_eq_zero
    (ρ : SmoothPartitionOfUnity M I M univ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    tangentSectionAction (I := I) X (fun y : M => ∑' α : M, (ρ α : M → ℝ) y) x = 0 := by
  classical
  have h_eq_one_at_x : ∀ᶠ y in 𝓝 x, (∑' α : M, (ρ α : M → ℝ) y) = 1 := by
    classical
    filter_upwards [ρ.eventually_finsupport_subset x] with y hy
    have h1 : (∑' α : M, (ρ α : M → ℝ) y) =
        ∑ α ∈ ρ.fintsupport x, (ρ α : M → ℝ) y := by
      refine tsum_eq_sum ?_
      intro α hα
      by_contra hne
      have hα_finsupp : α ∈ ρ.finsupport y := by
        rw [ρ.mem_finsupport]
        exact hne
      exact hα (hy hα_finsupp)
    rw [h1]
    exact ρ.sum_finsupport' y (mem_univ y) hy
  have h_eq : (fun y : M => ∑' α : M, (ρ α : M → ℝ) y) =ᶠ[𝓝 x]
      (fun _ : M => (1 : ℝ)) := h_eq_one_at_x
  unfold tangentSectionAction
  rw [Filter.EventuallyEq.mfderiv_eq h_eq]
  rw [mfderiv_const]
  rfl

theorem divergence_g_pou_tsum [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (ρ : SmoothPartitionOfUnity M I M univ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ x : M, divergenceG (I := I) g X x =
      ∑' α : M, divergenceG (I := I) g
        (smoothSmul (I := I) (ρ α : M → ℝ) (ρ α).contMDiff X) x := by
  intro x
  classical
  set S : Finset M := ρ.fintsupport x with hS_def
  have h_tsum_eq_sum :
      (∑' α : M, divergenceG (I := I) g
          (smoothSmul (I := I) (ρ α : M → ℝ) (ρ α).contMDiff X) x) =
        ∑ α ∈ S, divergenceG (I := I) g
          (smoothSmul (I := I) (ρ α : M → ℝ) (ρ α).contMDiff X) x := by
    refine tsum_eq_sum ?_
    intro α hα
    have hxnotin : x ∉ tsupport (ρ α : M → ℝ) := by
      intro h
      apply hα
      rw [ρ.mem_fintsupport_iff]
      exact h
    rw [divergence_g_smoothSmul (I := I) g (ρ α : M → ℝ) (ρ α).contMDiff X x]
    have hραx : (ρ α : M → ℝ) x = 0 := by
      by_contra hne
      exact hxnotin (subset_tsupport _ hne)
    have htsa_zero : tangentSectionAction (I := I) X (ρ α : M → ℝ) x = 0 := by
      unfold tangentSectionAction
      have h_open : IsOpen (tsupport (ρ α : M → ℝ))ᶜ :=
        (isClosed_tsupport _).isOpen_compl
      have hev : (ρ α : M → ℝ) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [h_open.mem_nhds hxnotin] with y hy
        by_contra hne
        exact hy (subset_tsupport _ hne)
      rw [Filter.EventuallyEq.mfderiv_eq hev, mfderiv_const]
      rfl
    rw [hραx, htsa_zero, zero_mul, add_zero]
  rw [h_tsum_eq_sum]
  have h_each : ∀ α ∈ S,
      divergenceG (I := I) g
        (smoothSmul (I := I) (ρ α : M → ℝ) (ρ α).contMDiff X) x =
        (ρ α : M → ℝ) x * divergenceG (I := I) g X x +
          tangentSectionAction (I := I) X (ρ α : M → ℝ) x := by
    intro α _
    exact divergence_g_smoothSmul (I := I) g (ρ α : M → ℝ) (ρ α).contMDiff X x
  rw [Finset.sum_congr rfl h_each]
  rw [Finset.sum_add_distrib]
  rw [show (∑ α ∈ S, (ρ α : M → ℝ) x * divergenceG (I := I) g X x) =
        (∑ α ∈ S, (ρ α : M → ℝ) x) * divergenceG (I := I) g X x from
      (Finset.sum_mul _ _ _).symm]
  rw [ρ.sum_finsupport' x (mem_univ x)
        (ρ.finsupport_subset_fintsupport x)]
  rw [one_mul]
  have hsum_action : ∑ α ∈ S,
      tangentSectionAction (I := I) X (ρ α : M → ℝ) x = 0 :=
    sum_tangentSectionAction_partitionOfUnity_eq_zero ρ X (by simp)
  rw [hsum_action]
  ring

theorem divergence_g_add [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ x : M, divergenceG (I := I) g (X + Y) x =
      divergenceG (I := I) g X x + divergenceG (I := I) g Y x := by
  intro x
  classical
  rw [divergence_g_def, divergence_g_def, divergence_g_def]
  rw [localDivergence_def, localDivergence_def, localDivergence_def]
  set y₀ : E := extChartAt I x x with hy₀_def
  have hxsrc : x ∈ (extChartAt I x).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact mem_chart_source H x
  have hy₀_target : y₀ ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source hxsrc
  have htarget_open : IsOpen (extChartAt I x).target := isOpen_extChartAt_target (I := I) x
  have htarget_nhd : (extChartAt I x).target ∈ 𝓝 y₀ := htarget_open.mem_nhds hy₀_target
  have hchartCoeff_add : ∀ z ∈ (trivializationAt E (TangentSpace I) x).baseSet,
      ∀ i : Fin (Module.finrank ℝ E),
        chartCoeff (I := I) x (X + Y) i z =
          chartCoeff (I := I) x X i z + chartCoeff (I := I) x Y i z := by
    intro z hz i
    classical
    set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
      trivializationAt E (TangentSpace I) x
    have hadd : (T ⟨z, (X + Y) z⟩).2 = (T ⟨z, X z⟩).2 + (T ⟨z, Y z⟩).2 := by
      have h := (T.linear ℝ hz).map_add (X z) (Y z)
      change (T ⟨z, X z + Y z⟩).2 = (T ⟨z, X z⟩).2 + (T ⟨z, Y z⟩).2
      exact h
    unfold chartCoeff
    rw [hadd]
    rw [LinearEquiv.map_add]
    rw [Finsupp.add_apply]
  have hchartCoeffOnE_add : ∀ y ∈ (extChartAt I x).target,
      ∀ i : Fin (Module.finrank ℝ E),
        chartCoeffOnE (I := I) x (X + Y) i y =
          chartCoeffOnE (I := I) x X i y + chartCoeffOnE (I := I) x Y i y := by
    intro y hy i
    have hsymm_source : (extChartAt I x).symm y ∈ (extChartAt I x).source :=
      (extChartAt I x).map_target hy
    have hsymm_chart : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)] at hsymm_source
      exact hsymm_source
    have hsymm_base : (extChartAt I x).symm y ∈
        (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source]
      exact hsymm_chart
    unfold chartCoeffOnE
    exact hchartCoeff_add ((extChartAt I x).symm y) hsymm_base i
  have hpartial_split : ∀ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (fun y => chartCoeffOnE (I := I) x (X + Y) i y *
          chartDensityOnE (I := I) g x y) y₀ =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (fun y => chartCoeffOnE (I := I) x X i y *
          chartDensityOnE (I := I) g x y) y₀ +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (fun y => chartCoeffOnE (I := I) x Y i y *
          chartDensityOnE (I := I) g x y) y₀ := by
    intro i
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    have hev : (fun y => chartCoeffOnE (I := I) x (X + Y) i y *
            chartDensityOnE (I := I) g x y) =ᶠ[𝓝 y₀]
        (fun y => chartCoeffOnE (I := I) x X i y * chartDensityOnE (I := I) g x y +
          chartCoeffOnE (I := I) x Y i y * chartDensityOnE (I := I) g x y) := by
      filter_upwards [htarget_nhd] with y hy
      rw [hchartCoeffOnE_add y hy i]
      ring
    rw [hev.fderiv_eq]
    have hfX : DifferentiableAt ℝ
        (fun y => chartCoeffOnE (I := I) x X i y * chartDensityOnE (I := I) g x y) y₀ := by
      have hsmooth :=
        (chartCoeffOnE_mul_chartDensityOnE_contDiffOn (I := I) g x X i) y₀ hy₀_target
      exact (hsmooth.contDiffAt htarget_nhd).differentiableAt (by simp)
    have hfY : DifferentiableAt ℝ
        (fun y => chartCoeffOnE (I := I) x Y i y * chartDensityOnE (I := I) g x y) y₀ := by
      have hsmooth :=
        (chartCoeffOnE_mul_chartDensityOnE_contDiffOn (I := I) g x Y i) y₀ hy₀_target
      exact (hsmooth.contDiffAt htarget_nhd).differentiableAt (by simp)
    rw [fderiv_fun_add hfX hfY]
    rfl
  rw [show (∑ i : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (fun y => chartCoeffOnE (I := I) x (X + Y) i y *
                chartDensityOnE (I := I) g x y) y₀) =
          ∑ i : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (fun y => chartCoeffOnE (I := I) x X i y *
                chartDensityOnE (I := I) g x y) y₀ +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (fun y => chartCoeffOnE (I := I) x Y i y *
                chartDensityOnE (I := I) g x y) y₀) from
        Finset.sum_congr rfl (fun i _ => hpartial_split i)]
  rw [Finset.sum_add_distrib]
  rw [add_div]

theorem divergence_g_zero [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) :
    ∀ x : M, divergenceG (I := I) g
      (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x = 0 := by
  intro x
  classical
  rw [divergence_g_def, localDivergence_def]
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact mem_chart_source H x
  set y₀ : E := extChartAt I x x with hy₀_def
  have hxsrc : x ∈ (extChartAt I x).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact mem_chart_source H x
  have hy₀_target : y₀ ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source hxsrc
  have htarget_open : IsOpen (extChartAt I x).target := isOpen_extChartAt_target (I := I) x
  have htarget_nhd : (extChartAt I x).target ∈ 𝓝 y₀ := htarget_open.mem_nhds hy₀_target
  have hchartCoeff_zero : ∀ z ∈ (trivializationAt E (TangentSpace I) x).baseSet,
      ∀ i : Fin (Module.finrank ℝ E),
        chartCoeff (I := I) x
          (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i z = 0 := by
    intro z hz i
    classical
    set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
      trivializationAt E (TangentSpace I) x
    have hzero : ((0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) z : E) = 0 := by
      change ((0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) z : E) = (0 : E)
      rfl
    have h0 : (T ⟨z, (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) z⟩).2 = 0 := by
      have h := (T.linear ℝ hz).map_zero
      change (T ⟨z, (0 : TangentSpace I z)⟩).2 = 0
      exact h
    unfold chartCoeff
    rw [h0]
    simp
  have hchartCoeffOnE_zero : ∀ y ∈ (extChartAt I x).target,
      ∀ i : Fin (Module.finrank ℝ E),
        chartCoeffOnE (I := I) x
          (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i y = 0 := by
    intro y hy i
    have hsymm_source : (extChartAt I x).symm y ∈ (extChartAt I x).source :=
      (extChartAt I x).map_target hy
    have hsymm_chart : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)] at hsymm_source
      exact hsymm_source
    have hsymm_base : (extChartAt I x).symm y ∈
        (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source]
      exact hsymm_chart
    unfold chartCoeffOnE
    exact hchartCoeff_zero _ hsymm_base i
  have hpartial_zero : ∀ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
        (fun y => chartCoeffOnE (I := I) x
          (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i y *
          chartDensityOnE (I := I) g x y) y₀ = 0 := by
    intro i
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    have hev : (fun y => chartCoeffOnE (I := I) x
            (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i y *
            chartDensityOnE (I := I) g x y) =ᶠ[𝓝 y₀]
        (fun _ : E => (0 : ℝ)) := by
      filter_upwards [htarget_nhd] with y hy
      rw [hchartCoeffOnE_zero y hy i]
      ring
    rw [hev.fderiv_eq]
    rw [show (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) from rfl, fderiv_const]
    rfl
  rw [show (∑ i : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (fun y => chartCoeffOnE (I := I) x
                (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i y *
                chartDensityOnE (I := I) g x y) y₀) = 0 from
        Finset.sum_eq_zero (fun i _ => hpartial_zero i)]
  rw [zero_div]

end DivergenceTheorem
end Integral
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/DivergenceTheorem/Global/PartitionOfUnity.lean ======
