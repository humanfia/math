-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/TensorRegularity/WeakSolution/Defs.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/DirichletForm/SourcePairing.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/WeakSolution/WeakSolutionGlobal.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/WeakSolution/WeakSolutionHeadline.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.TensorRegularity.DirichletForm.ChartWeakIdentity
import Submission.DG.Analysis.Elliptic.TensorRegularity.DirichletForm.ChartIntegrationByParts
import Submission.DG.Analysis.Calculus.ContDiff.Support

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/WeakSolution/Defs.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

noncomputable def tensorComponentEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s) : EuclN → ℝ :=
  chartPushedRaw I α
    (tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorComponentEuclid_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s) :
    tensorComponentEuclid (I := I) (M := M) g r s T α P₀ =
      chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2) := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorComponentEuclid_apply_of_mem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorComponentEuclid (I := I) (M := M) g r s T α P₀ y =
      tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  rw [tensorComponentEuclid_def]
  exact chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorComponentEuclid_apply_of_notMem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    {y : EuclN} (hy : y ∉ chartTargetEuclid (I := I) (M := M) α) :
    tensorComponentEuclid (I := I) (M := M) g r s T α P₀ y = 0 := by
  rw [tensorComponentEuclid_def]
  exact chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorComponentEuclid_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s) :
    ContDiffOn ℝ ∞ (tensorComponentEuclid (I := I) (M := M) g r s T α P₀)
      (chartTargetEuclid (I := I) (M := M) α) :=
  chartPushedRaw_tensorChartComponentRaw_contDiffOn (I := I) (M := M)
    g r s T α P₀.1 P₀.2

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorChartComponentRaw_eq_zero_of_section_eq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {x : M} (hx : T.toSection x = 0) :
    tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx x = 0 := by
  classical
  rw [tensorChartComponentRaw_def]
  unfold tensorTrivProj
  rw [hx, ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorChartComponentRaw_tsupport_subset
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tsupport (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx) ⊆
      tsupport T.toFun := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hx_notsupp
  have hzero : T.toFun x = 0 := image_eq_zero_of_notMem_tsupport hx_notsupp
  have hsec : T.toSection x = 0 := by
    have hmod : TensorRSSpace.toModel (T.toSection x) = 0 := hzero
    have := (tensorRSSpaceContinuousLinearEquiv (I := I) r s x).injective
      (a₁ := T.toSection x) (a₂ := 0)
    apply this
    rw [show (tensorRSSpaceContinuousLinearEquiv (I := I) r s x) (T.toSection x) =
        TensorRSSpace.toModel (T.toSection x) from rfl, hmod, ContinuousLinearEquiv.map_zero]
  exact hx (tensorChartComponentRaw_eq_zero_of_section_eq_zero
    (I := I) (M := M) g r s T α Idx Jdx hsec)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorChartComponentRaw_tsupport_subset_chart_source
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source) :
    tsupport (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx) ⊆
      (chartAt H α).source :=
  (tensorChartComponentRaw_tsupport_subset (I := I) (M := M) g r s T α Idx Jdx).trans
    hT_support

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem tensorComponentEuclid_contDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source) :
    ContDiff ℝ ∞ (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) := by
  classical
  have hraw_support : tsupport
      (tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2) ⊆
      (chartAt H α).source :=
    tensorChartComponentRaw_tsupport_subset_chart_source
      (I := I) (M := M) g r s T α P₀.1 P₀.2 hT_support
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α
  set K : Set EuclN :=
    toEuclidean '' ((extChartAt I α) ''
      (tsupport (tensorChartComponentRaw (I := I) (M := M)
        g r s T α P₀.1 P₀.2))) with hK_def
  have hK_compact : IsCompact K :=
    image_toEuclidean_extChartAt_tsupport_compact
      (I := I) (M := M)
      (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
      (α := α) hraw_support
  have hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α :=
    image_toEuclidean_extChartAt_tsupport_subset_chartTargetEuclid
      (I := I) (M := M)
      (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
      (α := α) hraw_support
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · exact ((tensorComponentEuclid_contDiffOn (I := I) (M := M)
      g r s T α P₀).contDiffWithinAt hy).contDiffAt (hopen.mem_nhds hy)
  · have hyK : y ∉ K := fun h => hy (hK_target h)
    have hKc_open : IsOpen Kᶜ := hK_compact.isClosed.isOpen_compl
    refine (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hKc_open.mem_nhds hyK] with z hz
    by_cases hzT : z ∈ chartTargetEuclid (I := I) (M := M) α
    · exact chartPushedRaw_eq_zero_off_image_tsupport
        (I := I) (M := M)
        (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
        α hzT hz
    · exact tensorComponentEuclid_apply_of_notMem
        (I := I) (M := M) g r s T α P₀ hzT

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem tensorComponentEuclid_tsupport_subset
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source) :
    tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆
      chartTargetEuclid (I := I) (M := M) α := by
  classical
  have hraw_support : tsupport
      (tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2) ⊆
      (chartAt H α).source :=
    tensorChartComponentRaw_tsupport_subset_chart_source
      (I := I) (M := M) g r s T α P₀.1 P₀.2 hT_support
  set K : Set EuclN :=
    toEuclidean '' ((extChartAt I α) ''
      (tsupport (tensorChartComponentRaw (I := I) (M := M)
        g r s T α P₀.1 P₀.2))) with hK_def
  have hK_compact : IsCompact K :=
    image_toEuclidean_extChartAt_tsupport_compact
      (I := I) (M := M)
      (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
      (α := α) hraw_support
  have hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α :=
    image_toEuclidean_extChartAt_tsupport_subset_chartTargetEuclid
      (I := I) (M := M)
      (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
      (α := α) hraw_support
  have hsupp : Function.support
      (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆ K := by
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyK
    by_cases hyT : y ∈ chartTargetEuclid (I := I) (M := M) α
    · exact hy (chartPushedRaw_eq_zero_off_image_tsupport
        (I := I) (M := M)
        (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
        α hyT hyK)
    · exact hy (tensorComponentEuclid_apply_of_notMem
        (I := I) (M := M) g r s T α P₀ hyT)
  exact (closure_minimal hsupp hK_compact.isClosed).trans hK_target

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem tensorComponentEuclid_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source) :
    HasCompactSupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) := by
  classical
  have hraw_support : tsupport
      (tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2) ⊆
      (chartAt H α).source :=
    tensorChartComponentRaw_tsupport_subset_chart_source
      (I := I) (M := M) g r s T α P₀.1 P₀.2 hT_support
  set K : Set EuclN :=
    toEuclidean '' ((extChartAt I α) ''
      (tsupport (tensorChartComponentRaw (I := I) (M := M)
        g r s T α P₀.1 P₀.2))) with hK_def
  have hK_compact : IsCompact K :=
    image_toEuclidean_extChartAt_tsupport_compact
      (I := I) (M := M)
      (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
      (α := α) hraw_support
  have hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α :=
    image_toEuclidean_extChartAt_tsupport_subset_chartTargetEuclid
      (I := I) (M := M)
      (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
      (α := α) hraw_support
  have hsupp : Function.support
      (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆ K := by
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyK
    by_cases hyT : y ∈ chartTargetEuclid (I := I) (M := M) α
    · exact hy (chartPushedRaw_eq_zero_off_image_tsupport
        (I := I) (M := M)
        (u := tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2)
        α hyT hyK)
    · exact hy (tensorComponentEuclid_apply_of_notMem
        (I := I) (M := M) g r s T α P₀ hyT)
  exact HasCompactSupport.of_support_subset_isCompact hK_compact hsupp

omit [CompleteSpace E] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem tensorComponent_isSmoothWeakSolution_of_chartIdentity
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (P₀ : CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (f : EuclN → ℝ)
    (hbilin :
      ∀ φ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ (Set.univ : Set EuclN) →
        (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).bilin
            (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ =
          ∫ y in (Set.univ : Set EuclN), f y * φ y) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).IsSmoothWeakSolution
      (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) f := by
  classical
  refine ⟨tensorComponentEuclid_contDiff (I := I) (M := M) g r s T α P₀ hT_support, ?_⟩
  intro φ hφ hφ_cs hφ_support
  exact hbilin φ hφ hφ_cs hφ_support

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/WeakSolution/Defs.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/DirichletForm/SourcePairing.lean ======
section


open DifferentialGeometry.TensorMetric (tensorInnerPointwise tensorInnerPointwise_add_right
  tensorInnerPointwise_zero_right)
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

noncomputable def sourcePairingCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s) : EuclN → ℝ :=
  fun y =>
    ∑ Q : CompIdx E r s,
      covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ *
        ∑ P : CompIdx E r s,
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            tensorComponentEuclid (I := I) (M := M) g r s F α P y

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma sourcePairingCoeff_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s) (y : EuclN) :
    sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y =
      ∑ Q : CompIdx E r s,
        covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ *
          ∑ P : CompIdx E r s,
            covChartMetricGram (I := I) (M := M) g r s α P Q y *
              tensorComponentEuclid (I := I) (M := M) g r s F α P y := rfl

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem sourcePairingCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s) :
    ContDiffOn ℝ ∞ (sourcePairingCoeff (I := I) (M := M) g r s F α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  refine ContDiffOn.sum (fun Q _ => ?_)
  refine ContDiffOn.mul ?_ ?_
  · exact covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α Q P₀
  · refine ContDiffOn.sum (fun P _ => ?_)
    refine ContDiffOn.mul ?_ ?_
    · exact covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q
    · exact tensorComponentEuclid_contDiffOn (I := I) (M := M) g r s F α P

private noncomputable def rotatedSummandBump
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ Q : CompIdx E r s) (χ : M → ℝ) : M → ℝ :=
  fun b => gramInvWeight (I := I) (M := M) g r s α P₀ Q b * χ b

private noncomputable def rotatedSummand
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CompIdx E r s) : SmoothCcTensor g r s :=
  chartBasisTensorSection (I := I) (M := M) g r s α
    (rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ)
    (gramInvWeight_mul_bump_contMDiffOn (I := I) (M := M) g r s α P₀ Q hχs)
    (gramInvWeight_mul_bump_tsupport (I := I) (M := M) g r s α P₀ Q hχt)
    Q

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma rotatedTestSection_eq_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source) :
    rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt =
      ∑ Q : CompIdx E r s,
        rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma smoothCcTensor_finsetSum_toFun_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {ι : Type*} (t : Finset ι) (S : ι → SmoothCcTensor g r s) (x : M) :
    (∑ i ∈ t, S i).toFun x = ∑ i ∈ t, (S i).toFun x := by
  classical
  induction t using Finset.induction with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, SmoothCcTensor.toFun_zero,
        Pi.zero_apply]
  | insert i A hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        SmoothCcTensor.toFun_add, Pi.add_apply, ih]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma rotatedTestSection_toFun_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source) (x : M) :
    (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun x =
      ∑ Q : CompIdx E r s,
        (rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toFun x := by
  rw [rotatedTestSection_eq_sum (I := I) (M := M) g r s α P₀ hχs hχt]
  exact smoothCcTensor_finsetSum_toFun_apply (I := I) (M := M) g r s
    Finset.univ _ x

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma rotatedSummand_toFun_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CompIdx E r s) (x : M) :
    (rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toFun x =
      TensorRSSpace.toModel
        (rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ x •
          chartBasisFiberSection (I := I) (M := M) r s α Q x) := by
  unfold rotatedSummand rotatedSummandBump
  rw [SmoothCcTensor.toFun_apply,
    chartBasisTensorSection_toSection_apply (I := I) (M := M) g r s α
      (gramInvWeight_mul_bump_contMDiffOn (I := I) (M := M) g r s α P₀ Q hχs)
      (gramInvWeight_mul_bump_tsupport (I := I) (M := M) g r s α P₀ Q hχt) Q x]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma rotatedSummand_toFun_eq_zero_of_bump_eq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CompIdx E r s) {x : M} (hx : χ x = 0) :
    (rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toFun x = 0 := by
  rw [rotatedSummand_toFun_apply (I := I) (M := M) g r s α P₀ hχs hχt Q x]
  have hbump : rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ x = 0 := by
    unfold rotatedSummandBump
    rw [hx, mul_zero]
  rw [hbump, zero_smul, TensorRSSpace.toModel_zero]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma rotatedTestSection_toFun_eq_zero_of_bump_eq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    {x : M} (hx : χ x = 0) :
    (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun x = 0 := by
  classical
  rw [rotatedTestSection_toFun_apply (I := I) (M := M) g r s α P₀ hχs hχt x]
  refine Finset.sum_eq_zero (fun Q _ => ?_)
  exact rotatedSummand_toFun_eq_zero_of_bump_eq_zero (I := I) (M := M)
    g r s α P₀ hχs hχt Q hx

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma sourcePairingIntegrand_eq_zero_of_bump_eq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    {x : M} (hx : χ x = 0) :
    tensorInnerPointwise (I := I) (M := M) g r s x (F.toFun x)
        ((rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun x) =
      0 := by
  rw [rotatedTestSection_toFun_eq_zero_of_bump_eq_zero (I := I) (M := M)
    g r s α P₀ hχs hχt hx]
  exact tensorInnerPointwise_zero_right (I := I) (M := M) g r s x (F.toFun x)

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma sourcePairingIntegrand_tsupport_subset
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source) :
    tsupport
        (fun x : M =>
          tensorInnerPointwise (I := I) (M := M) g r s x (F.toFun x)
            ((rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun
              x)) ⊆
      (chartAt H α).source := by
  refine (closure_minimal ?_ (isClosed_tsupport χ)).trans hχt
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hx_notsupp
  exact hx (sourcePairingIntegrand_eq_zero_of_bump_eq_zero (I := I) (M := M)
    g r s F α P₀ hχs hχt
    (image_eq_zero_of_notMem_tsupport hx_notsupp))

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma sourcePairingIntegrand_continuous
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source) :
    Continuous
      (fun x : M =>
        tensorInnerPointwise (I := I) (M := M) g r s x (F.toFun x)
          ((rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun
            x)) :=
  DifferentialGeometry.Integral.L2.SmoothCcTensor.continuous_inner_cross
    (I := I) (M := M)
    F (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma wrappedComponentProj_F_section_eq_tensorChartComponentRaw
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M) (b : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    wrappedComponentProj (I := I) (M := M) r s α b Idx Jdx (F.toSection b) =
      tensorChartComponentRaw (I := I) (M := M) g r s F α Idx Jdx b := by
  rw [wrappedComponentProj_apply, tensorChartComponentRaw_def]
  rfl

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma wrappedComponentProj_rotatedSummand_section
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CompIdx E r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    wrappedComponentProj (I := I) (M := M) r s α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) Idx Jdx
        ((rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toSection
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      chartPushedRaw I α (rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ)
          y *
        (if (Idx, Jdx) = Q then (1 : ℝ) else 0) := by
  rw [wrappedComponentProj_apply]
  rw [show tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          ((rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toSection
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) =
      tensorChartComponentRaw (I := I) (M := M) g r s
          (rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q) α Idx Jdx
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) from rfl]
  exact chartBasisTensorSection_chartComp (I := I) (M := M) g r s α
    (gramInvWeight_mul_bump_contMDiffOn (I := I) (M := M) g r s α P₀ Q hχs)
    (gramInvWeight_mul_bump_tsupport (I := I) (M := M) g r s α P₀ Q hχt)
    Q Idx Jdx hy

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartPushedRaw_rotatedSummandBump_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ Q : CompIdx E r s) {χ : M → ℝ}
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartPushedRaw I α (rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ) y =
      covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ *
        chartPushedRaw I α χ y := by
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
  unfold rotatedSummandBump
  have hb_eq : (toEuclidean (E := E))
      ((extChartAt I α)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) = y := by
    have hy' : y ∈ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I α).target := by
      rw [← chartTargetEuclid_eq_preimage_symm (I := I) (M := M)]; exact hy
    rw [(extChartAt I α).right_inv hy', ContinuousLinearEquiv.apply_symm_apply]
  rw [show gramInvWeight (I := I) (M := M) g r s α P₀ Q
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ from by
    unfold gramInvWeight; rw [hb_eq]]
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α χ hy]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorInnerPointwise_F_rotatedSummand_chart
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CompIdx E r s)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorInnerPointwise (I := I) (M := M) g r s
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (F.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        ((rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toFun
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ *
        chartPushedRaw I α χ y *
        ∑ P : CompIdx E r s,
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            tensorComponentEuclid (I := I) (M := M) g r s F α P y := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hb_chart : b ∈ (chartAt H α).source :=
    symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  rw [show F.toFun b = TensorRSSpace.toModel (F.toSection b) from rfl]
  rw [show (rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toFun b =
      TensorRSSpace.toModel
        ((rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toSection b)
      from rfl]
  rw [tensorInnerPointwise_toModel_eq_component_sum (I := I) (M := M)
    g r s α hb_chart (F.toSection b)
    ((rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toSection b)]
  have hterm : ∀ P Q' : CompIdx E r s,
      chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
            (tensorChartBasisElement (E := E) r s P.1 P.2)
            (tensorChartBasisElement (E := E) r s Q'.1 Q'.2) *
          (wrappedComponentProj (I := I) (M := M) r s α b P.1 P.2
              (F.toSection b) *
            wrappedComponentProj (I := I) (M := M) r s α b Q'.1 Q'.2
              ((rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toSection
                b)) =
        covChartMetricGram (I := I) (M := M) g r s α P Q' y *
          (tensorComponentEuclid (I := I) (M := M) g r s F α P y *
            (chartPushedRaw I α
                (rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ) y *
              (if (Q'.1, Q'.2) = Q then (1 : ℝ) else 0))) := by
    intro P Q'
    rw [show chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
          (tensorChartBasisElement (E := E) r s P.1 P.2)
          (tensorChartBasisElement (E := E) r s Q'.1 Q'.2) =
        covChartMetricGram (I := I) (M := M) g r s α P Q' y from by
      rw [covChartMetricGram_def, ← hb_def]]
    rw [wrappedComponentProj_F_section_eq_tensorChartComponentRaw
      (I := I) (M := M) g r s F α b P.1 P.2]
    rw [show tensorChartComponentRaw (I := I) (M := M) g r s F α P.1 P.2 b =
        tensorComponentEuclid (I := I) (M := M) g r s F α P y from by
      rw [tensorComponentEuclid_apply_of_mem (I := I) (M := M) g r s F α P hy,
        hb_def]]
    rw [wrappedComponentProj_rotatedSummand_section (I := I) (M := M)
      g r s α P₀ hχs hχt Q Q'.1 Q'.2 hy]
  rw [Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl
    (fun Q' _ => hterm P Q'))]
  have hcollapse : ∀ P : CompIdx E r s,
      (∑ Q' : CompIdx E r s,
          covChartMetricGram (I := I) (M := M) g r s α P Q' y *
            (tensorComponentEuclid (I := I) (M := M) g r s F α P y *
              (chartPushedRaw I α
                  (rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ) y *
                (if (Q'.1, Q'.2) = Q then (1 : ℝ) else 0)))) =
        covChartMetricGram (I := I) (M := M) g r s α P Q y *
          (tensorComponentEuclid (I := I) (M := M) g r s F α P y *
            chartPushedRaw I α
              (rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ) y) := by
    intro P
    rw [Finset.sum_eq_single Q]
    · rw [show ((Q.1, Q.2) : CompIdx E r s) = Q from Prod.ext rfl rfl,
        ite_eq_left rfl, mul_one]
    · intro Q' _ hne
      rw [ite_eq_right (fun h => hne (Prod.ext (congrArg Prod.fst h)
        (congrArg Prod.snd h))), mul_zero, mul_zero, mul_zero]
    · intro hQ
      exact absurd (Finset.mem_univ Q) hQ
  rw [Finset.sum_congr rfl (fun P _ => hcollapse P)]
  rw [chartPushedRaw_rotatedSummandBump_eq (I := I) (M := M) g r s α P₀ Q
    (χ := χ) hy]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  ring

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorInnerPointwise_F_rotatedTestSection_chart
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorInnerPointwise (I := I) (M := M) g r s
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (F.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        ((rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      chartPushedRaw I α χ y * sourcePairingCoeff (I := I) (M := M) g r s F α P₀
        y := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  rw [rotatedTestSection_toFun_apply (I := I) (M := M) g r s α P₀ hχs hχt b]
  have hadd :
      tensorInnerPointwise (I := I) (M := M) g r s b (F.toFun b)
          (∑ Q : CompIdx E r s,
            (rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toFun b) =
        ∑ Q : CompIdx E r s,
          tensorInnerPointwise (I := I) (M := M) g r s b (F.toFun b)
            ((rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toFun b) := by
    induction (Finset.univ : Finset (CompIdx E r s)) using Finset.induction with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact tensorInnerPointwise_zero_right (I := I) (M := M) g r s b
          (F.toFun b)
    | insert Q A hQ ih =>
        rw [Finset.sum_insert hQ, Finset.sum_insert hQ,
          tensorInnerPointwise_add_right, ih]
  rw [hadd]
  rw [Finset.sum_congr rfl (fun Q _ =>
    tensorInnerPointwise_F_rotatedSummand_chart (I := I) (M := M) g r s F α P₀
      hχs hχt Q hy)]
  rw [sourcePairingCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  ring

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorL2Inner_rotatedTestSection_chart_pull
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source) :
    tensorL2Inner (I := I) (M := M) g r s F.toFun
        (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y * chartPushedRaw I α χ y *
          sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y
        ∂(MeasureTheory.Measure.map (toEuclidean : E → EuclN)
            (modelHaar (E := E))) := by
  classical
  rw [show tensorL2Inner (I := I) (M := M) g r s F.toFun
        (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun =
      ∫ x, tensorInnerPointwise (I := I) (M := M) g r s x (F.toFun x)
          ((rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) from rfl]
  have hcont : Continuous
      (fun x : M =>
        tensorInnerPointwise (I := I) (M := M) g r s x (F.toFun x)
          ((rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun
            x)) :=
    sourcePairingIntegrand_continuous (I := I) (M := M) g r s F α P₀ hχs hχt
  have hsupp : tsupport
      (fun x : M =>
        tensorInnerPointwise (I := I) (M := M) g r s x (F.toFun x)
          ((rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun
            x)) ⊆
      (chartAt H α).source :=
    sourcePairingIntegrand_tsupport_subset (I := I) (M := M) g r s F α P₀ hχs
      hχt
  rw [integral_riemannianVolumeMeasure_eq_euclidean_chartTarget
    (I := I) (M := M) g α hcont hsupp]
  have hctE_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α).measurableSet
  refine setIntegral_congr_fun hctE_meas (fun y hy => ?_)
  rw [tensorInnerPointwise_F_rotatedTestSection_chart (I := I) (M := M)
    g r s F α P₀ hχs hχt hy]
  ring

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/DirichletForm/SourcePairing.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/WeakSolution/WeakSolutionGlobal.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

noncomputable def lowerOrderRotationLOCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) (Q : CompIdx E r s) :
    EuclN → ℝ :=
  fun y =>
    ∑ p : CompIdx E r s,
      covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Q.1 p.1 Q.2 p.2 y *
        covChartMetricGramInv (I := I) (M := M) g r s α y p P₀

noncomputable def covLowerOrderRotationGradCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun y =>
    ∑ P : CompIdx E r s,
      ∑ Q : CompIdx E r s,
        covChartMetricGram (I := I) (M := M) g r s α P Q y *
          ∑ k : Fin (Module.finrank ℝ E),
            chartInvGramEuclid (I := I) g α k l y *
              covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2 y *
              covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covLowerOrderRotationGradCoeff_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) (y : EuclN) :
    covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y =
      ∑ P : CompIdx E r s,
        ∑ Q : CompIdx E r s,
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              chartInvGramEuclid (I := I) g α k l y *
                covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2 y *
                covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ := rfl

noncomputable def covLowerOrderRotationValueCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s) : EuclN → ℝ :=
  fun y =>
    ∑ P : CompIdx E r s,
      ∑ Q : CompIdx E r s,
        covChartMetricGram (I := I) (M := M) g r s α P Q y *
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramEuclid (I := I) g α k l y *
                (euclidPartial (E := E) k
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T α P.1 P.2)) y *
                    lowerOrderRotationLOCoeff (I := I) (M := M) g r s α P₀ l Q y
                  + covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α k P.1 P.2 y *
                      euclidPartial (E := E) l
                        (gramInvEntry (I := I) (M := M) g r s α Q P₀) y
                  + covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α k P.1 P.2 y *
                      lowerOrderRotationLOCoeff (I := I) (M := M)
                        g r s α P₀ l Q y)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covLowerOrderRotationValueCoeff_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s) (y : EuclN) :
    covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y =
      ∑ P : CompIdx E r s,
        ∑ Q : CompIdx E r s,
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                chartInvGramEuclid (I := I) g α k l y *
                  (euclidPartial (E := E) k
                        (chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s T α P.1 P.2)) y *
                      lowerOrderRotationLOCoeff (I := I) (M := M)
                        g r s α P₀ l Q y
                    + covDerivLowerOrderTerm (I := I) (M := M)
                          g r s T α k P.1 P.2 y *
                        euclidPartial (E := E) l
                          (gramInvEntry (I := I) (M := M) g r s α Q P₀) y
                    + covDerivLowerOrderTerm (I := I) (M := M)
                          g r s T α k P.1 P.2 y *
                        lowerOrderRotationLOCoeff (I := I) (M := M)
                          g r s α P₀ l Q y) := rfl

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma covDerivLowerOrderTerm_rotatedTestSection_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (l : Fin (Module.finrank ℝ E)) (Q : CompIdx E r s)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    covDerivLowerOrderTerm (I := I) (M := M) g r s
        (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
        α l Q.1 Q.2 y =
      lowerOrderRotationLOCoeff (I := I) (M := M) g r s α P₀ l Q y *
        chartPushedRaw I α χ y := by
  classical
  rw [covDerivLowerOrderTerm_def, lowerOrderRotationLOCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [rotatedTestSection_chartComp (I := I) (M := M) g r s α P₀ hχs hχt p hy]
  ring

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covLowerOrderIntegrand_rotated_collapse
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    covLowerOrderIntegrand (I := I) (M := M) g r s T
        (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt) α y =
      covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y *
          chartPushedRaw I α χ y +
        ∑ l : Fin (Module.finrank ℝ E),
          covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
            euclidPartial (E := E) l (chartPushedRaw I α χ) y := by
  classical
  rw [covLowerOrderIntegrand_def, covLowerOrderRotationValueCoeff_def]
  unfold covLowerOrderRotationGradCoeff
  have hleibniz : ∀ Q : CompIdx E r s, ∀ l : Fin (Module.finrank ℝ E),
      euclidPartial (E := E) l
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s
              (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
              α Q.1 Q.2)) y =
        euclidPartial (E := E) l
            (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
          chartPushedRaw I α χ y +
        covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ *
          euclidPartial (E := E) l (chartPushedRaw I α χ) y := fun Q l =>
    euclidPartial_chartPushedRaw_rotatedTestSection_eqOn (I := I) (M := M)
      g r s α P₀ hχs hχt Q l hy
  have hsummand : ∀ P Q : CompIdx E r s, ∀ k l : Fin (Module.finrank ℝ E),
      chartInvGramEuclid (I := I) g α k l y *
          (euclidPartial (E := E) k
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s T α P.1 P.2)) y *
              covDerivLowerOrderTerm (I := I) (M := M) g r s
                (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
                α l Q.1 Q.2 y
            + covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2 y *
                euclidPartial (E := E) l
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s
                      (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
                      α Q.1 Q.2)) y
            + covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2 y *
                covDerivLowerOrderTerm (I := I) (M := M) g r s
                  (rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
                  α l Q.1 Q.2 y) =
        chartInvGramEuclid (I := I) g α k l y *
            (euclidPartial (E := E) k
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M)
                      g r s T α P.1 P.2)) y *
                lowerOrderRotationLOCoeff (I := I) (M := M) g r s α P₀ l Q y
              + covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α k P.1 P.2 y *
                  euclidPartial (E := E) l
                    (gramInvEntry (I := I) (M := M) g r s α Q P₀) y
              + covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α k P.1 P.2 y *
                  lowerOrderRotationLOCoeff (I := I) (M := M)
                    g r s α P₀ l Q y) * chartPushedRaw I α χ y +
          chartInvGramEuclid (I := I) g α k l y *
              covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2 y *
              covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ *
            euclidPartial (E := E) l (chartPushedRaw I α χ) y := by
    intro P Q k l
    rw [covDerivLowerOrderTerm_rotatedTestSection_eq (I := I) (M := M)
      g r s α P₀ hχs hχt l Q hy, hleibniz Q l]
    ring
  rw [Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun Q _ => by
    rw [Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl
      (fun l _ => hsummand P Q k l))]))]
  have hsplit : ∀ P Q : CompIdx E r s,
      (∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          (chartInvGramEuclid (I := I) g α k l y *
              (euclidPartial (E := E) k
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s T α P.1 P.2)) y *
                  lowerOrderRotationLOCoeff (I := I) (M := M) g r s α P₀ l Q y
                + covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α k P.1 P.2 y *
                    euclidPartial (E := E) l
                      (gramInvEntry (I := I) (M := M) g r s α Q P₀) y
                + covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α k P.1 P.2 y *
                    lowerOrderRotationLOCoeff (I := I) (M := M)
                      g r s α P₀ l Q y) * chartPushedRaw I α χ y +
            chartInvGramEuclid (I := I) g α k l y *
                covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2 y *
                covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ *
              euclidPartial (E := E) l (chartPushedRaw I α χ) y)) =
        (∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramEuclid (I := I) g α k l y *
              (euclidPartial (E := E) k
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s T α P.1 P.2)) y *
                  lowerOrderRotationLOCoeff (I := I) (M := M) g r s α P₀ l Q y
                + covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α k P.1 P.2 y *
                    euclidPartial (E := E) l
                      (gramInvEntry (I := I) (M := M) g r s α Q P₀) y
                + covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α k P.1 P.2 y *
                    lowerOrderRotationLOCoeff (I := I) (M := M)
                      g r s α P₀ l Q y)) * chartPushedRaw I α χ y +
          ∑ l : Fin (Module.finrank ℝ E),
            (∑ k : Fin (Module.finrank ℝ E),
              chartInvGramEuclid (I := I) g α k l y *
                covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2 y *
                covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀) *
              euclidPartial (E := E) l (chartPushedRaw I α χ) y := by
    intro P Q
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun Q _ => by
    rw [hsplit P Q, mul_add]))]
  simp only [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    rw [mul_assoc]
  · have hLHS :
        (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ l : Fin (Module.finrank ℝ E),
              (∑ k : Fin (Module.finrank ℝ E),
                chartInvGramEuclid (I := I) g α k l y *
                  covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α k P.1 P.2 y *
                  covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀) *
                euclidPartial (E := E) l (chartPushedRaw I α χ) y) =
          ∑ l : Fin (Module.finrank ℝ E), ∑ P : CompIdx E r s,
            ∑ Q : CompIdx E r s, ∑ k : Fin (Module.finrank ℝ E),
              covChartMetricGram (I := I) (M := M) g r s α P Q y *
                (chartInvGramEuclid (I := I) g α k l y *
                  covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α k P.1 P.2 y *
                  covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀) *
                euclidPartial (E := E) l (chartPushedRaw I α χ) y := by
      have h1 : ∀ P Q : CompIdx E r s,
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
              ∑ l : Fin (Module.finrank ℝ E),
                (∑ k : Fin (Module.finrank ℝ E),
                  chartInvGramEuclid (I := I) g α k l y *
                    covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α k P.1 P.2 y *
                    covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀) *
                  euclidPartial (E := E) l (chartPushedRaw I α χ) y =
            ∑ l : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
              covChartMetricGram (I := I) (M := M) g r s α P Q y *
                (chartInvGramEuclid (I := I) g α k l y *
                  covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α k P.1 P.2 y *
                  covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀) *
                euclidPartial (E := E) l (chartPushedRaw I α χ) y := by
        intro P Q
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl
        (fun Q _ => h1 P Q))]
      rw [Finset.sum_congr rfl (fun P (_ : P ∈ (Finset.univ : Finset (CompIdx E r s))) =>
        Finset.sum_comm (s := (Finset.univ : Finset (CompIdx E r s)))
          (t := (Finset.univ : Finset (Fin (Module.finrank ℝ E)))))]
      rw [Finset.sum_comm]
    have hRHS :
        (∑ l : Fin (Module.finrank ℝ E),
          (∑ P : CompIdx E r s, ∑ Q : CompIdx E r s,
            covChartMetricGram (I := I) (M := M) g r s α P Q y *
              ∑ k : Fin (Module.finrank ℝ E),
                chartInvGramEuclid (I := I) g α k l y *
                  covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α k P.1 P.2 y *
                  covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀) *
            euclidPartial (E := E) l (chartPushedRaw I α χ) y) =
          ∑ l : Fin (Module.finrank ℝ E), ∑ P : CompIdx E r s,
            ∑ Q : CompIdx E r s, ∑ k : Fin (Module.finrank ℝ E),
              covChartMetricGram (I := I) (M := M) g r s α P Q y *
                (chartInvGramEuclid (I := I) g α k l y *
                  covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α k P.1 P.2 y *
                  covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀) *
                euclidPartial (E := E) l (chartPushedRaw I α χ) y := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hLHS, hRHS]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
lemma euclidPartial_contDiffOn_target
    (α : M) (l : Fin (Module.finrank ℝ E))
    {u : EuclN → ℝ}
    (hu : ContDiffOn ℝ ∞ u (chartTargetEuclid (I := I) (M := M) α)) :
    ContDiffOn ℝ ∞ (euclidPartial (E := E) l u)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have hfderiv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z)
      (chartTargetEuclid (I := I) (M := M) α) := by
    have hsucc : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) u
        (chartTargetEuclid (I := I) (M := M) α) := by
      rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from rfl]; exact hu
    have hfw : ContDiffOn ℝ ∞ (fderivWithin ℝ u
        (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
      ((contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn).mp hsucc).2.2
    refine hfw.congr (fun z hz => ?_)
    exact (fderivWithin_of_isOpen (f := u) (𝕜 := ℝ) hopen hz).symm
  have hcomp : ContDiffOn ℝ ∞
      ((fun L : EuclN →L[ℝ] ℝ => L (EuclideanSpace.single l 1)) ∘
        (fun z => fderiv ℝ u z))
      (chartTargetEuclid (I := I) (M := M) α) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single l 1)).contDiff.comp_contDiffOn hfderiv
  refine hcomp.congr (fun z _ => ?_)
  rfl

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma lowerOrderRotationLOCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) (Q : CompIdx E r s) :
    ContDiffOn ℝ ∞ (lowerOrderRotationLOCoeff (I := I) (M := M) g r s α P₀ l Q)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  refine ContDiffOn.sum (fun p _ => ?_)
  exact (covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M)
      g r s α l Q.1 p.1 Q.2 p.2).mul
    (covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α p P₀)

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma covDerivLowerOrderTerm_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (k : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (covDerivLowerOrderTerm (I := I) (M := M) g r s T α k Idx Jdx)
      (chartTargetEuclid (I := I) (M := M) α) :=
  covDerivComponent_lowerOrder_contDiffOn (I := I) (M := M) g r s T α k Idx Jdx
    (fun Idx' Jdx' => chartPushedRaw_tensorChartComponentRaw_contDiffOn
      (I := I) (M := M) g r s T α Idx' Jdx')

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covLowerOrderRotationGradCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold covLowerOrderRotationGradCoeff
  refine ContDiffOn.sum (fun P _ => ContDiffOn.sum (fun Q _ => ?_))
  refine (covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q).mul ?_
  refine ContDiffOn.sum (fun k _ => ?_)
  exact ((chartInvGramEuclid_contDiffOn (I := I) g α k l).mul
      (covDerivLowerOrderTerm_contDiffOn (I := I) (M := M) g r s T α k P.1 P.2)).mul
    (covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α Q P₀)

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covLowerOrderRotationValueCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s) :
    ContDiffOn ℝ ∞
      (covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold covLowerOrderRotationValueCoeff
  refine ContDiffOn.sum (fun P _ => ContDiffOn.sum (fun Q _ => ?_))
  refine (covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q).mul ?_
  refine ContDiffOn.sum (fun k _ => ContDiffOn.sum (fun l _ => ?_))
  refine (chartInvGramEuclid_contDiffOn (I := I) g α k l).mul ?_
  have hloT : ContDiffOn ℝ ∞
      (covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2)
      (chartTargetEuclid (I := I) (M := M) α) :=
    covDerivLowerOrderTerm_contDiffOn (I := I) (M := M) g r s T α k P.1 P.2
  have hloVc : ContDiffOn ℝ ∞
      (lowerOrderRotationLOCoeff (I := I) (M := M) g r s α P₀ l Q)
      (chartTargetEuclid (I := I) (M := M) α) :=
    lowerOrderRotationLOCoeff_contDiffOn (I := I) (M := M) g r s α P₀ l Q
  have hdkT : ContDiffOn ℝ ∞
      (euclidPartial (E := E) k
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T α P.1 P.2)))
      (chartTargetEuclid (I := I) (M := M) α) :=
    euclidPartial_chartPushedRaw_contDiffOn (I := I) (M := M) g r s T α k P.1 P.2
  have hdlGinv : ContDiffOn ℝ ∞
      (euclidPartial (E := E) l
        (gramInvEntry (I := I) (M := M) g r s α Q P₀))
      (chartTargetEuclid (I := I) (M := M) α) :=
    euclidPartial_contDiffOn_target (I := I) (M := M) α l
      (covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α Q P₀)
  exact ((hdkT.mul hloVc).add (hloT.mul hdlGinv)).add (hloT.mul hloVc)

noncomputable def covPrincipalRotationCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s) : EuclN → ℝ :=
  fun y =>
    ∑ P : CompIdx E r s,
      ∑ Q : CompIdx E r s,
        covChartMetricGram (I := I) (M := M) g r s α P Q y *
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramEuclid (I := I) g α k l y *
                  euclidPartial (E := E) k
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s T α P.1 P.2)) y *
                euclidPartial (E := E) l
                  (gramInvEntry (I := I) (M := M) g r s α Q P₀) y

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covPrincipalRotationCoeff_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s) (y : EuclN) :
    covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y =
      ∑ P : CompIdx E r s,
        ∑ Q : CompIdx E r s,
          covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                chartInvGramEuclid (I := I) g α k l y *
                    euclidPartial (E := E) k
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T α P.1 P.2)) y *
                  euclidPartial (E := E) l
                    (gramInvEntry (I := I) (M := M) g r s α Q P₀) y := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covPrincipalRotationRemainder_eq_coeff_mul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (y : EuclN) :
    covPrincipalRotationRemainder (I := I) (M := M) g r s T α P₀ χ y =
      covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y *
        chartPushedRaw I α χ y := by
  classical
  rw [covPrincipalRotationRemainder_def, covPrincipalRotationCoeff_def,
    Finset.sum_mul]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  have hinner :
      (∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramEuclid (I := I) g α k l y *
              euclidPartial (E := E) k
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s T α P.1 P.2)) y *
            (euclidPartial (E := E) l
                (gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
              chartPushedRaw I α χ y)) =
        (∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramEuclid (I := I) g α k l y *
                euclidPartial (E := E) k
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M)
                      g r s T α P.1 P.2)) y *
              euclidPartial (E := E) l
                (gramInvEntry (I := I) (M := M) g r s α Q P₀) y) * chartPushedRaw I α χ y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  rw [hinner, ← mul_assoc]

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covPrincipalRotationCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s) :
    ContDiffOn ℝ ∞ (covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold covPrincipalRotationCoeff
  refine ContDiffOn.sum (fun P _ => ContDiffOn.sum (fun Q _ => ?_))
  refine (covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q).mul ?_
  refine ContDiffOn.sum (fun k _ => ContDiffOn.sum (fun l _ => ?_))
  refine ((chartInvGramEuclid_contDiffOn (I := I) g α k l).mul ?_).mul ?_
  · exact euclidPartial_chartPushedRaw_contDiffOn (I := I) (M := M)
      g r s T α k P.1 P.2
  · exact euclidPartial_contDiffOn_target (I := I) (M := M) α l
      (covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α Q P₀)

noncomputable def weightedGradCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun y => densityOnEuclid (I := I) g α y *
    covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma weightedGradCoeff_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) :
    weightedGradCoeff (I := I) (M := M) g r s T α P₀ l =
      (fun y => densityOnEuclid (I := I) g α y *
        covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y) :=
  rfl

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem weightedGradCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l)
      (chartTargetEuclid (I := I) (M := M) α) := by
  rw [weightedGradCoeff_eq]
  exact (densityOnEuclid_contDiffOn (I := I) g α).mul
    (covLowerOrderRotationGradCoeff_contDiffOn (I := I) (M := M) g r s T α P₀ l)

noncomputable def tensorComponentWeakRHS
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s) : EuclN → ℝ := by
  classical
  exact fun y =>
    if y ∈ chartTargetEuclid (I := I) (M := M) α then
      densityOnEuclid (I := I) g α y *
          sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y -
        densityOnEuclid (I := I) g α y *
          covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y -
        densityOnEuclid (I := I) g α y *
          covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y +
        ∑ l : Fin (Module.finrank ℝ E),
          euclidPartial (E := E) l
            (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y
    else 0

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorComponentWeakRHS_apply_of_mem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀ y =
      densityOnEuclid (I := I) g α y *
          sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y -
        densityOnEuclid (I := I) g α y *
          covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y -
        densityOnEuclid (I := I) g α y *
          covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y +
        ∑ l : Fin (Module.finrank ℝ E),
          euclidPartial (E := E) l
            (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y := by
  unfold tensorComponentWeakRHS
  rw [ite_eq_left hy]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorComponentWeakRHS_apply_of_notMem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    {y : EuclN} (hy : y ∉ chartTargetEuclid (I := I) (M := M) α) :
    tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀ y = 0 := by
  unfold tensorComponentWeakRHS
  rw [ite_eq_right hy]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma contDiff_of_contDiffOn_zero_off_closed_local
    {P : EuclN → ℝ} {U C : Set EuclN}
    (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U)
    (hP : ContDiffOn ℝ ∞ P U) (hzero : ∀ y, y ∉ C → P y = 0) :
    ContDiff ℝ ∞ P := by
  classical
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact hP.contDiffAt (hU.mem_nhds hy)
  · have hyC : y ∉ C := fun hyC => hy (hCU hyC)
    have hy_nhds : Cᶜ ∈ 𝓝 y := hC.isOpen_compl.mem_nhds hyC
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hy_nhds] with z hz using hzero z hz

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma euclidPartial_eq_zero_off_closed
    {u : EuclN → ℝ} {C : Set EuclN} (hC : IsClosed C)
    (hu : ∀ z, z ∉ C → u z = 0)
    (l : Fin (Module.finrank ℝ E)) {y : EuclN} (hy : y ∉ C) :
    euclidPartial (E := E) l u y = 0 := by
  classical
  have hy_nhds : Cᶜ ∈ 𝓝 y := hC.isOpen_compl.mem_nhds hy
  have hu_evt : u =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
    Filter.eventually_of_mem hy_nhds (fun z hz => hu z hz)
  rw [euclidPartial_def, Filter.EventuallyEq.fderiv_eq hu_evt,
    fderiv_const_apply, zero_apply]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma euclidPartial_eq_zero_of_open_zero
    {u : EuclN → ℝ} {U : Set EuclN} (hU : IsOpen U) {y : EuclN} (hy : y ∈ U)
    (hu : ∀ z ∈ U, u z = 0) (l : Fin (Module.finrank ℝ E)) :
    euclidPartial (E := E) l u y = 0 := by
  classical
  have hu_evt : u =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
    Filter.eventually_of_mem (hU.mem_nhds hy) (fun z hz => hu z hz)
  rw [euclidPartial_def, Filter.EventuallyEq.fderiv_eq hu_evt,
    fderiv_const_apply, zero_apply]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorComponentEuclid_eq_zero_off_image
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P : CompIdx E r s)
    {y : EuclN}
    (hy : y ∉ toEuclidean '' ((extChartAt I α) '' tsupport S.toFun)) :
    tensorComponentEuclid (I := I) (M := M) g r s S α P y = 0 := by
  classical
  by_cases hyT : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [tensorComponentEuclid_def]
    refine chartPushedRaw_eq_zero_off_image_tsupport (I := I) (M := M)
      (u := tensorChartComponentRaw (I := I) (M := M) g r s S α P.1 P.2)
      α hyT (fun hmem => hy ?_)
    have hsub := tensorChartComponentRaw_tsupport_subset (I := I) (M := M)
      g r s S α P.1 P.2
    exact (Set.image_mono (Set.image_mono hsub)) hmem
  · exact tensorComponentEuclid_apply_of_notMem (I := I) (M := M) g r s S α P hyT

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma image_tsupport_isCompact
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (hS_support : tsupport S.toFun ⊆ (chartAt H α).source) :
    IsCompact (toEuclidean '' ((extChartAt I α) '' tsupport S.toFun)) := by
  have hcontOn : ContinuousOn (extChartAt I α) (tsupport S.toFun) := by
    refine (continuousOn_extChartAt (I := I) α).mono ?_
    intro x hx
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact hS_support hx
  have hTcompact : IsCompact (tsupport S.toFun) := S.hasCompactSupport
  have himg1 : IsCompact ((extChartAt I α) '' tsupport S.toFun) :=
    hTcompact.image_of_continuousOn hcontOn
  exact himg1.image (toEuclidean (E := E)).continuous

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma image_tsupport_subset_target
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (hS_support : tsupport S.toFun ⊆ (chartAt H α).source) :
    toEuclidean '' ((extChartAt I α) '' tsupport S.toFun) ⊆
      chartTargetEuclid (I := I) (M := M) α := by
  rintro y ⟨w, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨(extChartAt I α) x, ?_, rfl⟩
  have hx_source : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact hS_support hx
  exact (extChartAt I α).map_source hx_source

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorComponentWeakRHS_contDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    (P₀ : CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (hF_support : tsupport F.toFun ⊆ (chartAt H α).source) :
    ContDiff ℝ ∞
      (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) := by
  classical
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  set CT : Set EuclN := toEuclidean '' ((extChartAt I α) '' tsupport T.toFun)
    with hCT_def
  set CF : Set EuclN := toEuclidean '' ((extChartAt I α) '' tsupport F.toFun)
    with hCF_def
  have hCT_compact : IsCompact CT :=
    image_tsupport_isCompact (I := I) (M := M) g r s T α hT_support
  have hCF_compact : IsCompact CF :=
    image_tsupport_isCompact (I := I) (M := M) g r s F α hF_support
  have hCT_target : CT ⊆ chartTargetEuclid (I := I) (M := M) α :=
    image_tsupport_subset_target (I := I) (M := M) g r s T α hT_support
  have hCF_target : CF ⊆ chartTargetEuclid (I := I) (M := M) α :=
    image_tsupport_subset_target (I := I) (M := M) g r s F α hF_support
  have hK'_compact : IsCompact (CT ∪ CF) := hCT_compact.union hCF_compact
  have hK'_target : CT ∪ CF ⊆ chartTargetEuclid (I := I) (M := M) α :=
    Set.union_subset hCT_target hCF_target
  have hdensity : ContDiffOn ℝ ∞ (densityOnEuclid (I := I) g α)
      (chartTargetEuclid (I := I) (M := M) α) :=
    densityOnEuclid_contDiffOn (I := I) g α
  have hbody : ContDiffOn ℝ ∞
      (fun y : EuclN =>
        densityOnEuclid (I := I) g α y *
            sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y -
          densityOnEuclid (I := I) g α y *
            covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y -
          densityOnEuclid (I := I) g α y *
            covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y +
          ∑ l : Fin (Module.finrank ℝ E),
            euclidPartial (E := E) l
              (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
    have hgrad : ∀ l : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞
          (euclidPartial (E := E) l
            (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l))
          (chartTargetEuclid (I := I) (M := M) α) := by
      intro l
      refine euclidPartial_contDiffOn_target (I := I) (M := M) α l ?_
      exact hdensity.mul (covLowerOrderRotationGradCoeff_contDiffOn
        (I := I) (M := M) g r s T α P₀ l)
    refine (((hdensity.mul (sourcePairingCoeff_contDiffOn
      (I := I) (M := M) g r s F α P₀)).sub
      (hdensity.mul (covPrincipalRotationCoeff_contDiffOn
        (I := I) (M := M) g r s T α P₀))).sub
      (hdensity.mul (covLowerOrderRotationValueCoeff_contDiffOn
        (I := I) (M := M) g r s T α P₀))).add ?_
    exact ContDiffOn.sum (fun l _ => hgrad l)
  have hcontDiffOn : ContDiffOn ℝ ∞
      (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
    refine hbody.congr (fun y hy => ?_)
    exact (tensorComponentWeakRHS_apply_of_mem (I := I) (M := M)
      g r s T F α P₀ hy)
  have hzero : ∀ y, y ∉ CT ∪ CF →
      tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀ y = 0 := by
    intro y hy
    have hyCT : y ∉ CT := fun h => hy (Or.inl h)
    have hyCF : y ∉ CF := fun h => hy (Or.inr h)
    by_cases hyT : y ∈ chartTargetEuclid (I := I) (M := M) α
    · rw [tensorComponentWeakRHS_apply_of_mem (I := I) (M := M)
        g r s T F α P₀ hyT]
      have hS0 : sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y = 0 := by
        rw [sourcePairingCoeff_def]
        refine Finset.sum_eq_zero (fun Q _ => ?_)
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun P _ => ?_))
        rw [tensorComponentEuclid_eq_zero_off_image (I := I) (M := M)
          g r s F α P (by rw [← hCF_def]; exact hyCF), mul_zero]
      have hpush_zero : ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
          ∀ z, z ∉ CT →
            chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx) z = 0 := by
        intro Idx Jdx z hz
        by_cases hzT : z ∈ chartTargetEuclid (I := I) (M := M) α
        · refine chartPushedRaw_eq_zero_off_image_tsupport (I := I) (M := M)
            (u := tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx)
            α hzT (fun hmem => hz ?_)
          have hsub := tensorChartComponentRaw_tsupport_subset (I := I) (M := M)
            g r s T α Idx Jdx
          rw [hCT_def]
          exact (Set.image_mono (Set.image_mono hsub)) hmem
        · exact chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hzT
      have hClosedCT : IsClosed CT := hCT_compact.isClosed
      have hdkT_zero : ∀ (k : Fin (Module.finrank ℝ E))
          (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
          euclidPartial (E := E) k
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx)) y = 0 :=
        fun k Idx Jdx => euclidPartial_eq_zero_off_closed (E := E) hClosedCT
          (hpush_zero Idx Jdx) k hyCT
      have hloT_zero : ∀ (k : Fin (Module.finrank ℝ E))
          (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
          covDerivLowerOrderTerm (I := I) (M := M) g r s T α k Idx Jdx y = 0 := by
        intro k Idx Jdx
        rw [covDerivLowerOrderTerm_def]
        refine Finset.sum_eq_zero (fun p _ => ?_)
        have hraw0 : tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) = 0 := by
          have := hpush_zero p.1 p.2 y hyCT
          by_cases hyT' : y ∈ chartTargetEuclid (I := I) (M := M) α
          · rwa [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hyT'] at this
          · exact absurd hyT hyT'
        rw [hraw0, mul_zero]
      have hP0 : covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y = 0 := by
        rw [covPrincipalRotationCoeff_def]
        refine Finset.sum_eq_zero (fun P _ => ?_)
        refine Finset.sum_eq_zero (fun Q _ => ?_)
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun k _ => ?_))
        refine Finset.sum_eq_zero (fun l _ => ?_)
        rw [hdkT_zero k P.1 P.2]; ring
      have hV0 : covLowerOrderRotationValueCoeff (I := I) (M := M)
          g r s T α P₀ y = 0 := by
        rw [covLowerOrderRotationValueCoeff_def]
        refine Finset.sum_eq_zero (fun P _ => ?_)
        refine Finset.sum_eq_zero (fun Q _ => ?_)
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun k _ => ?_))
        refine Finset.sum_eq_zero (fun l _ => ?_)
        rw [hdkT_zero k P.1 P.2, hloT_zero k P.1 P.2]; ring
      have hGrad0 : ∀ l : Fin (Module.finrank ℝ E),
          euclidPartial (E := E) l
            (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y = 0 := by
        intro l
        have hUopen : IsOpen
            (chartTargetEuclid (I := I) (M := M) α \ CT) :=
          hopen.sdiff hClosedCT
        have hyU : y ∈ chartTargetEuclid (I := I) (M := M) α \ CT :=
          ⟨hyT, hyCT⟩
        refine euclidPartial_eq_zero_of_open_zero (E := E) hUopen hyU
          (fun z hz => ?_) l
        unfold weightedGradCoeff
        refine mul_eq_zero_of_right _ ?_
        rw [covLowerOrderRotationGradCoeff_def]
        refine Finset.sum_eq_zero (fun P _ => ?_)
        refine Finset.sum_eq_zero (fun Q _ => ?_)
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun k _ => ?_))
        have hloT_z : covDerivLowerOrderTerm (I := I) (M := M)
            g r s T α k P.1 P.2 z = 0 := by
          rw [covDerivLowerOrderTerm_def]
          refine Finset.sum_eq_zero (fun p _ => ?_)
          have hraw0 : tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) = 0 := by
            have hpz := hpush_zero p.1 p.2 z hz.2
            rwa [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hz.1] at hpz
          rw [hraw0, mul_zero]
        rw [hloT_z]; ring
      rw [hS0, hP0, hV0]
      simp only [mul_zero, sub_zero, zero_add]
      exact Finset.sum_eq_zero (fun l _ => hGrad0 l)
    · exact tensorComponentWeakRHS_apply_of_notMem (I := I) (M := M)
        g r s T F α P₀ hyT
  exact contDiff_of_contDiffOn_zero_off_closed_local (E := E) hopen
    hK'_compact.isClosed hK'_target hcontDiffOn hzero

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/WeakSolution/WeakSolutionGlobal.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/WeakSolution/WeakSolutionHeadline.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity


open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.ChartMeasureEquiv
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
local notation "chartHaar" =>
  MeasureTheory.Measure.map (toEuclidean : E → EuclN) (modelHaar (E := E))

def euclTestLift (α : M) (φ : EuclN → ℝ) : Set M :=
  (extChartAt I α).symm '' ((toEuclidean (E := E)).symm '' tsupport φ)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma euclTestLift_isCompact (α : M)
    {φ : EuclN → ℝ} (hφ_cs : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    IsCompact (euclTestLift (I := I) (M := M) α φ) := by
  classical
  have h1 : IsCompact ((toEuclidean (E := E)).symm '' tsupport φ) :=
    (hφ_cs : IsCompact (tsupport φ)).image (toEuclidean (E := E)).symm.continuous
  have hmaps : ((toEuclidean (E := E)).symm '' tsupport φ) ⊆ (extChartAt I α).target := by
    intro z hz
    rcases hz with ⟨y, hy_support, hy_eq⟩
    have hy_in : y ∈ chartTargetEuclid (I := I) (M := M) α := hφ_support hy_support
    rw [← hy_eq]
    have hy' : y ∈ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I α).target := by
      rw [← chartTargetEuclid_eq_preimage_symm (I := I) (M := M)]; exact hy_in
    exact hy'
  have hcontOn : ContinuousOn (extChartAt I α).symm
      ((toEuclidean (E := E)).symm '' tsupport φ) :=
    (continuousOn_extChartAt_symm (I := I) α).mono hmaps
  exact h1.image_of_continuousOn hcontOn

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma euclTestLift_subset_source (α : M) (φ : EuclN → ℝ)
    (hφ_support : tsupport φ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    euclTestLift (I := I) (M := M) α φ ⊆ (chartAt H α).source := by
  intro x hx
  rcases hx with ⟨z, hz_im, hz_eq⟩
  rcases hz_im with ⟨y, hy_support, hy_eq⟩
  have hy_in : y ∈ chartTargetEuclid (I := I) (M := M) α := hφ_support hy_support
  have hz_target : z ∈ (extChartAt I α).target := by
    rw [← hy_eq]
    have hy' : y ∈ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I α).target := by
      rw [← chartTargetEuclid_eq_preimage_symm (I := I) (M := M)]; exact hy_in
    exact hy'
  have hx_in_source : x ∈ (extChartAt I α).source := by
    rw [← hz_eq]; exact (extChartAt I α).map_target hz_target
  rwa [extChartAt_source_eq_chartAt_source (I := I)] at hx_in_source

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma chartTestPullback_support_subset (α : M) (φ : EuclN → ℝ) :
    Function.support (chartTestPullback (I := I) (M := M) α φ) ⊆
      euclTestLift (I := I) (M := M) α φ := by
  intro x hx
  rw [Function.mem_support] at hx
  by_cases hx_source : x ∈ (chartAt H α).source
  · rw [chartTestPullback_apply_of_mem (I := I) α φ hx_source] at hx
    have hφ_support : (toEuclidean (E := E)) ((extChartAt I α) x) ∈ tsupport φ :=
      subset_tsupport _ hx
    refine ⟨(extChartAt I α) x, ⟨(toEuclidean (E := E)) ((extChartAt I α) x),
      hφ_support, (toEuclidean (E := E)).symm_apply_apply _⟩, ?_⟩
    have hx_source' : x ∈ (extChartAt I α).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx_source
    exact (extChartAt I α).left_inv hx_source'
  · rw [chartTestPullback_apply_of_notMem (I := I) α φ hx_source] at hx
    exact (hx rfl).elim

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [SigmaCompactSpace M] in
lemma chartTestPullback_tsupport_subset_source (α : M)
    {φ : EuclN → ℝ} (hφ_cs : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    tsupport (chartTestPullback (I := I) (M := M) α φ) ⊆ (chartAt H α).source :=
  (closure_minimal (chartTestPullback_support_subset (I := I) (M := M) α φ)
    (euclTestLift_isCompact (I := I) (M := M) α hφ_cs hφ_support).isClosed).trans
    (euclTestLift_subset_source (I := I) (M := M) α φ hφ_support)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma chartTestPullback_contMDiffOn (α : M)
    {φ : EuclN → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (chartTestPullback (I := I) (M := M) α φ)
      (chartAt H α).source := by
  have h_ext : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α : M → E)
      (chartAt H α).source := contMDiffOn_extChartAt
  have h_toE_M : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclN) ∞ (toEuclidean (E := E))
      Set.univ :=
    ((contMDiff_iff_contDiff (n := (⊤ : ℕ∞))).mpr
      (toEuclidean (E := E)).contDiff).contMDiffOn
  have h_psi_M : ContMDiffOn 𝓘(ℝ, EuclN) 𝓘(ℝ, ℝ) ∞ φ Set.univ :=
    ((contMDiff_iff_contDiff (n := (⊤ : ℕ∞))).mpr hφ).contMDiffOn
  have h1 : ContMDiffOn I 𝓘(ℝ, EuclN) ∞
      (fun x : M => (toEuclidean (E := E)) ((extChartAt I α) x))
      (chartAt H α).source :=
    h_toE_M.comp h_ext (Set.mapsTo_univ _ _)
  have hcompose : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M => φ ((toEuclidean (E := E)) ((extChartAt I α) x)))
      (chartAt H α).source :=
    h_psi_M.comp h1 (Set.mapsTo_univ _ _)
  refine hcompose.congr (fun x hx => ?_)
  exact chartTestPullback_apply_of_mem (I := I) α φ hx

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [SigmaCompactSpace M] in
theorem chartTestPullback_contMDiff (α : M)
    {φ : EuclN → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_cs : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (chartTestPullback (I := I) (M := M) α φ) := by
  refine contMDiff_of_tsupport fun x hx => ?_
  have hx_source : x ∈ (chartAt H α).source :=
    chartTestPullback_tsupport_subset_source
      (I := I) (M := M) α hφ_cs hφ_support hx
  exact (chartTestPullback_contMDiffOn
    (I := I) (M := M) α hφ x hx_source).contMDiffAt
      ((chartAt H α).open_source.mem_nhds hx_source)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
lemma contDiff_of_contDiffOn_chartTarget_zero_off
    (α : M) {P : EuclN → ℝ} {C : Set EuclN}
    (hC : IsClosed C) (hC_target : C ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hP : ContDiffOn ℝ ∞ P (chartTargetEuclid (I := I) (M := M) α))
    (hzero : ∀ y, y ∉ C → P y = 0) :
    ContDiff ℝ ∞ P := by
  apply hP.contDiff_of_tsupport_subset
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α)
  exact (closure_minimal (fun y hy => by
    by_contra hyC
    exact hy (hzero y hyC)) hC).trans hC_target

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
lemma contDiff_mul_chartTest
    (α : M) {h φ : EuclN → ℝ}
    (hh : ContDiffOn ℝ ∞ h (chartTargetEuclid (I := I) (M := M) α))
    (hφ : ContDiff ℝ ∞ φ)
    (hφ_support : tsupport φ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContDiff ℝ ∞ (fun y => h y * φ y) := by
  refine contDiff_of_contDiffOn_chartTarget_zero_off (I := I) (M := M) α
    (isClosed_tsupport φ) hφ_support (hh.mul hφ.contDiffOn) ?_
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
lemma hasCompactSupport_mul_chartTest
    {h φ : EuclN → ℝ} (hφ_cs : HasCompactSupport φ) :
    HasCompactSupport (fun y => h y * φ y) :=
  hφ_cs.mul_left

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
lemma euclidPartial_contDiffOn_chartTarget
    (α : M) (l : Fin (Module.finrank ℝ E))
    {u : EuclN → ℝ}
    (hu : ContDiffOn ℝ ∞ u (chartTargetEuclid (I := I) (M := M) α)) :
    ContDiffOn ℝ ∞ (euclidPartial (E := E) l u)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have hfderiv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z)
      (chartTargetEuclid (I := I) (M := M) α) := by
    have hsucc : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) u
        (chartTargetEuclid (I := I) (M := M) α) := by
      rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from rfl]; exact hu
    have hfw : ContDiffOn ℝ ∞ (fderivWithin ℝ u
        (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
      ((contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn).mp hsucc).2.2
    refine hfw.congr (fun z hz => ?_)
    exact (fderivWithin_of_isOpen (f := u) (𝕜 := ℝ) hopen hz).symm
  have hcomp : ContDiffOn ℝ ∞
      ((fun L : EuclN →L[ℝ] ℝ => L (EuclideanSpace.single l 1)) ∘
        (fun z => fderiv ℝ u z))
      (chartTargetEuclid (I := I) (M := M) α) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single l 1)).contDiff.comp_contDiffOn hfderiv
  refine hcomp.congr (fun z _ => ?_)
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
lemma integrable_of_contDiff_hasCompactSupport
    {P : EuclN → ℝ} (hP : ContDiff ℝ ∞ P) (hP_cs : HasCompactSupport P) :
    Integrable P (volume : Measure EuclN) :=
  hP.continuous.integrable_of_hasCompactSupport hP_cs

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
lemma chartPushedRaw_chartTestPullback_eqOn (α : M) (φ : EuclN → ℝ) :
    Set.EqOn (chartPushedRaw I α (chartTestPullback (I := I) (M := M) α φ)) φ
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
  have hb_chart : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
      (chartAt H α).source :=
    symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  rw [chartTestPullback_apply_of_mem (I := I) α φ hb_chart]
  have hb_eq : (toEuclidean (E := E))
      ((extChartAt I α)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) = y := by
    have hy' : y ∈ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I α).target := by
      rw [← chartTargetEuclid_eq_preimage_symm (I := I) (M := M)]; exact hy
    rw [(extChartAt I α).right_inv hy', ContinuousLinearEquiv.apply_symm_apply]
  rw [hb_eq]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
lemma euclidPartial_chartPushedRaw_chartTestPullback_eqOn
    (α : M) (φ : EuclN → ℝ) (l : Fin (Module.finrank ℝ E)) :
    Set.EqOn
      (euclidPartial (E := E) l
        (chartPushedRaw I α (chartTestPullback (I := I) (M := M) α φ)))
      (euclidPartial (E := E) l φ)
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  rw [euclidPartial_def, euclidPartial_def,
    Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (x := y)
      (Filter.eventuallyEq_of_mem (hopen.mem_nhds hy)
        (chartPushedRaw_chartTestPullback_eqOn (I := I) (M := M) α φ))]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma euclidPartial_eq_zero_of_notMem_tsupport
    {u : EuclN → ℝ} (l : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∉ tsupport u) :
    euclidPartial (E := E) l u y = 0 := by
  classical
  have hopen_c : IsOpen (tsupport u)ᶜ := (isClosed_tsupport u).isOpen_compl
  have hu_evt : u =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
    Filter.eventually_of_mem (hopen_c.mem_nhds hy)
      (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  rw [euclidPartial_def, Filter.EventuallyEq.fderiv_eq hu_evt,
    fderiv_const_apply, zero_apply]

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
lemma density_scalarPrincipal_eq_principalIntegrand
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    {u : EuclN → ℝ} (hu_K : tsupport u ⊆ K) (φ : EuclN → ℝ)
    {y : EuclN} :
    densityOnEuclid (I := I) g α y *
        (∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramEuclid (I := I) g α k l y *
                euclidPartial (E := E) k u y *
              euclidPartial (E := E) l φ y) =
      (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
        u φ y := by
  classical
  by_cases hyu : y ∈ tsupport u
  · exact weightedInvGram_principalIntegrand_eq (I := I) (M := M) g α hK
      hK_target u φ (hu_K hyu)
  · have hLHS_zero :
        densityOnEuclid (I := I) g α y *
          (∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramEuclid (I := I) g α k l y *
                  euclidPartial (E := E) k u y *
                euclidPartial (E := E) l φ y) = 0 := by
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun k _ => ?_))
      refine Finset.sum_eq_zero (fun l _ => ?_)
      rw [euclidPartial_eq_zero_of_notMem_tsupport (E := E) k hyu]; ring
    rw [hLHS_zero]
    rw [SmoothEllipticBilinearForm.principalIntegrand]
    refine (Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))).symm
    have := euclidPartial_eq_zero_of_notMem_tsupport (E := E) i hyu
    rw [euclidPartial_def] at this
    rw [this]; ring

omit [CompleteSpace E] in
theorem tensorComponent_chartBilinIdentity
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (P₀ : CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (hT_K : tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆ K)
    (hweak : ∀ v : SmoothCcTensor g r s,
      ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        tensorL2Inner (I := I) (M := M) g r s F.toFun v.toFun)
    {φ : EuclN → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cs : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).bilin
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ =
      ∫ y, tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀ y
        * φ y := by
  classical
  have hcTE_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have hcTE_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    hcTE_open.measurableSet
  have hφ' : ContDiff ℝ ∞ φ := hφ
  have hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (chartTestPullback (I := I) (M := M) α φ)
      (chartAt H α).source :=
    chartTestPullback_contMDiffOn (I := I) (M := M) α hφ
  have hχt : tsupport (chartTestPullback (I := I) (M := M) α φ) ⊆
      (chartAt H α).source :=
    chartTestPullback_tsupport_subset_source (I := I) (M := M) α hφ_cs hφ_support
  have hdensity : ContDiffOn ℝ ∞ (densityOnEuclid (I := I) g α)
      (chartTargetEuclid (I := I) (M := M) α) :=
    densityOnEuclid_contDiffOn (I := I) g α
  have hbump_eqOn : Set.EqOn
      (chartPushedRaw I α (chartTestPullback (I := I) (M := M) α φ)) φ
      (chartTargetEuclid (I := I) (M := M) α) :=
    chartPushedRaw_chartTestPullback_eqOn (I := I) (M := M) α φ
  have hbump_partial_eqOn : ∀ l : Fin (Module.finrank ℝ E),
      Set.EqOn (euclidPartial (E := E) l
          (chartPushedRaw I α (chartTestPullback (I := I) (M := M) α φ)))
        (euclidPartial (E := E) l φ)
        (chartTargetEuclid (I := I) (M := M) α) := fun l =>
    euclidPartial_chartPushedRaw_chartTestPullback_eqOn (I := I) (M := M) α φ l
  have hdφ : ∀ l : Fin (Module.finrank ℝ E),
      ContDiff ℝ ∞ (euclidPartial (E := E) l φ) := by
    intro l
    rw [show euclidPartial (E := E) l φ =
        (fun L : EuclN →L[ℝ] ℝ => L (EuclideanSpace.single l 1)) ∘
          (fun z => fderiv ℝ φ z) from by funext z; rfl]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)).contDiff.comp
      (hφ'.fderiv_right (m := ∞) (by rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from rfl]))
  have hcs_dφ : ∀ l : Fin (Module.finrank ℝ E),
      HasCompactSupport (euclidPartial (E := E) l φ) := by
    intro l
    refine HasCompactSupport.of_support_subset_isCompact (K := tsupport φ)
      hφ_cs ?_
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyφ
    exact hy (euclidPartial_eq_zero_of_notMem_tsupport (E := E) l hyφ)
  have hdφ_support : ∀ l : Fin (Module.finrank ℝ E),
      tsupport (euclidPartial (E := E) l φ) ⊆
        chartTargetEuclid (I := I) (M := M) α := by
    intro l
    refine (closure_minimal ?_ (isClosed_tsupport φ)).trans hφ_support
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hz'
    exact hz (euclidPartial_eq_zero_of_notMem_tsupport (E := E) l hz')
  have hφ_partial_zero : ∀ l : Fin (Module.finrank ℝ E), ∀ y, y ∉ tsupport φ →
      euclidPartial (E := E) l φ y = 0 := fun l y hy =>
    euclidPartial_eq_zero_of_notMem_tsupport (E := E) l hy
  have hu_partial_zero : ∀ k : Fin (Module.finrank ℝ E), ∀ y,
      y ∉ tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) →
      euclidPartial (E := E) k
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) y = 0 :=
    fun k y hy => euclidPartial_eq_zero_of_notMem_tsupport (E := E) k hy
  have hP_source : ContDiff ℝ ∞
      (fun y => densityOnEuclid (I := I) g α y *
        sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y * φ y) :=
    contDiff_mul_chartTest (I := I) (M := M) α
      (hdensity.mul (sourcePairingCoeff_contDiffOn (I := I) (M := M)
        g r s F α P₀)) hφ' hφ_support
  have hP_prc : ContDiff ℝ ∞
      (fun y => densityOnEuclid (I := I) g α y *
        covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y) :=
    contDiff_mul_chartTest (I := I) (M := M) α
      (hdensity.mul (covPrincipalRotationCoeff_contDiffOn (I := I) (M := M)
        g r s T α P₀)) hφ' hφ_support
  have hP_lov : ContDiff ℝ ∞
      (fun y => densityOnEuclid (I := I) g α y *
        covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y *
          φ y) :=
    contDiff_mul_chartTest (I := I) (M := M) α
      (hdensity.mul (covLowerOrderRotationValueCoeff_contDiffOn (I := I) (M := M)
        g r s T α P₀)) hφ' hφ_support
  have hP_grad : ∀ l : Fin (Module.finrank ℝ E), ContDiff ℝ ∞
      (fun y => weightedGradCoeff (I := I) (M := M) g r s T α P₀ l y *
        euclidPartial (E := E) l φ y) := fun l =>
    contDiff_mul_chartTest (I := I) (M := M) α
      (weightedGradCoeff_contDiffOn (I := I) (M := M) g r s T α P₀ l) (hdφ l)
      (hdφ_support l)
  have hP_ibp : ∀ l : Fin (Module.finrank ℝ E), ContDiff ℝ ∞
      (fun y => euclidPartial (E := E) l
          (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y * φ y) :=
    fun l => contDiff_mul_chartTest (I := I) (M := M) α
      (euclidPartial_contDiffOn_chartTarget (I := I) (M := M) α l
        (weightedGradCoeff_contDiffOn (I := I) (M := M) g r s T α P₀ l)) hφ'
      hφ_support
  have hP_principal : ContDiff ℝ ∞
      ((tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ) := by
    have hu_cd : ContDiff ℝ ∞
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) :=
      tensorComponentEuclid_contDiff (I := I) (M := M) g r s T α P₀ hT_support
    have hbody : ContDiff ℝ ∞
        (fun x => ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).a x i j *
              ((fderiv ℝ (tensorComponentEuclid (I := I) (M := M)
                g r s T α P₀) x) (EuclideanSpace.single i 1)) *
              ((fderiv ℝ φ x) (EuclideanSpace.single j 1))) :=
      ContDiff.sum (fun i _ => ContDiff.sum (fun j _ =>
        (((tensorPrincipalForm (I := I) (M := M) g α hK hK_target).contDiff_a
          i j).mul ((hu_cd.fderiv_right (m := ∞)
          (by rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from rfl])).clm_apply
          contDiff_const)).mul ((hφ'.fderiv_right (m := ∞)
          (by rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from rfl])).clm_apply
          contDiff_const)))
    exact hbody
  have hcs_mul : ∀ h : EuclN → ℝ,
      HasCompactSupport (fun y => h y * φ y) := fun h =>
    hasCompactSupport_mul_chartTest (E := E) hφ_cs
  have hcs_principal : HasCompactSupport
      ((tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (K := tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀))
      (IsCompact.of_isClosed_subset hK (isClosed_tsupport _) hT_K) ?_
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyu
    apply hy
    rw [SmoothEllipticBilinearForm.principalIntegrand]
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
    have := hu_partial_zero i y hyu
    rw [euclidPartial_def] at this
    rw [this]; ring
  have hint_principal : Integrable
      ((tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ)
      (volume : Measure EuclN) :=
    integrable_of_contDiff_hasCompactSupport (E := E) hP_principal hcs_principal
  have hint_source : Integrable
      (fun y => densityOnEuclid (I := I) g α y *
        sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y * φ y)
      (volume : Measure EuclN) := by
    have heq : (fun y => densityOnEuclid (I := I) g α y *
        sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y * φ y) =
      (fun y => (densityOnEuclid (I := I) g α y *
        sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y) * φ y) := by
      funext y; ring
    exact integrable_of_contDiff_hasCompactSupport (E := E) hP_source
      (heq ▸ hcs_mul _)
  have hint_prc : Integrable
      (fun y => densityOnEuclid (I := I) g α y *
        covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y)
      (volume : Measure EuclN) := by
    have heq : (fun y => densityOnEuclid (I := I) g α y *
        covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y) =
      (fun y => (densityOnEuclid (I := I) g α y *
        covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y) * φ y) := by
      funext y; ring
    exact integrable_of_contDiff_hasCompactSupport (E := E) hP_prc
      (heq ▸ hcs_mul _)
  have hint_lov : Integrable
      (fun y => densityOnEuclid (I := I) g α y *
        covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y * φ y)
      (volume : Measure EuclN) := by
    have heq : (fun y => densityOnEuclid (I := I) g α y *
        covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y * φ y) =
      (fun y => (densityOnEuclid (I := I) g α y *
        covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y) *
          φ y) := by
      funext y; ring
    exact integrable_of_contDiff_hasCompactSupport (E := E) hP_lov
      (heq ▸ hcs_mul _)
  have hint_grad : ∀ l : Fin (Module.finrank ℝ E), Integrable
      (fun y => weightedGradCoeff (I := I) (M := M) g r s T α P₀ l y *
        euclidPartial (E := E) l φ y) (volume : Measure EuclN) := fun l =>
    integrable_of_contDiff_hasCompactSupport (E := E) (hP_grad l)
      (hasCompactSupport_mul_chartTest (E := E) (hcs_dφ l))
  have hint_ibp : ∀ l : Fin (Module.finrank ℝ E), Integrable
      (fun y => euclidPartial (E := E) l
          (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y * φ y)
      (volume : Measure EuclN) := fun l =>
    integrable_of_contDiff_hasCompactSupport (E := E) (hP_ibp l) (hcs_mul _)
  have hsetInt_to_int : ∀ X : EuclN → ℝ,
      (∀ y, y ∉ chartTargetEuclid (I := I) (M := M) α → X y = 0) →
      ∫ y in chartTargetEuclid (I := I) (M := M) α, X y ∂chartHaar =
        ∫ y, X y ∂(volume : Measure EuclN) := by
    intro X hX_zero
    rw [DifferentialGeometry.Integral.Measure.map_toEuclidean_modelHaar_eq_volume
      (E := E)]
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hX_zero
  have hweak_v := hweak (rotatedTestSection (I := I) (M := M) g r s α P₀
    (chartTestPullback (I := I) (M := M) α φ) hχs hχt)
  rw [tensorCovDerivPointwiseInner_integral_chart_pull (I := I) (M := M)
      g r s T _ α hT_support,
    tensorL2Inner_rotatedTestSection_chart_pull (I := I) (M := M) g r s F α P₀
      hχs hχt] at hweak_v
  have hLHS_integrand : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      densityOnEuclid (I := I) g α y *
          (covPrincipalIntegrand (I := I) (M := M) g r s T
              (rotatedTestSection (I := I) (M := M) g r s α P₀
                (chartTestPullback (I := I) (M := M) α φ) hχs hχt) α y +
            covLowerOrderIntegrand (I := I) (M := M) g r s T
              (rotatedTestSection (I := I) (M := M) g r s α P₀
                (chartTestPullback (I := I) (M := M) α φ) hχs hχt) α y) =
        (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
            (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ y +
          (densityOnEuclid (I := I) g α y *
            covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y +
          (densityOnEuclid (I := I) g α y *
            covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y *
              φ y +
          ∑ l : Fin (Module.finrank ℝ E),
            densityOnEuclid (I := I) g α y *
              covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
                euclidPartial (E := E) l φ y)) := by
    intro y hy
    have hPI : (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
          (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ y =
        densityOnEuclid (I := I) g α y *
          (∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramEuclid (I := I) g α k l y *
                  euclidPartial (E := E) k
                    (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) y *
                euclidPartial (E := E) l φ y) :=
      (density_scalarPrincipal_eq_principalIntegrand (I := I) (M := M) g α hK
        hK_target hT_K φ).symm
    have hscalar : ∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramEuclid (I := I) g α k l y *
                euclidPartial (E := E) k
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M)
                      g r s T α P₀.1 P₀.2)) y *
              euclidPartial (E := E) l
                (chartPushedRaw I α (chartTestPullback (I := I) (M := M) α φ))
                y =
        ∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramEuclid (I := I) g α k l y *
                euclidPartial (E := E) k
                  (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) y *
              euclidPartial (E := E) l φ y := by
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
      rw [show chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T α P₀.1 P₀.2) =
          tensorComponentEuclid (I := I) (M := M) g r s T α P₀ from
        (tensorComponentEuclid_def (I := I) (M := M) g r s T α P₀).symm,
        hbump_partial_eqOn l hy]
    have hgrad : ∑ l : Fin (Module.finrank ℝ E),
          covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
            euclidPartial (E := E) l
              (chartPushedRaw I α (chartTestPullback (I := I) (M := M) α φ)) y =
        ∑ l : Fin (Module.finrank ℝ E),
          covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
            euclidPartial (E := E) l φ y := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [hbump_partial_eqOn l hy]
    rw [covPrincipalIntegrand_rotated_collapse (I := I) (M := M) g r s T α P₀
        hχs hχt hy,
      covPrincipalRotationRemainder_eq_coeff_mul (I := I) (M := M) g r s T α P₀
        y,
      covLowerOrderIntegrand_rotated_collapse (I := I) (M := M) g r s T α P₀
        hχs hχt hy,
      hscalar, hgrad, hbump_eqOn hy, hPI]
    simp only [mul_add, Finset.mul_sum]
    ring_nf
  have hLHS_setInt :
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          (covPrincipalIntegrand (I := I) (M := M) g r s T
              (rotatedTestSection (I := I) (M := M) g r s α P₀
                (chartTestPullback (I := I) (M := M) α φ) hχs hχt) α y +
            covLowerOrderIntegrand (I := I) (M := M) g r s T
              (rotatedTestSection (I := I) (M := M) g r s α P₀
                (chartTestPullback (I := I) (M := M) α φ) hχs hχt) α y)
        ∂chartHaar =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        ((tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
            (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ y +
          (densityOnEuclid (I := I) g α y *
            covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y +
          (densityOnEuclid (I := I) g α y *
            covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y *
              φ y +
          ∑ l : Fin (Module.finrank ℝ E),
            densityOnEuclid (I := I) g α y *
              covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
                euclidPartial (E := E) l φ y))) ∂chartHaar :=
    MeasureTheory.setIntegral_congr_fun hcTE_meas hLHS_integrand
  have hsum_zero : ∀ y, y ∉ chartTargetEuclid (I := I) (M := M) α →
      (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
          (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ y +
        (densityOnEuclid (I := I) g α y *
          covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y +
        (densityOnEuclid (I := I) g α y *
          covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y *
            φ y +
        ∑ l : Fin (Module.finrank ℝ E),
          densityOnEuclid (I := I) g α y *
            covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
              euclidPartial (E := E) l φ y)) = 0 := by
    intro y hy
    have hyφ : y ∉ tsupport φ := fun h => hy (hφ_support h)
    have hyu : y ∉ tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) :=
      fun h => hy ((hT_K.trans hK_target) h)
    have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hyφ
    have hprinc0 :
        (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
          (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ y = 0 := by
      rw [SmoothEllipticBilinearForm.principalIntegrand]
      refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
      have := hu_partial_zero i y hyu
      rw [euclidPartial_def] at this
      rw [this]; ring
    rw [hprinc0, hφ0]
    simp only [mul_zero, zero_add]
    exact Finset.sum_eq_zero (fun l _ => by
      rw [hφ_partial_zero l y hyφ]; ring)
  have hLHS_volume :
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          (covPrincipalIntegrand (I := I) (M := M) g r s T
              (rotatedTestSection (I := I) (M := M) g r s α P₀
                (chartTestPullback (I := I) (M := M) α φ) hχs hχt) α y +
            covLowerOrderIntegrand (I := I) (M := M) g r s T
              (rotatedTestSection (I := I) (M := M) g r s α P₀
                (chartTestPullback (I := I) (M := M) α φ) hχs hχt) α y)
        ∂chartHaar =
      ∫ y, ((tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
          (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ y +
        (densityOnEuclid (I := I) g α y *
          covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y +
        (densityOnEuclid (I := I) g α y *
          covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y *
            φ y +
        ∑ l : Fin (Module.finrank ℝ E),
          densityOnEuclid (I := I) g α y *
            covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
              euclidPartial (E := E) l φ y))) ∂(volume : Measure EuclN) := by
    rw [hLHS_setInt]
    exact hsetInt_to_int _ hsum_zero
  have hRHS_volume :
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          chartPushedRaw I α (chartTestPullback (I := I) (M := M) α φ) y *
          sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y ∂chartHaar =
      ∫ y, densityOnEuclid (I := I) g α y *
        sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y * φ y
        ∂(volume : Measure EuclN) := by
    rw [MeasureTheory.setIntegral_congr_fun hcTE_meas (fun y hy => by
      rw [hbump_eqOn hy]; ring :
      ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
            chartPushedRaw I α (chartTestPullback (I := I) (M := M) α φ) y *
            sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y =
          densityOnEuclid (I := I) g α y *
            sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y * φ y)]
    refine hsetInt_to_int _ (fun y hy => ?_)
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hφ_support h))]; ring
  rw [hLHS_volume, hRHS_volume] at hweak_v
  have hint_gradsum : Integrable
      (fun y => ∑ l : Fin (Module.finrank ℝ E),
        densityOnEuclid (I := I) g α y *
          covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
            euclidPartial (E := E) l φ y) (volume : Measure EuclN) := by
    refine MeasureTheory.integrable_finsetSum _ (fun l _ => ?_)
    have heq : (fun y => densityOnEuclid (I := I) g α y *
        covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
          euclidPartial (E := E) l φ y) =
      (fun y => weightedGradCoeff (I := I) (M := M) g r s T α P₀ l y *
        euclidPartial (E := E) l φ y) := by
      funext y; rw [weightedGradCoeff_eq]
    rw [heq]; exact hint_grad l
  have hLHS_split :
      ∫ y, ((tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
          (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ y +
        (densityOnEuclid (I := I) g α y *
          covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y +
        (densityOnEuclid (I := I) g α y *
          covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y *
            φ y +
        ∑ l : Fin (Module.finrank ℝ E),
          densityOnEuclid (I := I) g α y *
            covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
              euclidPartial (E := E) l φ y))) ∂(volume : Measure EuclN) =
      (∫ y, (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
          (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ y
          ∂(volume : Measure EuclN)) +
      ((∫ y, densityOnEuclid (I := I) g α y *
          covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y
          ∂(volume : Measure EuclN)) +
      ((∫ y, densityOnEuclid (I := I) g α y *
          covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y * φ y
          ∂(volume : Measure EuclN)) +
      ∫ y, (∑ l : Fin (Module.finrank ℝ E),
        densityOnEuclid (I := I) g α y *
          covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
            euclidPartial (E := E) l φ y) ∂(volume : Measure EuclN))) := by
    rw [MeasureTheory.integral_add
        (f := (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
          (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ)
        (g := fun y => densityOnEuclid (I := I) g α y *
            covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y +
          (densityOnEuclid (I := I) g α y *
            covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y *
              φ y +
          ∑ l : Fin (Module.finrank ℝ E),
            densityOnEuclid (I := I) g α y *
              covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
                euclidPartial (E := E) l φ y))
        hint_principal (hint_prc.add (hint_lov.add hint_gradsum)),
      MeasureTheory.integral_add
        (f := fun y => densityOnEuclid (I := I) g α y *
          covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y)
        (g := fun y => densityOnEuclid (I := I) g α y *
            covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y *
              φ y +
          ∑ l : Fin (Module.finrank ℝ E),
            densityOnEuclid (I := I) g α y *
              covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
                euclidPartial (E := E) l φ y)
        hint_prc (hint_lov.add hint_gradsum),
      MeasureTheory.integral_add
        (f := fun y => densityOnEuclid (I := I) g α y *
          covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y * φ y)
        (g := fun y => ∑ l : Fin (Module.finrank ℝ E),
          densityOnEuclid (I := I) g α y *
            covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
              euclidPartial (E := E) l φ y)
        hint_lov hint_gradsum]
  rw [hLHS_split] at hweak_v
  have hgradsum_eq :
      ∫ y, (∑ l : Fin (Module.finrank ℝ E),
        densityOnEuclid (I := I) g α y *
          covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
            euclidPartial (E := E) l φ y) ∂(volume : Measure EuclN) =
      ∑ l : Fin (Module.finrank ℝ E),
        ∫ y, weightedGradCoeff (I := I) (M := M) g r s T α P₀ l y *
          euclidPartial (E := E) l φ y ∂(volume : Measure EuclN) := by
    rw [MeasureTheory.integral_finsetSum _ (fun l _ => by
      have heq : (fun y => densityOnEuclid (I := I) g α y *
          covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
            euclidPartial (E := E) l φ y) =
        (fun y => weightedGradCoeff (I := I) (M := M) g r s T α P₀ l y *
          euclidPartial (E := E) l φ y) := by funext y; rw [weightedGradCoeff_eq]
      rw [heq]; exact hint_grad l)]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro y; rw [weightedGradCoeff_eq]
  have hIBP : ∀ l : Fin (Module.finrank ℝ E),
      ∫ y, weightedGradCoeff (I := I) (M := M) g r s T α P₀ l y *
        euclidPartial (E := E) l φ y ∂(volume : Measure EuclN) =
      -∫ y, euclidPartial (E := E) l
          (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y * φ y
        ∂(volume : Measure EuclN) := by
    intro l
    have hL : ∫ y, weightedGradCoeff (I := I) (M := M) g r s T α P₀ l y *
        euclidPartial (E := E) l φ y ∂(volume : Measure EuclN) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        weightedGradCoeff (I := I) (M := M) g r s T α P₀ l y *
          euclidPartial (E := E) l φ y ∂chartHaar :=
      (hsetInt_to_int _ (fun y hy => by
        rw [hφ_partial_zero l y (fun h => hy (hφ_support h)), mul_zero])).symm
    have hR : ∫ y, euclidPartial (E := E) l
        (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y * φ y
        ∂(volume : Measure EuclN) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        euclidPartial (E := E) l
          (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y * φ y
        ∂chartHaar :=
      (hsetInt_to_int _ (fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hφ_support h)),
          mul_zero])).symm
    rw [hL, hR]
    exact chartTarget_integral_byParts (I := I) (M := M) α l
      (weightedGradCoeff_contDiffOn (I := I) (M := M) g r s T α P₀ l)
      hφ'.contDiffOn hφ_cs hφ_support
  rw [hgradsum_eq, Finset.sum_congr rfl (fun l (_ : l ∈ Finset.univ) => hIBP l),
    Finset.sum_neg_distrib] at hweak_v
  have hbilin_eq :
      (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).bilin
          (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ =
        ∫ y, (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
          (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ y
          ∂(volume : Measure EuclN) := by
    rw [SmoothEllipticBilinearForm.bilin, MeasureTheory.setIntegral_univ]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro y
    change (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ y +
        (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).c y *
          tensorComponentEuclid (I := I) (M := M) g r s T α P₀ y * φ y =
      (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ y
    rw [tensorPrincipalForm_c_apply (I := I) (M := M) g α hK hK_target y]
    ring
  have hint_ibpsum : Integrable
      (fun y => (∑ l : Fin (Module.finrank ℝ E),
        euclidPartial (E := E) l
          (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y) * φ y)
      (volume : Measure EuclN) := by
    have hcd : ContDiff ℝ ∞
        (fun y => (∑ l : Fin (Module.finrank ℝ E),
          euclidPartial (E := E) l
            (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y) * φ y) :=
      contDiff_mul_chartTest (I := I) (M := M) α
        (ContDiffOn.sum (fun l _ => euclidPartial_contDiffOn_chartTarget
          (I := I) (M := M) α l
          (weightedGradCoeff_contDiffOn (I := I) (M := M) g r s T α P₀ l)))
        hφ' hφ_support
    exact integrable_of_contDiff_hasCompactSupport (E := E) hcd (hcs_mul _)
  have hWeakRHS_volume :
      ∫ y, tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀ y
        * φ y ∂(volume : Measure EuclN) =
      (∫ y, densityOnEuclid (I := I) g α y *
          sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y * φ y
          ∂(volume : Measure EuclN)) -
        (∫ y, densityOnEuclid (I := I) g α y *
          covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y
          ∂(volume : Measure EuclN)) -
        (∫ y, densityOnEuclid (I := I) g α y *
          covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y * φ y
          ∂(volume : Measure EuclN)) +
        ∑ l : Fin (Module.finrank ℝ E),
          ∫ y, euclidPartial (E := E) l
            (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y * φ y
            ∂(volume : Measure EuclN) := by
    have hsetEq :
        ∫ y, tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀
            y * φ y ∂(volume : Measure EuclN) =
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          (densityOnEuclid (I := I) g α y *
              sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y * φ y -
            densityOnEuclid (I := I) g α y *
              covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y -
            densityOnEuclid (I := I) g α y *
              covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y *
                φ y +
            ∑ l : Fin (Module.finrank ℝ E),
              euclidPartial (E := E) l
                (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y * φ y)
          ∂(volume : Measure EuclN) := by
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := chartTargetEuclid (I := I) (M := M) α)
        (f := fun y => tensorComponentWeakRHS (I := I) (M := M)
          g r s T F α P₀ y * φ y)
        (fun y hy => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hφ_support h)),
            mul_zero])]
      refine MeasureTheory.setIntegral_congr_fun hcTE_meas (fun y hy => ?_)
      rw [tensorComponentWeakRHS_apply_of_mem (I := I) (M := M) g r s T F α P₀ hy]
      simp only [add_mul, sub_mul, Finset.sum_mul]
    rw [hsetEq,
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := chartTargetEuclid (I := I) (M := M) α)
        (f := fun y => densityOnEuclid (I := I) g α y *
            sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y * φ y -
          densityOnEuclid (I := I) g α y *
            covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y -
          densityOnEuclid (I := I) g α y *
            covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y *
              φ y +
          ∑ l : Fin (Module.finrank ℝ E),
            euclidPartial (E := E) l
              (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y * φ y)
        (fun y hy => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hφ_support h))]
          simp only [mul_zero, sub_zero, zero_add]
          exact Finset.sum_eq_zero (fun l _ => by ring))]
    have hint_ibpsum' : Integrable
        (fun y => ∑ l : Fin (Module.finrank ℝ E),
          euclidPartial (E := E) l
            (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y * φ y)
        (volume : Measure EuclN) :=
      MeasureTheory.integrable_finsetSum _ (fun l _ => hint_ibp l)
    rw [MeasureTheory.integral_add
        (f := fun y => densityOnEuclid (I := I) g α y *
            sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y * φ y -
          densityOnEuclid (I := I) g α y *
            covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y -
          densityOnEuclid (I := I) g α y *
            covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y *
              φ y)
        (g := fun y => ∑ l : Fin (Module.finrank ℝ E),
          euclidPartial (E := E) l
            (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y * φ y)
        ((hint_source.sub hint_prc).sub hint_lov) hint_ibpsum',
      MeasureTheory.integral_sub
        (f := fun y => densityOnEuclid (I := I) g α y *
            sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y * φ y -
          densityOnEuclid (I := I) g α y *
            covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y)
        (g := fun y => densityOnEuclid (I := I) g α y *
          covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y * φ y)
        (hint_source.sub hint_prc) hint_lov,
      MeasureTheory.integral_sub
        (f := fun y => densityOnEuclid (I := I) g α y *
          sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y * φ y)
        (g := fun y => densityOnEuclid (I := I) g α y *
          covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y * φ y)
        hint_source hint_prc,
      MeasureTheory.integral_finsetSum _ (fun l _ => hint_ibp l)]
  rw [hbilin_eq, hWeakRHS_volume]
  linarith [hweak_v]

omit [CompleteSpace E] in
theorem tensorComponentWeakRHS_tsupport_subset
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (P₀ : CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (hF_support : tsupport F.toFun ⊆ (chartAt H α).source)
    (hT_K : tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆ K)
    (hweak : ∀ v : SmoothCcTensor g r s,
      ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        tensorL2Inner (I := I) (M := M) g r s F.toFun v.toFun) :
    tsupport (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀)
      ⊆ tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) := by
  classical
  have hRHS_cont : Continuous
      (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) :=
    (tensorComponentWeakRHS_contDiff (I := I) (M := M) g r s T F α P₀
      hT_support hF_support).continuous
  set V : Set EuclN := chartTargetEuclid (I := I) (M := M) α \
    tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) with hV_def
  have hV_open : IsOpen V :=
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α).sdiff (isClosed_tsupport _)
  have hV_meas : MeasurableSet V := hV_open.measurableSet
  have hu_partial_zero : ∀ k : Fin (Module.finrank ℝ E), ∀ y,
      y ∉ tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) →
      euclidPartial (E := E) k
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) y = 0 :=
    fun k y hy => euclidPartial_eq_zero_of_notMem_tsupport (E := E) k hy
  have hzero_int : ∀ φ : EuclN → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ V →
      ∫ y, φ y • tensorComponentWeakRHS (I := I) (M := M)
        g r s T F α P₀ y ∂(volume : Measure EuclN) = 0 := by
    intro φ hφ hφ_cs hφ_support_V
    have hφ_support : tsupport φ ⊆ chartTargetEuclid (I := I) (M := M) α :=
      hφ_support_V.trans (Set.sdiff_subset)
    have hbilin := tensorComponent_chartBilinIdentity (I := I) (M := M)
      g r s T F α hK hK_target P₀ hT_support hT_K hweak hφ hφ_cs hφ_support
    have hbilin_zero :
        (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).bilin
          (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ = 0 := by
      rw [SmoothEllipticBilinearForm.bilin]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (fun y _ => ?_)
      rw [tensorPrincipalForm_c_apply (I := I) (M := M) g α hK hK_target y]
      have hprinc0 :
          (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
            (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ y = 0 := by
        rw [SmoothEllipticBilinearForm.principalIntegrand]
        refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
        by_cases hyφ : y ∈ tsupport φ
        · have hyu : y ∉ tsupport
              (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) :=
            (hφ_support_V hyφ).2
          have := hu_partial_zero i y hyu
          rw [euclidPartial_def] at this
          rw [this]; ring
        · have := euclidPartial_eq_zero_of_notMem_tsupport (E := E) j hyφ
          rw [euclidPartial_def] at this
          rw [this]; ring
      rw [hprinc0]; ring
    have hint0 : ∫ y, tensorComponentWeakRHS (I := I) (M := M)
        g r s T F α P₀ y * φ y ∂(volume : Measure EuclN) = 0 := by
      rw [← hbilin, hbilin_zero]
    rw [show (fun y => φ y • tensorComponentWeakRHS (I := I) (M := M)
          g r s T F α P₀ y) =
        (fun y => tensorComponentWeakRHS (I := I) (M := M)
          g r s T F α P₀ y * φ y) from by
      funext y; rw [smul_eq_mul, mul_comm]]
    exact hint0
  have hae : ∀ᵐ y ∂(volume : Measure EuclN), y ∈ V →
      tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀ y = 0 :=
    hV_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hRHS_cont.locallyIntegrable.locallyIntegrableOn V) hzero_int
  have hEqOn : Set.EqOn
      (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀)
      (fun _ => (0 : ℝ)) V :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq
      ((MeasureTheory.ae_restrict_iff' hV_meas).mpr hae) hV_open
      hRHS_cont.continuousOn continuousOn_const
  refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
  rw [Function.mem_support] at hy
  by_contra hyu
  by_cases hyT : y ∈ chartTargetEuclid (I := I) (M := M) α
  · exact hy (hEqOn ⟨hyT, hyu⟩)
  · exact hy (tensorComponentWeakRHS_apply_of_notMem (I := I) (M := M)
      g r s T F α P₀ hyT)

omit [CompleteSpace E] in
theorem tensorComponentWeakRHS_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (P₀ : CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (hF_support : tsupport F.toFun ⊆ (chartAt H α).source)
    (hT_K : tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆ K)
    (hweak : ∀ v : SmoothCcTensor g r s,
      ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        tensorL2Inner (I := I) (M := M) g r s F.toFun v.toFun) :
    HasCompactSupport
      (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) := by
  classical
  have hcomp_cs : HasCompactSupport
      (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) :=
    tensorComponentEuclid_hasCompactSupport (I := I) (M := M)
      g r s T α P₀ hT_support
  have hRHS_support : tsupport (tensorComponentWeakRHS (I := I) (M := M)
      g r s T F α P₀) ⊆
      tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) :=
    tensorComponentWeakRHS_tsupport_subset (I := I) (M := M) g r s T F α hK
      hK_target P₀ hT_support hF_support hT_K hweak
  exact HasCompactSupport.of_support_subset_isCompact hcomp_cs
    (subset_trans (subset_tsupport _) hRHS_support)

omit [CompleteSpace E] in
theorem tensorComponent_isSmoothWeakSolution
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (P₀ : CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (hF_support : tsupport F.toFun ⊆ (chartAt H α).source)
    (hT_K : tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ⊆ K)
    (hweak : ∀ v : SmoothCcTensor g r s,
      ∫ x, tensorCovDerivPointwiseInner (I := I) (M := M) g r s T v x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        tensorL2Inner (I := I) (M := M) g r s F.toFun v.toFun) :
    (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).IsSmoothWeakSolution
      (tensorComponentEuclid (I := I) (M := M) g r s T α P₀)
      (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) := by
  classical
  have hcTE_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have hu_partial_zero : ∀ k : Fin (Module.finrank ℝ E), ∀ y,
      y ∉ tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) →
      euclidPartial (E := E) k
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) y = 0 :=
    fun k y hy => euclidPartial_eq_zero_of_notMem_tsupport (E := E) k hy
  have hRHS_support : tsupport (tensorComponentWeakRHS (I := I) (M := M)
      g r s T F α P₀) ⊆
      tsupport (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) :=
    tensorComponentWeakRHS_tsupport_subset (I := I) (M := M) g r s T F α hK
      hK_target P₀ hT_support hF_support hT_K hweak
  obtain ⟨L, hL_compact, hKL, hL_target⟩ := exists_compact_between hK hcTE_open
    hK_target
  obtain ⟨ζ, hζ_one, hζ_zero, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, EuclN))
      (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hζ_cd : ContDiff ℝ ∞ (fun y => ζ y) :=
    (contMDiff_iff_contDiff (n := (⊤ : ℕ∞))).mp ζ.contMDiff
  have hζ_support : tsupport (fun y => ζ y) ⊆ L := by
    refine closure_minimal (fun y hy => ?_) hL_compact.isClosed
    rw [Function.mem_support] at hy
    by_contra hyL
    exact hy (hζ_zero y hyL)
  have hζ_cs : HasCompactSupport (fun y => ζ y) :=
    HasCompactSupport.of_support_subset_isCompact hL_compact
      (fun y hy => hζ_support (subset_tsupport _ hy))
  have hζ_one_on : ∀ y ∈ tsupport (tensorComponentEuclid (I := I) (M := M)
      g r s T α P₀), ζ y = 1 := by
    intro y hy
    exact (hζ_one.filter_mono (nhds_le_nhdsSet (hT_K hy))).self_of_nhds
  refine tensorComponent_isSmoothWeakSolution_of_chartIdentity (I := I) (M := M)
    g r s T α hK hK_target P₀ hT_support _ (fun φ hφ hφ_cs _ => ?_)
  have hφ' : ContDiff ℝ ∞ φ := hφ
  set ψ : EuclN → ℝ := fun y => ζ y * φ y with hψ_def
  have hψ_cd : ContDiff ℝ ∞ ψ := hζ_cd.mul hφ'
  have hψ_cs : HasCompactSupport ψ := hζ_cs.mul_right
  have hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α := by
    refine (closure_minimal ?_ hL_compact.isClosed).trans hL_target
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hyL
    exact hy (show ζ y * φ y = 0 by rw [hζ_zero y hyL, zero_mul])
  have hbilin_eq :
      (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).bilin
          (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ =
        (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).bilin
          (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ψ := by
    rw [SmoothEllipticBilinearForm.bilin, SmoothEllipticBilinearForm.bilin]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall
      (fun y => ?_))
    change (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ y +
        (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).c y *
          tensorComponentEuclid (I := I) (M := M) g r s T α P₀ y * φ y =
      (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
        (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ψ y +
        (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).c y *
          tensorComponentEuclid (I := I) (M := M) g r s T α P₀ y * ψ y
    rw [tensorPrincipalForm_c_apply (I := I) (M := M) g α hK hK_target y]
    have hprinc :
        (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
            (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) φ y =
          (tensorPrincipalForm (I := I) (M := M) g α hK hK_target).principalIntegrand
            (tensorComponentEuclid (I := I) (M := M) g r s T α P₀) ψ y := by
      by_cases hyu : y ∈ tsupport
          (tensorComponentEuclid (I := I) (M := M) g r s T α P₀)
      · have hψφ : ψ =ᶠ[nhds y] φ := by
          have hone : ∀ᶠ z in nhds y, ζ z = 1 :=
            hζ_one.filter_mono (nhds_le_nhdsSet (hT_K hyu))
          filter_upwards [hone] with z hz
          change ζ z * φ z = φ z
          rw [hz, one_mul]
        rw [SmoothEllipticBilinearForm.principalIntegrand,
          SmoothEllipticBilinearForm.principalIntegrand]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [Filter.EventuallyEq.fderiv_eq hψφ]
      · rw [SmoothEllipticBilinearForm.principalIntegrand,
          SmoothEllipticBilinearForm.principalIntegrand]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        have := hu_partial_zero i y hyu
        rw [euclidPartial_def] at this
        rw [this]; ring
    rw [hprinc]; ring
  have hRHS_eq :
      ∫ y, tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀ y
        * ψ y ∂(volume : Measure EuclN) =
      ∫ y, tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀ y
        * φ y ∂(volume : Measure EuclN) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall
      (fun y => ?_))
    change tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀ y *
        (ζ y * φ y) =
      tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀ y * φ y
    by_cases hyR : y ∈ tsupport (tensorComponentWeakRHS (I := I) (M := M)
        g r s T F α P₀)
    · rw [hζ_one_on y (hRHS_support hyR)]; ring
    · rw [image_eq_zero_of_notMem_tsupport hyR]; ring
  rw [MeasureTheory.setIntegral_univ, hbilin_eq,
    tensorComponent_chartBilinIdentity (I := I) (M := M) g r s T F α hK hK_target
      P₀ hT_support hT_K hweak hψ_cd hψ_cs hψ_support, hRHS_eq]

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/WeakSolution/WeakSolutionHeadline.lean ======
