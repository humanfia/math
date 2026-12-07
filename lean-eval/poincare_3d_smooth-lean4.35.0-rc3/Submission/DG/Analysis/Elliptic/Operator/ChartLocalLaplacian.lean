-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/Operator/ChartMeasureEquiv.lean, DifferentialGeometry/Analysis/Elliptic/Operator/ChartLocalLaplacian.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Submission.DG.Analysis.Elliptic.MetricExtension
import Submission.DG.Analysis.Integration.DivergenceTheorem.Global.Support
import Submission.DG.Analysis.Integration.Measure.Family.Basic
import Submission.DG.Analysis.Integration.Measure.Chart.Density
import Submission.DG.Analysis.Integration.Measure.Riemannian.Invariance
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Algebra.Support
import Submission.DG.Geometry.Operator.Gradient.Basic
import Submission.DG.Geometry.Operator.Laplacian.Basic
import Submission.DG.Analysis.Integration.DivergenceTheorem.Green.Identities

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Operator/ChartMeasureEquiv.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff ENNReal Matrix BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartMeasureEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget_of_hasCompactSupport
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y in (extChartAt I α).target,
        chartDensity g α ((extChartAt I α).symm y) *
          f ((extChartAt I α).symm y)
        ∂(modelHaar (E := E)) := by
  classical
  have hf_int := integrable_chartLocalMeasure_of_compactSupport_subset_chartSource
    (I := I) (M := M) g α hf_cont hf_cs hf_support
  have h_step1 :=
    (integrable_riemannianVolumeMeasure_and_integral_eq_chartLocalMeasure
      (I := I) (M := M) g α hf_int hf_cs hf_support).2
  rw [h_step1]
  exact integral_chartLocalMeasure (I := I) (M := M) g α f hf_cont.measurable

theorem integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y in (extChartAt I α).target,
        chartDensity g α ((extChartAt I α).symm y) *
          f ((extChartAt I α).symm y)
        ∂(modelHaar (E := E)) :=
  integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget_of_hasCompactSupport
    (I := I) (M := M) g α hf_cont (HasCompactSupport.of_compactSpace f) hf_support

theorem integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget_indicator_of_hasCompactSupport
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y,
        chartDensity g α ((extChartAt I α).symm y) *
          f ((extChartAt I α).symm y) *
          Set.indicator (extChartAt I α).target (fun _ => (1 : ℝ)) y
        ∂(modelHaar (E := E)) := by
  classical
  rw [integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget_of_hasCompactSupport
    (I := I) (M := M) g α hf_cont hf_cs hf_support]
  have htgt_meas : MeasurableSet (extChartAt I α).target :=
    measurableSet_extChartAt_target (I := I) α
  rw [show
      (∫ y in (extChartAt I α).target,
          chartDensity g α ((extChartAt I α).symm y) *
            f ((extChartAt I α).symm y)
          ∂(modelHaar (E := E))) =
        ∫ y, (extChartAt I α).target.indicator
              (fun y' : E =>
                chartDensity g α ((extChartAt I α).symm y') *
                  f ((extChartAt I α).symm y')) y
            ∂(modelHaar (E := E)) from
        (MeasureTheory.integral_indicator htgt_meas).symm]
  refine MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall (fun y => ?_))
  simp only
  by_cases hy : y ∈ (extChartAt I α).target
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]

theorem integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget_indicator
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y,
        chartDensity g α ((extChartAt I α).symm y) *
          f ((extChartAt I α).symm y) *
          Set.indicator (extChartAt I α).target (fun _ => (1 : ℝ)) y
        ∂(modelHaar (E := E)) := by
  exact integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget_indicator_of_hasCompactSupport
    (I := I) (M := M) g α hf_cont (HasCompactSupport.of_compactSpace f) hf_support

private def toEuclideanMeasurableEquiv :
    E ≃ᵐ EuclN :=
  (toEuclidean (E := E)).toHomeomorph.toMeasurableEquiv

@[simp] private lemma toEuclideanMeasurableEquiv_apply (y : E) :
    toEuclideanMeasurableEquiv (E := E) y = toEuclidean y := rfl

@[simp] private lemma toEuclideanMeasurableEquiv_symm_apply (y : EuclN) :
    (toEuclideanMeasurableEquiv (E := E)).symm y = (toEuclidean (E := E)).symm y := rfl

omit [IsManifold I ∞ M] in
private lemma toEuclidean_mem_chartTargetEuclid_iff
    (α : M) (y : E) :
    toEuclidean (E := E) y ∈ chartTargetEuclid (I := I) (M := M) α ↔
      y ∈ (extChartAt I α).target := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · rcases hy with ⟨z, hz_target, hz_eq⟩
    have hyz : y = z := ((toEuclidean (E := E)).injective hz_eq).symm
    rw [hyz]; exact hz_target
  · exact ⟨y, hy, rfl⟩

omit [IsManifold I ∞ M] in
private lemma chartTargetEuclid_measurableSet (α : M) :
    MeasurableSet (chartTargetEuclid (I := I) (M := M) α) := by
  have htarget_meas : MeasurableSet (extChartAt I α).target :=
    measurableSet_extChartAt_target (I := I) α
  change MeasurableSet (toEuclidean '' (extChartAt I α).target)
  exact (toEuclideanMeasurableEquiv (E := E)).measurableEmbedding.measurableSet_image.mpr
    htarget_meas

theorem integral_riemannianVolumeMeasure_eq_euclidean_chartTarget_of_hasCompactSupport
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        ∂(MeasureTheory.Measure.map (toEuclidean : E → EuclN)
            (modelHaar (E := E))) := by
  classical
  rw [integral_riemannianVolumeMeasure_eq_modelHaar_chartTarget_of_hasCompactSupport
    (I := I) (M := M) g α hf_cont hf_cs hf_support]
  have htarget_meas : MeasurableSet (extChartAt I α).target :=
    measurableSet_extChartAt_target (I := I) α
  have hctE_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_measurableSet (I := I) (M := M) α
  rw [show
      (∫ y in (extChartAt I α).target,
          chartDensity g α ((extChartAt I α).symm y) *
            f ((extChartAt I α).symm y)
          ∂(modelHaar (E := E))) =
        ∫ y, (extChartAt I α).target.indicator
              (fun y' : E =>
                chartDensity g α ((extChartAt I α).symm y') *
                  f ((extChartAt I α).symm y')) y
            ∂(modelHaar (E := E)) from
        (MeasureTheory.integral_indicator htarget_meas).symm]
  rw [show
      (∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          ∂(MeasureTheory.Measure.map (toEuclidean : E → EuclN)
              (modelHaar (E := E)))) =
        ∫ y',
            (chartTargetEuclid (I := I) (M := M) α).indicator
              (fun y'' : EuclN =>
                densityOnEuclid (I := I) g α y'' *
                  f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y''))) y'
            ∂(MeasureTheory.Measure.map (toEuclidean : E → EuclN)
                (modelHaar (E := E))) from
        (MeasureTheory.integral_indicator hctE_meas).symm]
  rw [show
      (∫ y',
          (chartTargetEuclid (I := I) (M := M) α).indicator
            (fun y'' : EuclN =>
              densityOnEuclid (I := I) g α y'' *
                f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y''))) y'
          ∂(MeasureTheory.Measure.map (toEuclidean : E → EuclN)
              (modelHaar (E := E)))) =
        ∫ y,
          (chartTargetEuclid (I := I) (M := M) α).indicator
            (fun y'' : EuclN =>
              densityOnEuclid (I := I) g α y'' *
                f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y'')))
            (toEuclideanMeasurableEquiv (E := E) y)
          ∂(modelHaar (E := E)) from ?_]
  · refine MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall (fun y => ?_))
    simp only
    by_cases hy : y ∈ (extChartAt I α).target
    · have hctE_y : toEuclideanMeasurableEquiv (E := E) y ∈
          chartTargetEuclid (I := I) (M := M) α :=
        (toEuclidean_mem_chartTargetEuclid_iff (I := I) (M := M) α y).mpr hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hctE_y]
      have h_symm_apply :
          (toEuclidean (E := E)).symm (toEuclidean y) = y :=
        (toEuclidean (E := E)).symm_apply_apply y
      change chartDensity g α ((extChartAt I α).symm y) *
          f ((extChartAt I α).symm y) =
        densityOnEuclid (I := I) g α (toEuclidean y) *
          f ((extChartAt I α).symm
            ((toEuclidean (E := E)).symm (toEuclidean y)))
      rw [h_symm_apply]
      change chartDensity g α ((extChartAt I α).symm y) *
          f ((extChartAt I α).symm y) =
        chartDensity g α ((extChartAt I α).symm
            ((toEuclidean (E := E)).symm (toEuclidean y))) *
          f ((extChartAt I α).symm y)
      rw [h_symm_apply]
    · have hctE_off : toEuclideanMeasurableEquiv (E := E) y ∉
          chartTargetEuclid (I := I) (M := M) α := by
        intro hcontra
        exact hy ((toEuclidean_mem_chartTargetEuclid_iff (I := I) (M := M) α y).mp hcontra)
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hctE_off]
  · exact MeasureTheory.integral_map_equiv
      (μ := modelHaar (E := E))
      (e := toEuclideanMeasurableEquiv (E := E))
      (f := fun y'' : EuclN =>
        (chartTargetEuclid (I := I) (M := M) α).indicator
          (fun y''' : EuclN =>
            densityOnEuclid (I := I) g α y''' *
              f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y'''))) y'')

theorem integral_riemannianVolumeMeasure_eq_euclidean_chartTarget
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y in chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y *
          f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        ∂(MeasureTheory.Measure.map (toEuclidean : E → EuclN)
            (modelHaar (E := E))) :=
  integral_riemannianVolumeMeasure_eq_euclidean_chartTarget_of_hasCompactSupport
    (I := I) (M := M) g α hf_cont (HasCompactSupport.of_compactSpace f) hf_support

theorem integral_riemannianVolumeMeasure_eq_euclidean_chartTarget_indicator_of_hasCompactSupport
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y,
        densityOnEuclid (I := I) g α y *
          f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          Set.indicator (chartTargetEuclid (I := I) (M := M) α)
            (fun _ => (1 : ℝ)) y
        ∂(MeasureTheory.Measure.map (toEuclidean : E → EuclN)
            (modelHaar (E := E))) := by
  classical
  rw [integral_riemannianVolumeMeasure_eq_euclidean_chartTarget_of_hasCompactSupport
    (I := I) (M := M) g α hf_cont hf_cs hf_support]
  have hctE_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_measurableSet (I := I) (M := M) α
  rw [show
      (∫ y in chartTargetEuclid (I := I) (M := M) α,
          densityOnEuclid (I := I) g α y *
            f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          ∂(MeasureTheory.Measure.map (toEuclidean : E → EuclN)
              (modelHaar (E := E)))) =
        ∫ y,
          (chartTargetEuclid (I := I) (M := M) α).indicator
            (fun y' : EuclN =>
              densityOnEuclid (I := I) g α y' *
                f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y'))) y
          ∂(MeasureTheory.Measure.map (toEuclidean : E → EuclN)
              (modelHaar (E := E))) from
        (MeasureTheory.integral_indicator hctE_meas).symm]
  refine MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall (fun y => ?_))
  simp only
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]

theorem integral_riemannianVolumeMeasure_eq_euclidean_chartTarget_indicator
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf_cont : Continuous f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y,
        densityOnEuclid (I := I) g α y *
          f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          Set.indicator (chartTargetEuclid (I := I) (M := M) α)
            (fun _ => (1 : ℝ)) y
        ∂(MeasureTheory.Measure.map (toEuclidean : E → EuclN)
            (modelHaar (E := E))) := by
  exact integral_riemannianVolumeMeasure_eq_euclidean_chartTarget_indicator_of_hasCompactSupport
    (I := I) (M := M) g α hf_cont (HasCompactSupport.of_compactSpace f) hf_support

end ChartMeasureEquiv
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Operator/ChartMeasureEquiv.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Operator/ChartLocalLaplacian.lean ======
section

open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartLocalLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

def chartPullback (α : M) (f : M → ℝ) : EuclN → ℝ :=
  fun y => (chartTargetEuclid (I := I) (M := M) α).indicator
    (fun z => f ((extChartAt I α).symm ((toEuclidean (E := E)).symm z))) y

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
@[simp] lemma chartPullback_apply_of_mem (α : M) (f : M → ℝ) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartPullback (I := I) α f y =
      f ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) :=
  Set.indicator_of_mem hy _

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
@[simp] lemma chartPullback_apply_of_notMem (α : M) (f : M → ℝ) {y : EuclN}
    (hy : y ∉ chartTargetEuclid (I := I) (M := M) α) :
    chartPullback (I := I) α f y = 0 :=
  Set.indicator_of_notMem hy _

def euclideanChartImageOfTsupport (α : M) (f : M → ℝ) : Set EuclN :=
  (toEuclidean (E := E)) '' ((extChartAt I α) '' tsupport f)

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
lemma euclideanChartImageOfTsupport_isCompact
    (α : M) {f : M → ℝ} (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    IsCompact (euclideanChartImageOfTsupport (I := I) (M := M) α f) := by
  unfold euclideanChartImageOfTsupport
  have hcontOn : ContinuousOn (extChartAt I α) (tsupport f) := by
    refine (continuousOn_extChartAt (I := I) α).mono ?_
    intro x hx
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact hf_support hx
  have hImage1 : IsCompact ((extChartAt I α) '' tsupport f) :=
    (hf_cs : IsCompact (tsupport f)).image_of_continuousOn hcontOn
  have hcont_toE : Continuous (toEuclidean (E := E)) :=
    (toEuclidean (E := E)).continuous
  exact hImage1.image hcont_toE

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
lemma euclideanChartImageOfTsupport_isClosed
    (α : M) {f : M → ℝ} (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    IsClosed (euclideanChartImageOfTsupport (I := I) (M := M) α f) :=
  (euclideanChartImageOfTsupport_isCompact (I := I) (M := M) α hf_cs hf_support).isClosed

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
lemma euclideanChartImageOfTsupport_subset_chartTargetEuclid
    (α : M) {f : M → ℝ} (hf_support : tsupport f ⊆ (chartAt H α).source) :
    euclideanChartImageOfTsupport (I := I) (M := M) α f ⊆
      chartTargetEuclid (I := I) (M := M) α := by
  intro y hy
  rcases hy with ⟨z, hz_target, hz_eq⟩
  rcases hz_target with ⟨x, hx_support, hx_eq⟩
  refine ⟨z, ?_, hz_eq⟩
  rw [← hx_eq]
  have hxsrc : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact hf_support hx_support
  exact (extChartAt I α).map_source hxsrc

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
lemma chartPullback_support_subset
    (α : M) (f : M → ℝ) :
    Function.support (chartPullback (I := I) α f) ⊆
      euclideanChartImageOfTsupport (I := I) (M := M) α f := by
  intro y hy
  rw [Function.mem_support] at hy
  by_cases hyT : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [chartPullback_apply_of_mem (I := I) α f hyT] at hy
    have hsymm_support : (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
        ∈ tsupport f := subset_tsupport _ hy
    refine ⟨(extChartAt I α) ((extChartAt I α).symm
        ((toEuclidean (E := E)).symm y)), ?_, ?_⟩
    · exact ⟨_, hsymm_support, rfl⟩
    · rcases hyT with ⟨z, hz_target, hz_eq⟩
      have h1 : (extChartAt I α) ((extChartAt I α).symm z) = z :=
        (extChartAt I α).right_inv hz_target
      have hsymm_eq : (toEuclidean (E := E)).symm y = z := by
        rw [← hz_eq]; simp
      rw [hsymm_eq, h1, hz_eq]
  · rw [chartPullback_apply_of_notMem (I := I) α f hyT] at hy
    exact (hy rfl).elim

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
lemma chartPullback_tsupport_subset
    (α : M) {f : M → ℝ} (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    tsupport (chartPullback (I := I) α f) ⊆
      euclideanChartImageOfTsupport (I := I) (M := M) α f := by
  refine closure_minimal (chartPullback_support_subset (I := I) α f) ?_
  exact euclideanChartImageOfTsupport_isClosed (I := I) (M := M) α hf_cs hf_support

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
lemma chartPullback_tsupport_subset_chartTargetEuclid
    (α : M) {f : M → ℝ} (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    tsupport (chartPullback (I := I) α f) ⊆
      chartTargetEuclid (I := I) (M := M) α :=
  (chartPullback_tsupport_subset (I := I) α hf_cs hf_support).trans
    (euclideanChartImageOfTsupport_subset_chartTargetEuclid (I := I) (M := M) α hf_support)

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
lemma chartPullback_hasCompactSupport
    (α : M) {f : M → ℝ} (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    HasCompactSupport (chartPullback (I := I) α f) :=
  HasCompactSupport.of_support_subset_isCompact
    (euclideanChartImageOfTsupport_isCompact (I := I) (M := M) α hf_cs hf_support)
    (chartPullback_support_subset (I := I) α f)

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma chartPullback_eq_compose_on_chartTargetEuclid
    (α : M) (f : M → ℝ) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartPullback (I := I) α f y =
      scalarOnE (I := I) α f ((toEuclidean (E := E)).symm y) := by
  rw [chartPullback_apply_of_mem (I := I) α f hy]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPullback_contDiffOn_chartTargetEuclid
    (α : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (chartPullback (I := I) α f)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have hsmooth : ContDiffOn ℝ ∞
      (fun y : EuclN =>
        scalarOnE (I := I) α f ((toEuclidean (E := E)).symm y))
      (chartTargetEuclid (I := I) (M := M) α) := by
    have h_toE_symm_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclN => (toEuclidean (E := E)).symm y) :=
      (toEuclidean (E := E)).symm.contDiff
    have h_toE_symm : ContDiffOn ℝ ∞
        (fun y : EuclN => (toEuclidean (E := E)).symm y)
        (chartTargetEuclid (I := I) (M := M) α) :=
      h_toE_symm_cd.contDiffOn
    have h_scalar : ContDiffOn ℝ ∞ (scalarOnE (I := I) α f)
        (extChartAt I α).target :=
      scalarOnE_contDiffOn (I := I) α hf
    have h_maps : Set.MapsTo (fun y : EuclN => (toEuclidean (E := E)).symm y)
        (chartTargetEuclid (I := I) (M := M) α) (extChartAt I α).target := by
      intro y hy
      exact toEuclidean_symm_mem_target (I := I) hy
    exact h_scalar.comp h_toE_symm h_maps
  refine hsmooth.congr ?_
  intro y hy
  exact chartPullback_eq_compose_on_chartTargetEuclid (I := I) α f hy

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma contDiff_of_smooth_on_open_zero_outside
    {U : Set EuclN} (hU : IsOpen U) {K : Set EuclN} (hK : IsClosed K)
    (hKU : K ⊆ U) {f : EuclN → ℝ}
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
    have hzero_at : ContDiffAt ℝ ∞ (fun _ : EuclN => (0 : ℝ)) y :=
      contDiff_const.contDiffAt
    refine hzero_at.congr_of_eventuallyEq ?_
    filter_upwards [hf_zero_on] with z hz
    exact hf_zero z hz

omit [NeZero (Module.finrank ℝ E)] in
lemma chartPullback_contDiff [I.Boundaryless]
    (α : M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source) :
    ContDiff ℝ ∞ (chartPullback (I := I) α f) := by
  refine contDiff_of_smooth_on_open_zero_outside
    (U := chartTargetEuclid (I := I) (M := M) α)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (K := euclideanChartImageOfTsupport (I := I) (M := M) α f)
    (euclideanChartImageOfTsupport_isClosed (I := I) (M := M) α hf_cs hf_support)
    (euclideanChartImageOfTsupport_subset_chartTargetEuclid (I := I) (M := M) α hf_support)
    ?_ ?_
  · exact chartPullback_contDiffOn_chartTargetEuclid (I := I) α hf
  · intro y hy
    by_cases hyT : y ∈ chartTargetEuclid (I := I) (M := M) α
    · rw [chartPullback_apply_of_mem (I := I) α f hyT]
      by_contra hne
      have hsymm_support : (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
          ∈ tsupport f := subset_tsupport _ hne
      refine hy ?_
      refine ⟨(extChartAt I α) ((extChartAt I α).symm
          ((toEuclidean (E := E)).symm y)), ?_, ?_⟩
      · exact ⟨_, hsymm_support, rfl⟩
      · rcases hyT with ⟨z, hz_target, hz_eq⟩
        have h1 : (extChartAt I α) ((extChartAt I α).symm z) = z :=
          (extChartAt I α).right_inv hz_target
        have hsymm_eq : (toEuclidean (E := E)).symm y = z := by
          rw [← hz_eq]; simp
        rw [hsymm_eq, h1, hz_eq]
    · exact chartPullback_apply_of_notMem (I := I) α f hyT

def negDensityLaplacianPullback [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (α : M) : EuclN → ℝ :=
  fun y => (chartTargetEuclid (I := I) (M := M) α).indicator
    (fun z => -(densityOnEuclid (I := I) g α z) *
      (ΔG (I := I) g ⟨_, hf⟩) ((extChartAt I α).symm
        ((toEuclidean (E := E)).symm z))) y

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma negDensityLaplacianPullback_apply_of_mem [I.Boundaryless] (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (α : M) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    negDensityLaplacianPullback (I := I) g hf α y =
      -(densityOnEuclid (I := I) g α y) *
        (ΔG (I := I) g ⟨_, hf⟩) ((extChartAt I α).symm
          ((toEuclidean (E := E)).symm y)) :=
  Set.indicator_of_mem hy _

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma negDensityLaplacianPullback_apply_of_notMem [I.Boundaryless] (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (α : M) {y : EuclN}
    (hy : y ∉ chartTargetEuclid (I := I) (M := M) α) :
    negDensityLaplacianPullback (I := I) g hf α y = 0 :=
  Set.indicator_of_notMem hy _

theorem exists_chart_metric_bilinearForm
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK : IsCompact K)
    (hK_target : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ Ω' : Set EuclN,
      IsOpen Ω' ∧ K ⊆ Ω' ∧ IsCompact (closure Ω') ∧
      closure Ω' ⊆ chartTargetEuclid (I := I) (M := M) α ∧
    ∃ B : SmoothEllipticBilinearForm (Module.finrank ℝ E) (Set.univ : Set EuclN),
      (∀ y ∈ K, ∀ i j : Fin (Module.finrank ℝ E),
        B.a y i j = weightedInvGramOnEuclid (I := I) g α i j y) ∧
      B.c = (fun _ : EuclN => (0 : ℝ)) :=
  exists_smooth_metric_extension (I := I) (M := M) g α hK hK_target

theorem chart_pulled_smooth_weak_solution_of_chartIdentity
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hf_cs : HasCompactSupport f)
    (hf_support : tsupport f ⊆ (chartAt H α).source)
    (B : SmoothEllipticBilinearForm (Module.finrank ℝ E) (Set.univ : Set EuclN))
    (hbilin :
      ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        B.bilin (chartPullback (I := I) α f) ψ =
          ∫ y, negDensityLaplacianPullback (I := I) g hf α y * ψ y) :
    B.IsSmoothWeakSolution (chartPullback (I := I) α f)
      (negDensityLaplacianPullback (I := I) g hf α) := by
  refine ⟨chartPullback_contDiff (I := I) α hf hf_cs hf_support, ?_⟩
  intro ψ hψ hψ_cs _hψ_support
  rw [MeasureTheory.setIntegral_univ]
  exact hbilin ψ hψ hψ_cs

def chartTestPullback (α : M) (ψ : EuclN → ℝ) : M → ℝ :=
  fun x => (chartAt H α).source.indicator
    (fun y => ψ (toEuclidean (E := E) ((extChartAt I α) y))) x

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
@[simp] lemma chartTestPullback_apply_of_mem
    (α : M) (ψ : EuclN → ℝ) {x : M} (hx : x ∈ (chartAt H α).source) :
    chartTestPullback (I := I) α ψ x =
      ψ (toEuclidean (E := E) ((extChartAt I α) x)) :=
  Set.indicator_of_mem hx _

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
@[simp] lemma chartTestPullback_apply_of_notMem
    (α : M) (ψ : EuclN → ℝ) {x : M} (hx : x ∉ (chartAt H α).source) :
    chartTestPullback (I := I) α ψ x = 0 :=
  Set.indicator_of_notMem hx _

end ChartLocalLaplacian
end Laplacian
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Operator/ChartLocalLaplacian.lean ======
