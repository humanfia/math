-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/TensorRegularity/ChartPullbackSmoothness/ChartFrameCoordMatrixPullback.lean, DifferentialGeometry/Analysis/Elliptic/TensorRegularity/ChartPullbackSmoothness/LeviCivitaChartFrameSelfChartCoordPullback.lean, DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/ChartCoordinateExpansion/CoordinateFormula/FrameTraceCorrection.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.MetricExtension
import Submission.DG.Analysis.Elliptic.TensorRegularity.Defs
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalizedFrame.CovariantDerivative
import Submission.DG.Analysis.Integration.Measure.Chart.MeasureComparison
import Submission.DG.Geometry.Operator.DirectionalDerivative
import Submission.DG.Geometry.Connection.LeviCivita.Defs
import Submission.DG.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.CoordinateFormula.Decomposition
import Submission.DG.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.SmoothExtensionComponent
import Submission.DG.Analysis.Elliptic.TensorRegularity.CovDeriv.ChartFormLowerOrder

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/ChartPullbackSmoothness/ChartFrameCoordMatrixPullback.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold Set MeasureTheory Filter Topology Function NormedSpace
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.MetricExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem chartFrameNormGlobalSmoothCoordMatrix_pullback_contDiffOn_chartTarget
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_chart :
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (chartTargetEuclid (I := I) (M := M) α) :=
    contMDiffOn_chart_symm (I := I) (M := M) α
  have h_coord : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun b : M =>
        chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b)
      (trivializationAt E (TangentSpace I) α).baseSet :=
    chartFrameNormGlobalSmoothCoordMatrix_contMDiffOn (I := I) (M := M) g α i k
  have h_maps :
      MapsTo (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (chartTargetEuclid (I := I) (M := M) α)
        (trivializationAt E (TangentSpace I) α).baseSet := by
    intro y hy
    have h_source : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
        (chartAt H α).source :=
      DifferentialGeometry.Analysis.Sobolev.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I)
        (M := M) α hy
    change (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
      (chartAt H α).source
    exact h_source
  have h_comp :
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, ℝ) ∞
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (chartTargetEuclid (I := I) (M := M) α) :=
    h_coord.comp h_chart h_maps
  exact (contMDiffOn_iff_contDiffOn).mp h_comp

private noncomputable def coordMatrixOnEuclid
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
  chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))

private lemma coordMatrixOnEuclid_def
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E))
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    coordMatrixOnEuclid (I := I) (M := M) g α i k y =
      chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := rfl

private lemma coordMatrixOnEuclid_contDiffOn
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (coordMatrixOnEuclid (I := I) (M := M) g α i k)
      (chartTargetEuclid (I := I) (M := M) α) :=
  chartFrameNormGlobalSmoothCoordMatrix_pullback_contDiffOn_chartTarget
    (I := I) (M := M) g α i k

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma mvfderiv_apply_scalar
    (f : M → ℝ) {x : M} (v : TangentSpace I x) :
    mvfderiv (I := I) f x v = mfderiv I 𝓘(ℝ, ℝ) f x v := by
  simp only [mvfderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  simp only [NormedSpace.fromTangentSpace]
  rfl

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma partialDeriv_scalarOnE_eq_euclidPartial_pulled
    [I.Boundaryless]
    (f : M → ℝ) (α : M) (m : Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (scalarOnE (I := I) α f)
        (extChartAt I α ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      euclidPartial (E := E) m (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α f)
        y := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hy_pre : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
    toEuclidean_symm_mem_target (I := I) hy
  have hphi_b : extChartAt I α b = (toEuclidean (E := E)).symm y := by
    rw [hb_def]; exact (extChartAt I α).right_inv hy_pre
  rw [euclidPartial_def]
  have hpushed_eq :
      DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α f =ᶠ[𝓝 y]
        ((scalarOnE (I := I) α f) ∘ (toEuclidean (E := E)).symm) := by
    have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
      chartTargetEuclid_isOpen (I := I) (M := M) α
    have hy_sob : y ∈ (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := hy
    filter_upwards [hopen.mem_nhds hy] with z hz
    have hz_sob : z ∈ (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
        (I := I) (M := M) α) := hz
    rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem
      (I := I) (M := M) α f hz_sob]
    rfl
  rw [Filter.EventuallyEq.fderiv_eq hpushed_eq]
  rw [(toEuclidean (E := E)).symm.comp_right_fderiv
    (f := scalarOnE (I := I) α f) (x := y)]
  rw [ContinuousLinearMap.comp_apply]
  rw [show (toEuclidean (E := E)).symm.toContinuousLinearMap
      (EuclideanSpace.single m (1 : ℝ)) = (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m from by
    rw [DifferentialGeometry.Tensor.Coordinates.chartModelBasis_apply]; rfl]
  rw [DifferentialGeometry.Tensor.Coordinates.partialDeriv]
  rw [show (toEuclidean (E := E)).symm y = extChartAt I α b from hphi_b.symm]

omit [NeZero (Module.finrank ℝ E)] in
private lemma mvfderiv_chartBasisVecFiber_eq_euclidPartial_of_mdiff
    [I.Boundaryless]
    (f : M → ℝ) (α : M) (m : Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) :
    mvfderiv (I := I) f
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      euclidPartial (E := E) m (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α f)
        y := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hy_pre : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
    toEuclidean_symm_mem_target (I := I) hy
  have hb_chart : b ∈ (chartAt H α).source :=
    DifferentialGeometry.Analysis.Sobolev.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I)
      (M := M) α hy
  have hphi_b : extChartAt I α b = (toEuclidean (E := E)).symm y := by
    rw [hb_def]; exact (extChartAt I α).right_inv hy_pre
  have hb_int :
      extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) := by
    rw [hphi_b, (isOpen_extChartAt_target (I := I) α).interior_eq]
    exact hy_pre
  rw [mvfderiv_apply_scalar (I := I) f (x := b)
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b)]
  rw [mfderiv_chartBasisVecFiber_of_mdifferentiableAt
    (I := I) α hf hb_chart hb_int m]
  exact partialDeriv_scalarOnE_eq_euclidPartial_pulled
    (I := I) (M := M) f α m hy

private lemma mvfderiv_pull_eq_euclidPartial_on_target
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k l : Fin (Module.finrank ℝ E)) :
    Set.EqOn
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        mvfderiv I
          (chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))))
      (euclidPartial (E := E) l
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
          (chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k)))
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hb_chart : b ∈ (chartAt H α).source :=
    DifferentialGeometry.Analysis.Sobolev.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I)
      (M := M) α hy
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    change b ∈ (chartAt H α).source
    exact hb_chart
  have h_base_open : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  have h_coord_on :
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun b : M =>
          chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b)
        (trivializationAt E (TangentSpace I) α).baseSet :=
    chartFrameNormGlobalSmoothCoordMatrix_contMDiffOn (I := I) (M := M) g α i k
  have h_coord_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun b : M =>
        chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b) b :=
    (h_coord_on b hb_base).contMDiffAt (h_base_open.mem_nhds hb_base)
  have hf_mdiff : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun b : M =>
        chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b) b :=
    h_coord_at.mdifferentiableAt (by simp)
  exact mvfderiv_chartBasisVecFiber_eq_euclidPartial_of_mdiff
    (I := I) (M := M)
    (chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k) α l hy hf_mdiff

private lemma coordMatrixOnEuclid_eventuallyEq_chartPushedRaw
    [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    Set.EqOn
      (coordMatrixOnEuclid (I := I) (M := M) g α i k)
      (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
        (chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k))
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  rw [coordMatrixOnEuclid_def]
  rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
    (chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k) hy]

private lemma euclidPartial_chartPushedRaw_coordMatrix_contDiffOn
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (euclidPartial (E := E) l
        (DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
          (chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k)))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartPushedRaw I α
      (chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k) with hu_def
  set v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    coordMatrixOnEuclid (I := I) (M := M) g α i k with hv_def
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_eq : Set.EqOn u v (chartTargetEuclid (I := I) (M := M) α) := by
    intro y hy
    exact (coordMatrixOnEuclid_eventuallyEq_chartPushedRaw
      (I := I) (M := M) g α i k hy).symm
  have hv_smooth : ContDiffOn ℝ ∞ v (chartTargetEuclid (I := I) (M := M) α) :=
    coordMatrixOnEuclid_contDiffOn (I := I) (M := M) g α i k
  have hu_smooth : ContDiffOn ℝ ∞ u (chartTargetEuclid (I := I) (M := M) α) :=
    hv_smooth.congr (fun z hz => h_eq hz)
  have hfderiv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z)
      (chartTargetEuclid (I := I) (M := M) α) := by
    have hsucc : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) u
        (chartTargetEuclid (I := I) (M := M) α) := by
      rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from rfl]; exact hu_smooth
    have hfw : ContDiffOn ℝ ∞ (fderivWithin ℝ u
        (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
      ((contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn).mp hsucc).2.2
    refine hfw.congr (fun z hz => ?_)
    exact (fderivWithin_of_isOpen (f := u) (𝕜 := ℝ) hopen hz).symm
  have hcomp : ContDiffOn ℝ ∞
      ((fun L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ =>
          L (EuclideanSpace.single l 1)) ∘ (fun z => fderiv ℝ u z))
      (chartTargetEuclid (I := I) (M := M) α) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single l 1)).contDiff.comp_contDiffOn hfderiv
  refine hcomp.congr (fun z _ => ?_)
  rfl

theorem chartFrameNormGlobalSmoothCoordMatrix_dirDeriv_pullback_contDiffOn_chartTarget
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        mvfderiv I
          (chartFrameNormGlobalSmoothCoordMatrix (I := I) g α i k)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  refine (euclidPartial_chartPushedRaw_coordMatrix_contDiffOn
    (I := I) (M := M) g α i k l).congr ?_
  intro y hy
  exact mvfderiv_pull_eq_euclidPartial_on_target
    (I := I) (M := M) g α i k l hy

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/ChartPullbackSmoothness/ChartFrameCoordMatrixPullback.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/TensorRegularity/ChartPullbackSmoothness/LeviCivitaChartFrameSelfChartCoordPullback.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set MeasureTheory Filter Topology Function NormedSpace
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.MetricExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private noncomputable def chartModelBasisProj (m : Fin (Module.finrank ℝ E)) :
    E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (((LinearMap.proj m).comp ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).equivFun.toLinearMap)) :
      E →ₗ[ℝ] ℝ)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] private lemma chartModelBasisProj_apply (m : Fin (Module.finrank ℝ E))
    (v : E) :
    chartModelBasisProj (E := E) m v =
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr v) m := by
  classical
  unfold chartModelBasisProj
  change ((LinearMap.proj m).comp ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).equivFun.toLinearMap)) v = _
  rw [LinearMap.comp_apply]
  simp [Module.Basis.equivFun]

private lemma leviCivita_chartFrame_hom_contMDiff
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M =>
        (⟨x, (LeviCivita (I := I) g).toFun
            (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun x⟩ :
          TotalSpace (E →L[ℝ] E) (fun x : M =>
            TangentSpace I x →L[ℝ] TangentSpace I x))) := by
  classical
  have hB :=
    (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).contMDiff
  have hB' : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1)
      (fun x : M => TotalSpace.mk' E (E := TangentSpace I) x
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun x))
      Set.univ := by
    have h_eq : (∞ : WithTop ℕ∞) + 1 = ∞ := by
      rw [ENat.coe_top_add_one]
    rw [h_eq]
    exact hB.contMDiffOn
  have h_hom_on :=
    LeviCivita_section_contMDiffOn_univ (I := I) g (σ := fun x : M =>
      (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun x) hB'
  exact contMDiffOn_univ.mp h_hom_on

private lemma leviCivita_chartFrame_self_section_contMDiff
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M =>
        (⟨x, (LeviCivita (I := I) g).toFun
            (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun x
            ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun x)⟩ :
          TotalSpace E (TangentSpace I : M → Type _))) := by
  classical
  have h_hom := leviCivita_chartFrame_hom_contMDiff (I := I) (M := M) g α i
  have hB :=
    (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).contMDiff
  exact h_hom.clm_bundle_apply (v := fun x : M =>
    (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun x) hB

private lemma leviCivita_chartFrame_self_trivialized_contMDiffOn
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, E) ∞
      (fun b : M => (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
        ((LeviCivita (I := I) g).toFun
          (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  have h_section :=
    leviCivita_chartFrame_self_section_contMDiff (I := I) (M := M) g α i
  have h_triv :
      ContMDiffOn I 𝓘(ℝ, E) ∞
        (fun b : M =>
          ((trivializationAt E (TangentSpace I) α)
            ⟨b, (LeviCivita (I := I) g).toFun
              (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
              ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)⟩).2)
        (trivializationAt E (TangentSpace I) α).baseSet := by
    have hiff := (trivializationAt E (TangentSpace I) α).contMDiffOn_section_baseSet_iff
      (IB := I) (n := ∞)
      (s := fun b : M => (LeviCivita (I := I) g).toFun
        (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))
    exact hiff.mp h_section.contMDiffOn
  have h_eq_baseSet :
      Set.EqOn (fun b : M =>
          ((trivializationAt E (TangentSpace I) α)
            ⟨b, (LeviCivita (I := I) g).toFun
              (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
              ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)⟩).2)
        (fun b : M => (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
          ((LeviCivita (I := I) g).toFun
            (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
            ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)))
        (trivializationAt E (TangentSpace I) α).baseSet := by
    intro b hb
    change ((trivializationAt E (TangentSpace I) α)
        ⟨b, (LeviCivita (I := I) g).toFun
          (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)⟩).2 =
      (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
        ((LeviCivita (I := I) g).toFun
          (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))
    have h₁ : ((trivializationAt E (TangentSpace I) α)
        ⟨b, (LeviCivita (I := I) g).toFun
          (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)⟩).2 =
        ((trivializationAt E (TangentSpace I) α).continuousLinearEquivAt ℝ b hb)
          ((LeviCivita (I := I) g).toFun
            (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
            ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)) := by
      have hp := Trivialization.apply_eq_prod_continuousLinearEquivAt
        (R := ℝ) (e := trivializationAt E (TangentSpace I) α) (b := b) hb
        ((LeviCivita (I := I) g).toFun
          (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))
      have hsnd := congrArg Prod.snd hp
      simp only at hsnd
      exact hsnd
    rw [h₁]
    have hclm := Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ)
      (e := trivializationAt E (TangentSpace I) α) (b := b) hb
    exact congrArg (fun (f : TangentSpace I b → E) => f
      ((LeviCivita (I := I) g).toFun
        (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))) hclm
  refine h_triv.congr ?_
  intro b hb
  exact (h_eq_baseSet hb).symm

private lemma leviCivita_chartFrame_self_coordProj_contMDiffOn
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i m : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun b : M => chartModelBasisProj (E := E) m
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
          ((LeviCivita (I := I) g).toFun
            (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
            ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))))
      (trivializationAt E (TangentSpace I) α).baseSet := by
  classical
  have h_triv :=
    leviCivita_chartFrame_self_trivialized_contMDiffOn (I := I) (M := M) g α i
  have h_proj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (chartModelBasisProj (E := E) m : E → ℝ) :=
    (chartModelBasisProj (E := E) m).contMDiff
  exact h_proj.contMDiffOn.comp (t := Set.univ) h_triv (Set.subset_preimage_univ)

theorem leviCivita_chartFrame_self_chartCoord_pullback_contDiffOn_chartTarget
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        chartModelBasisProj (E := E) m
          ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
            ((LeviCivita (I := I) g).toFun
              (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
              ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))))))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_chart :
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (chartTargetEuclid (I := I) (M := M) α) :=
    contMDiffOn_chart_symm (I := I) (M := M) α
  have h_coord :=
    leviCivita_chartFrame_self_coordProj_contMDiffOn (I := I) (M := M) g α i m
  have h_maps :
      MapsTo (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (chartTargetEuclid (I := I) (M := M) α)
        (trivializationAt E (TangentSpace I) α).baseSet := by
    intro y hy
    have h_source : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
        (chartAt H α).source :=
      DifferentialGeometry.Analysis.Sobolev.Chart.symm_toEuclidean_symm_mem_chartAtSource
        (I := I) (M := M) α hy
    change (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
      (chartAt H α).source
    exact h_source
  have h_comp :
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 𝓘(ℝ, ℝ) ∞
        (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          chartModelBasisProj (E := E) m
            ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
              ((LeviCivita (I := I) g).toFun
                (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
                ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))))))
        (chartTargetEuclid (I := I) (M := M) α) :=
    h_coord.comp h_chart h_maps
  exact (contMDiffOn_iff_contDiffOn).mp h_comp

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/TensorRegularity/ChartPullbackSmoothness/LeviCivitaChartFrameSelfChartCoordPullback.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/ChartCoordinateExpansion/CoordinateFormula/FrameTraceCorrection.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.Chart hiding chartTargetEuclid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private noncomputable def chartModelBasisProjE (m : Fin (Module.finrank ℝ E)) :
    E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (((LinearMap.proj m).comp ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).equivFun.toLinearMap)) :
      E →ₗ[ℝ] ℝ)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] private lemma chartModelBasisProjE_apply (m : Fin (Module.finrank ℝ E))
    (v : E) :
    chartModelBasisProjE (E := E) m v =
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr v) m := by
  classical
  unfold chartModelBasisProjE
  change ((LinearMap.proj m).comp ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).equivFun.toLinearMap)) v = _
  rw [LinearMap.comp_apply]
  simp [Module.Basis.equivFun]

private noncomputable def leviCivitaFrameSelfCoord
    (g : SmoothRiemannianMetric I M) (α : M)
    (i m : Fin (Module.finrank ℝ E)) (b : M) : ℝ := by
  classical
  exact
    if h : b ∈ (trivializationAt E (TangentSpace I) α).baseSet then
      (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α h).repr
        ((LeviCivita (I := I) g).toFun
          (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)) m
    else 0

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
private lemma lcFrameSelfCoord_of_mem
    (g : SmoothRiemannianMetric I M) (α : M)
    (i m : Fin (Module.finrank ℝ E)) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b =
      (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hb).repr
        ((LeviCivita (I := I) g).toFun
          (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)) m := by
  classical
  unfold leviCivitaFrameSelfCoord
  rw [dite_eq_left hb]

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
private lemma lcFrameSelfCoord_eq_clmAt_proj
    (g : SmoothRiemannianMetric I M) (α : M)
    (i m : Fin (Module.finrank ℝ E)) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b =
      chartModelBasisProjE (E := E) m
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b
          ((LeviCivita (I := I) g).toFun
            (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
            ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))) := by
  classical
  rw [lcFrameSelfCoord_of_mem (I := I) (M := M) g α i m hb]
  unfold DifferentialGeometry.Tensor.Coordinates.chartBasisFamily
  rw [Module.Basis.map_repr]
  simp only [LinearEquiv.trans_apply]
  rw [chartModelBasisProjE_apply]
  congr 2
  have h := Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ)
    (e := trivializationAt E (TangentSpace I) α) (b := b) hb
  exact congrArg (fun (f : TangentSpace I b → E) => f
    ((LeviCivita (I := I) g).toFun
      (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
      ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))) h

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
private lemma lcFrameSelf_eq_lcFrameSelfCoord_sum
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    (LeviCivita (I := I) g).toFun
        (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b) =
      ∑ m : Fin (Module.finrank ℝ E),
        leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b := by
  classical
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have hsum := (DifferentialGeometry.Tensor.Coordinates.chartBasisFamily (I := I) α hb_base).sum_repr
      ((LeviCivita (I := I) g).toFun
        (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))
  rw [← hsum]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [lcFrameSelfCoord_of_mem (I := I) (M := M) g α i m hb_base]
  rw [DifferentialGeometry.Tensor.Coordinates.chartBasisFamily_apply (I := I) α hb_base m]

private noncomputable def lcFrameSelfCoordPullback
    (g : SmoothRiemannianMetric I M) (α : M)
    (i m : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    chartModelBasisProjE (E := E) m
      ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        ((LeviCivita (I := I) g).toFun
          (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))))

omit [BoundarylessManifold I M] in
private lemma lcFrameSelfCoordPullback_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (i m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (lcFrameSelfCoordPullback (I := I) (M := M) g α i m)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have h_sub4 :=
    leviCivita_chartFrame_self_chartCoord_pullback_contDiffOn_chartTarget
      (I := I) (M := M) g α i m
  refine h_sub4.congr (fun y _ => ?_)
  rfl

private noncomputable def chartFrameTraceΓPrincipalCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    (if I' = Idx ∧ J' = Jdx then (1 : ℝ) else 0) *
      ∑ i : Fin (Module.finrank ℝ E),
        lcFrameSelfCoordPullback (I := I) (M := M) g α i m y

omit [BoundarylessManifold I M] in
private lemma chartFrameTraceΓPrincipalCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (chartFrameTraceΓPrincipalCoeff (I := I) (M := M) g r s α Idx Jdx I' J' m)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold chartFrameTraceΓPrincipalCoeff
  refine contDiffOn_const.mul ?_
  refine ContDiffOn.sum (fun i _ => ?_)
  exact lcFrameSelfCoordPullback_contDiffOn (I := I) (M := M) g α i m

private noncomputable def chartFrameTraceΓZerothCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  fun y =>
    ∑ i : Fin (Module.finrank ℝ E),
      ∑ m : Fin (Module.finrank ℝ E),
        lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
          covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx I' Jdx J' y

omit [BoundarylessManifold I M] in
private lemma chartFrameTraceΓZerothCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (chartFrameTraceΓZerothCoeff (I := I) (M := M) g r s α Idx Jdx I' J')
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold chartFrameTraceΓZerothCoeff
  refine ContDiffOn.sum (fun i _ => ?_)
  refine ContDiffOn.sum (fun m _ => ?_)
  exact (lcFrameSelfCoordPullback_contDiffOn (I := I) (M := M) g α i m).mul
    (covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M) g r s α m Idx I' Jdx J')

omit [I.Boundaryless] in
private lemma chart_α_proj_lcFrameSelfTraceSummand_eq_coord_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (i : Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          ((TensorRSNabla.tensorRSCovariantDerivative I M r s
              (LeviCivita (I := I) g)).toFun
            (fun z : M => T₀.toSection z) b
            ((LeviCivita (I := I) g).toFun
              (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
              ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)))) =
      ∑ m : Fin (Module.finrank ℝ E),
        leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b *
          tensorChartComponentProjection (E := E) r s Idx Jdx
            ((trivializationAt (TensorRSModel r s ℝ E)
                (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
              ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                  (LeviCivita (I := I) g)).toFun
                (fun z : M => T₀.toSection z) b
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b))) := by
  classical
  rw [lcFrameSelf_eq_lcFrameSelfCoord_sum (I := I) (M := M) g α i hb]
  set L : TensorRSSpace r s I b →L[ℝ] ℝ :=
    (tensorChartComponentProjection (E := E) r s Idx Jdx).comp
      ((trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b)
    with hL_def
  set Lcov : TangentSpace I b →L[ℝ] TensorRSSpace r s I b :=
    (TensorRSNabla.tensorRSCovariantDerivative I M r s
        (LeviCivita (I := I) g)).toFun
      (fun z : M => T₀.toSection z) b
    with hLcov_def
  have hApply :
      L (Lcov (∑ m : Fin (Module.finrank ℝ E),
            leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b •
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b)) =
        ∑ m : Fin (Module.finrank ℝ E),
          leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b •
            L (Lcov (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b)) := by
    rw [map_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [Lcov.map_smul, L.map_smul]
  simp only [smul_eq_mul] at hApply
  simp only [hL_def, hLcov_def, ContinuousLinearMap.comp_apply] at hApply
  exact hApply

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma chart_α_proj_covRS_T₀_at_chartBasisVec_eq_euclidPartial_plus_lower
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T₀ : SmoothCcTensor g r s)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α) :
    tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
          ((TensorRSNabla.tensorRSCovariantDerivative I M r s
              (LeviCivita (I := I) g)).toFun
            (fun z : M => T₀.toSection z) b
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b))) =
      euclidPartial (E := E) m
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx))
        ((toEuclidean (E := E)) ((extChartAt I α) b)) +
      covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α m Idx Jdx
        ((toEuclidean (E := E)) ((extChartAt I α) b)) := by
  classical
  set y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (toEuclidean (E := E)) ((extChartAt I α) b) with hy_def
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
  have hb_target : (extChartAt I α) b ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hb_source
  have hy_mem : y ∈ chartTargetEuclid (I := I) (M := M) α :=
    ⟨(extChartAt I α) b, hb_target, rfl⟩
  have hsymm_te : (toEuclidean (E := E)).symm y = (extChartAt I α) b := by
    rw [hy_def]
    exact (toEuclidean (E := E)).symm_apply_apply _
  have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
    (extChartAt I α).left_inv hb_source
  have hb_eq : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) = b := by
    rw [hsymm_te, hleft_inv]
  have hagree : tensorCovDerivAt (I := I) (M := M) g r s T₀ b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b) =
      chartTensorRSCovariantDerivative (I := I) r s g α T₀.toSection
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m) b :=
    tensorCovDerivAt_eq_chartTensorRSCovariantDerivative
      (I := I) (M := M) g r s T₀ α m hb
  have hLHS_eq :
      (TensorRSNabla.tensorRSCovariantDerivative I M r s
          (LeviCivita (I := I) g)).toFun
        (fun z : M => T₀.toSection z) b
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b) =
      chartTensorRSCovariantDerivative (I := I) r s g α T₀.toSection
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m) b := by
    have htdef := tensorCovDerivAt_def (I := I) (M := M) g r s T₀ b
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b)
    exact htdef.symm.trans hagree
  rw [hLHS_eq]
  have hB1 := covDerivComponent_eq_euclidPartial_add_lowerOrder
    (I := I) (M := M) g r s T₀ α m Idx Jdx hy_mem
  rw [hb_eq] at hB1
  exact hB1

theorem chartFrameTraceΓCorrection_eq_T₀_linear
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ∃ (Coeff_1 : (Fin r → Fin (Module.finrank ℝ E)) →
                  (Fin s → Fin (Module.finrank ℝ E)) →
                  Fin (Module.finrank ℝ E) →
                  EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
    ∃ (Coeff_0 : (Fin r → Fin (Module.finrank ℝ E)) →
                  (Fin s → Fin (Module.finrank ℝ E)) →
                  EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ),
      (∀ I' J' m, ContDiffOn ℝ ∞ (Coeff_1 I' J' m)
        (chartTargetEuclid (I := I) (M := M) α)) ∧
      (∀ I' J', ContDiffOn ℝ ∞ (Coeff_0 I' J')
        (chartTargetEuclid (I := I) (M := M) α)) ∧
      ∀ (T₀ : SmoothCcTensor g r s),
        ∀ {b : M}, b ∈ chartLeviCivitaGoodSet (I := I) α →
        chartFrameTraceΓCorrection (I := I) (M := M) g r s α T₀ Idx Jdx b =
          (∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              ∑ m : Fin (Module.finrank ℝ E),
                Coeff_1 I' J' m ((toEuclidean (E := E)) ((extChartAt I α) b)) *
                  euclidPartial (E := E) m
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J'))
                    ((toEuclidean (E := E)) ((extChartAt I α) b))) +
          (∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              Coeff_0 I' J' ((toEuclidean (E := E)) ((extChartAt I α) b)) *
                chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')
                  ((toEuclidean (E := E)) ((extChartAt I α) b))) := by
  classical
  refine ⟨chartFrameTraceΓPrincipalCoeff (I := I) (M := M) g r s α Idx Jdx,
          chartFrameTraceΓZerothCoeff (I := I) (M := M) g r s α Idx Jdx,
          ?_, ?_, ?_⟩
  · intro I' J' m
    exact chartFrameTraceΓPrincipalCoeff_contDiffOn
      (I := I) (M := M) g r s α Idx Jdx I' J' m
  · intro I' J'
    exact chartFrameTraceΓZerothCoeff_contDiffOn
      (I := I) (M := M) g r s α Idx Jdx I' J'
  · intro T₀ b hb
    set y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      (toEuclidean (E := E)) ((extChartAt I α) b) with hy_def
    have hb_source : b ∈ (extChartAt I α).source :=
      chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
    have hb_target : (extChartAt I α) b ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source hb_source
    have hy_mem : y ∈ chartTargetEuclid (I := I) (M := M) α :=
      ⟨(extChartAt I α) b, hb_target, rfl⟩
    have hsymm_te : (toEuclidean (E := E)).symm y = (extChartAt I α) b := by
      rw [hy_def]
      exact (toEuclidean (E := E)).symm_apply_apply _
    have hleft_inv : (extChartAt I α).symm ((extChartAt I α) b) = b :=
      (extChartAt I α).left_inv hb_source
    have hb_eq : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) = b := by
      rw [hsymm_te, hleft_inv]
    unfold chartFrameTraceΓCorrection
    have hStep1 :
        (∑ i : Fin (Module.finrank ℝ E),
          tensorChartComponentProjection (E := E) r s Idx Jdx
            ((trivializationAt (TensorRSModel r s ℝ E)
                (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
              ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                  (LeviCivita (I := I) g)).toFun
                (fun z : M => T₀.toSection z) b
                ((LeviCivita (I := I) g).toFun
                  (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b
                  ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b))))) =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ m : Fin (Module.finrank ℝ E),
            leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b *
              tensorChartComponentProjection (E := E) r s Idx Jdx
                ((trivializationAt (TensorRSModel r s ℝ E)
                    (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
                  ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                      (LeviCivita (I := I) g)).toFun
                    (fun z : M => T₀.toSection z) b
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b))) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact chart_α_proj_lcFrameSelfTraceSummand_eq_coord_sum
        (I := I) (M := M) g r s α T₀ Idx Jdx i hb
    rw [hStep1]
    have hStep2 :
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ m : Fin (Module.finrank ℝ E),
            leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b *
              tensorChartComponentProjection (E := E) r s Idx Jdx
                ((trivializationAt (TensorRSModel r s ℝ E)
                    (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
                  ((TensorRSNabla.tensorRSCovariantDerivative I M r s
                      (LeviCivita (I := I) g)).toFun
                    (fun z : M => T₀.toSection z) b
                    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α m b)))) =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ m : Fin (Module.finrank ℝ E),
            leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b *
              (euclidPartial (E := E) m
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)) y +
                covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α m Idx Jdx y) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [chart_α_proj_covRS_T₀_at_chartBasisVec_eq_euclidPartial_plus_lower
        (I := I) (M := M) g r s α T₀ m Idx Jdx hb]
    rw [hStep2]
    have hcoord_eq : ∀ i m : Fin (Module.finrank ℝ E),
        leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b =
        lcFrameSelfCoordPullback (I := I) (M := M) g α i m y := by
      intro i m
      have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
        chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
      rw [lcFrameSelfCoord_eq_clmAt_proj (I := I) (M := M) g α i m hb_base]
      unfold lcFrameSelfCoordPullback
      rw [hb_eq]
    have hStep3 :
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ m : Fin (Module.finrank ℝ E),
            leviCivitaFrameSelfCoord (I := I) (M := M) g α i m b *
              (euclidPartial (E := E) m
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)) y +
                covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α m Idx Jdx y)) =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ m : Fin (Module.finrank ℝ E),
            lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
              (euclidPartial (E := E) m
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)) y +
                covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α m Idx Jdx y) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [hcoord_eq i m]
    rw [hStep3]
    have hStep4 :
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ m : Fin (Module.finrank ℝ E),
            lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
              (euclidPartial (E := E) m
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)) y +
                covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α m Idx Jdx y)) =
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ m : Fin (Module.finrank ℝ E),
            lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
              euclidPartial (E := E) m
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)) y) +
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ m : Fin (Module.finrank ℝ E),
            lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
              covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α m Idx Jdx y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      ring
    rw [hStep4]
    have hPrincipal_block_eq :
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ m : Fin (Module.finrank ℝ E),
            lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
              euclidPartial (E := E) m
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)) y) =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            ∑ m : Fin (Module.finrank ℝ E),
              chartFrameTraceΓPrincipalCoeff
                  (I := I) (M := M) g r s α Idx Jdx I' J' m y *
                euclidPartial (E := E) m
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y := by
      rw [Finset.sum_comm]
      have hLHS :
          (∑ m : Fin (Module.finrank ℝ E),
            ∑ i : Fin (Module.finrank ℝ E),
              lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
                euclidPartial (E := E) m
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)) y) =
          ∑ m : Fin (Module.finrank ℝ E),
            (∑ i : Fin (Module.finrank ℝ E),
                lcFrameSelfCoordPullback (I := I) (M := M) g α i m y) *
              euclidPartial (E := E) m
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)) y := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Finset.sum_mul]
      rw [hLHS]
      have hRHS :
          (∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              ∑ m : Fin (Module.finrank ℝ E),
                chartFrameTraceΓPrincipalCoeff
                    (I := I) (M := M) g r s α Idx Jdx I' J' m y *
                  euclidPartial (E := E) m
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y) =
          ∑ m : Fin (Module.finrank ℝ E),
            (∑ i : Fin (Module.finrank ℝ E),
                lcFrameSelfCoordPullback (I := I) (M := M) g α i m y) *
              euclidPartial (E := E) m
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α Idx Jdx)) y := by
        rw [Finset.sum_eq_single Idx]
        · rw [Finset.sum_eq_single Jdx]
          · refine Finset.sum_congr rfl (fun m _ => ?_)
            unfold chartFrameTraceΓPrincipalCoeff
            simp [and_self]
          · intro J' _ hJne
            refine Finset.sum_eq_zero (fun m _ => ?_)
            unfold chartFrameTraceΓPrincipalCoeff
            simp [hJne]
          · intro hJ; exact absurd (Finset.mem_univ _) hJ
        · intro I' _ hIne
          refine Finset.sum_eq_zero (fun J' _ => ?_)
          refine Finset.sum_eq_zero (fun m _ => ?_)
          unfold chartFrameTraceΓPrincipalCoeff
          simp [hIne]
        · intro hI; exact absurd (Finset.mem_univ _) hI
      rw [hRHS]
    have hZeroth_block_eq :
        (∑ i : Fin (Module.finrank ℝ E),
          ∑ m : Fin (Module.finrank ℝ E),
            lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
              covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α m Idx Jdx y) =
        ∑ I' : Fin r → Fin (Module.finrank ℝ E),
          ∑ J' : Fin s → Fin (Module.finrank ℝ E),
            chartFrameTraceΓZerothCoeff
                (I := I) (M := M) g r s α Idx Jdx I' J' y *
              chartPushedRaw I α
                (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')
                y := by
      have hLowerEq : ∀ m,
          covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α m Idx Jdx y =
          ∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx I' Jdx J' y *
                chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J') y := by
        intro m
        rw [covDerivComponent_lowerOrder_eq_linearCombination
          (I := I) (M := M) g r s T₀ α m Idx Jdx y]
        rw [← Finset.sum_product']
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α p.1 p.2) hy_mem]
      have hSubst :
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ m : Fin (Module.finrank ℝ E),
              lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
                covDerivLowerOrderTerm (I := I) (M := M) g r s T₀ α m Idx Jdx y) =
          ∑ i : Fin (Module.finrank ℝ E),
            ∑ m : Fin (Module.finrank ℝ E),
              ∑ I' : Fin r → Fin (Module.finrank ℝ E),
                ∑ J' : Fin s → Fin (Module.finrank ℝ E),
                  lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
                    (covDerivLowerOrderCoeff (I := I) (M := M)
                        g r s α m Idx I' Jdx J' y *
                      chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T₀ α I' J') y) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [hLowerEq m, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun I' _ => ?_)
        rw [Finset.mul_sum]
      rw [hSubst]
      have hReorder :
          (∑ i : Fin (Module.finrank ℝ E),
            ∑ m : Fin (Module.finrank ℝ E),
              ∑ I' : Fin r → Fin (Module.finrank ℝ E),
                ∑ J' : Fin s → Fin (Module.finrank ℝ E),
                  lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
                    (covDerivLowerOrderCoeff (I := I) (M := M)
                        g r s α m Idx I' Jdx J' y *
                      chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T₀ α I' J') y)) =
          ∑ I' : Fin r → Fin (Module.finrank ℝ E),
            ∑ J' : Fin s → Fin (Module.finrank ℝ E),
              ∑ i : Fin (Module.finrank ℝ E),
                ∑ m : Fin (Module.finrank ℝ E),
                  lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
                    (covDerivLowerOrderCoeff (I := I) (M := M)
                        g r s α m Idx I' Jdx J' y *
                      chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T₀ α I' J') y) := by
        have h1 :
            (∑ i : Fin (Module.finrank ℝ E),
              ∑ m : Fin (Module.finrank ℝ E),
                ∑ I' : Fin r → Fin (Module.finrank ℝ E),
                  ∑ J' : Fin s → Fin (Module.finrank ℝ E),
                    lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
                      (covDerivLowerOrderCoeff (I := I) (M := M)
                          g r s α m Idx I' Jdx J' y *
                        chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s T₀ α I' J') y)) =
            ∑ i : Fin (Module.finrank ℝ E),
              ∑ I' : Fin r → Fin (Module.finrank ℝ E),
                ∑ m : Fin (Module.finrank ℝ E),
                  ∑ J' : Fin s → Fin (Module.finrank ℝ E),
                    lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
                      (covDerivLowerOrderCoeff (I := I) (M := M)
                          g r s α m Idx I' Jdx J' y *
                        chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s T₀ α I' J') y) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
        rw [h1]
        rw [Finset.sum_comm]
        have h3 :
            (∑ I' : Fin r → Fin (Module.finrank ℝ E),
              ∑ i : Fin (Module.finrank ℝ E),
                ∑ m : Fin (Module.finrank ℝ E),
                  ∑ J' : Fin s → Fin (Module.finrank ℝ E),
                    lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
                      (covDerivLowerOrderCoeff (I := I) (M := M)
                          g r s α m Idx I' Jdx J' y *
                        chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s T₀ α I' J') y)) =
            ∑ I' : Fin r → Fin (Module.finrank ℝ E),
              ∑ i : Fin (Module.finrank ℝ E),
                ∑ J' : Fin s → Fin (Module.finrank ℝ E),
                  ∑ m : Fin (Module.finrank ℝ E),
                    lcFrameSelfCoordPullback (I := I) (M := M) g α i m y *
                      (covDerivLowerOrderCoeff (I := I) (M := M)
                          g r s α m Idx I' Jdx J' y *
                        chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s T₀ α I' J') y) := by
          refine Finset.sum_congr rfl (fun I' _ => ?_)
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
        rw [h3]
        refine Finset.sum_congr rfl (fun I' _ => ?_)
        rw [Finset.sum_comm]
      rw [hReorder]
      refine Finset.sum_congr rfl (fun I' _ => ?_)
      refine Finset.sum_congr rfl (fun J' _ => ?_)
      unfold chartFrameTraceΓZerothCoeff
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      ring
    rw [hPrincipal_block_eq, hZeroth_block_eq]

end Elliptic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ConnectionLaplacian/ChartCoordinateExpansion/CoordinateFormula/FrameTraceCorrection.lean ======
