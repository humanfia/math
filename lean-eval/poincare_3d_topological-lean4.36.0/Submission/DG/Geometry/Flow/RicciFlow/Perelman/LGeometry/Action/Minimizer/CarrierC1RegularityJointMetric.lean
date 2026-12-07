-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/CarrierC1RegularityAbsolutelyContinuous.lean, DifferentialGeometry/Geometry/Metric/Family/ChartCurvature/WithinSmoothnessScalar.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/CarrierC1RegularityJointMetric.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.CarrierC1Regularity
import Submission.DG.Geometry.Metric.Family.ChartCurvature.WithinSmoothness
import Submission.DG.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import Submission.DG.Geometry.Curvature.Coordinates.ScalarTrace
import Submission.DG.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter
import Submission.DG.Analysis.Calculus.PartialDerivative.Parameter
import Submission.DG.Geometry.Metric.Family.ChartCurvature.JointSmoothness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Construction.Sobolev
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Regularity.CarrierC1

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/CarrierC1RegularityAbsolutelyContinuous.lean ======
section

end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/CarrierC1RegularityAbsolutelyContinuous.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Family/ChartCurvature/WithinSmoothnessScalar.lean ======
section

noncomputable section

open Bundle Set
open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

theorem chartScalar_contDiffOn_of_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)))
    (p : M) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E =>
      scalarOnE (I := I) p (fun x => metricScalarAt (g z.1) x) z.2)
      (J ×ˢ interior (extChartAt I p).target) := by
  have hgram := chartGramFamilySmoothWithinOn_of_contMDiffOn g p
    (chartGramMatrix_joint_contMDiffOn g J hg p)
  have hricci (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun z : ℝ × E => chartRicciTensor (g z.1) p i j z.2)
        (J ×ˢ interior (extChartAt I p).target) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact chartRicciTensor_contDiffWithinAt g p hgram i j ht hy
  have htrace : ContDiffOn ℝ ∞
      (fun z : ℝ × E => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (g z.1) p i j z.2 * chartRicciTensor (g z.1) p i j z.2)
      (J ×ˢ interior (extChartAt I p).target) := by
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (chartInvGramOnE_contDiffOn_of_contMDiffOn g hg p i j).mul (hricci i j)
  have hscalar : ContDiffOn ℝ ∞
      (fun z : ℝ × E => scalarOnE (I := I) p (fun x => metricScalarAt (g z.1) x) z.2)
      (J ×ˢ interior (extChartAt I p).target) := by
    apply htrace.congr
    rintro ⟨t, y⟩ ⟨_, hy⟩
    have hx : (extChartAt I p).symm y ∈ chartLeviCivitaGoodSet (I := I) p := by
      rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
      exact (extChartAt I p).map_target (interior_subset hy)
    change metricScalarAt (g t) ((extChartAt I p).symm y) = _
    rw [DifferentialGeometry.PDE.RicciFlow.metricScalar_chartTrace_eq (g t) p hx]
    simp only [(extChartAt I p).right_inv (interior_subset hy)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simpa only [(extChartAt I p).right_inv (interior_subset hy)] using
      ricciTensor_chartBasisVec_alpha_eq (g t) p i j hx
  exact hscalar

theorem chartScalar_spatial_fderiv_continuousOn_of_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)))
    (p : M) :
    ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (scalarOnE (I := I) p (fun x => metricScalarAt (g z.1) x)) z.2)
      (J ×ˢ interior (extChartAt I p).target) := by
  exact ((chartScalar_contDiffOn_of_contMDiffOn g hg p).fderiv_snd
    (G := fun t => scalarOnE (I := I) p (fun x => metricScalarAt (g t) x))
    isOpen_interior (m := 0) (by simp)).continuousOn

end DifferentialGeometry.Geometry.Curvature

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Family/ChartCurvature/WithinSmoothnessScalar.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/CarrierC1RegularityJointMetric.lean ======
section

set_option autoImplicit false

noncomputable section

open Set Bundle MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace.PseudoMetrizableSpace M] {D : RealTimeInterval}

theorem lMinCurve_c1_of_absolutelyContinuousOnInterval_of_jointContMDiffOn_metric
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T a b : ℝ) (hab : a < b) (gamma : ℝ → M)
    (hgamma : Manifold.absolutelyContinuousOnInterval I gamma a b)
    (hint : IntervalIntegrable (lRegularizedLagrangian S T gamma) volume a b)
    (U : Set ℝ) (hU : U ⊆ D.carrier)
    (htime : ∀ r ∈ Icc a b, T - r ^ 2 ∈ U)
    (hreg : ∀ r ∈ Ioo a b, T - r ^ 2 ∈ D.regular)
    (hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (S.base.metric z.1).inner z.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (U ×ˢ (univ : Set M)))
    (hmin : ∀ delta : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta a = gamma a → delta b = gamma b →
      lRegularizedAction S T gamma a b ≤ lRegularizedAction S T delta a b) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc a b) := by
  apply lMinCurve_c1_of_absolutelyContinuousOnInterval_of_spatial_derivatives
    S hS T a b hab gamma hgamma hint U hU htime hreg _ _ hmin
  · intro p
    apply chartGramOp_spatial_fderiv_continuousOn S.family p
      (U := U ×ˢ interior (extChartAt I p).target) (fun _ hz => interior_subset hz.2)
    intro i j
    have hh := chartGramOnE_contDiffOn_of_contMDiffOn S.base.metric hmetric p i j
    exact (hh.iteratedFDeriv_snd
      (G := fun t y => chartGramOnE (S.base.metric t) p i j y)
      isOpen_interior 1 (m := 0) (by simp)).continuousOn
  · intro p
    exact chartScalar_spatial_fderiv_continuousOn_of_contMDiffOn S.base.metric hmetric p

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Minimizer/CarrierC1RegularityJointMetric.lean ======
