-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/VectorField/MetricContinuity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/GaugeRecovery/RicciFlowPdeAtZero.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/GaugeRecovery/RicciContinuityInMetricTime.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/ConjugatingFlow/Variation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/ConjugatingFlow/CutoffExtension.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/ConjugatingFlow/Properties.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.DeTurck.Coordinates.Components
import Submission.DG.Geometry.Flow.RicciFlow.DeTurck.Pullback
import Submission.DG.Geometry.Flow.RicciFlow.DeTurck.PullbackEvaluationChainRule
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.DeTurckNonlinearity
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Spectrum.EigenCombination
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel.Perturbation
import Submission.DG.Geometry.Connection.ChartBridge.Curvature.Ricci
import Submission.DG.Geometry.Connection.ChartBridge.Curvature.BasisIdentity
import Submission.DG.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter
import Submission.DG.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.UniformExistence
import Submission.DG.Analysis.ODE.TimeDependentFlow.Bijective.UniformBijective
import Submission.DG.Analysis.ODE.TimeDependentFlow.Regularity.IntegralCurveFromJointC1
import Submission.DG.Analysis.ODE.TimeDependentFlow.SmoothDependence.GlobalClosedManifold
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RemainderPolynomial
import Submission.DG.Geometry.Curvature.Coordinates.ScalarTrace
import Submission.DG.Geometry.Curvature.Metric.LeviCivita
import Submission.DG.Geometry.Connection.ChartBridge.Connection.ChristoffelDerivative
import Submission.DG.Geometry.Comparison.Variation.Covariant.ChainRule
import Submission.DG.Geometry.Metric.DeTurck.VectorField
import Submission.DG.Geometry.Comparison.Variation.Covariant.CurvatureCommutation
import Submission.DG.Geometry.Comparison.Variation.SecondVariation.Minimizer
import Submission.DG.Geometry.Metric.Pullback.Basic
import Submission.DG.Bundle.PartialMfderiv.Basic
import Submission.DG.Geometry.Connection.ChartFrame.ChartMetric
import Submission.DG.Analysis.Integration.Measure.Chart.Density

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/VectorField/MetricContinuity.lean ======
section

open DifferentialGeometry.Geometry.Operator


noncomputable section

open Set Function
open scoped Topology ContDiff Matrix Manifold

namespace DifferentialGeometry
namespace PDE
namespace DeTurck

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartGramOnE_det_continuous_in_metric_at
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (y : E)
    (s : Set ℝ)
    (h_entry : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => chartGramOnE (I := I) (g_DT t) α i j y) s) :
    ContinuousOn
      (fun t : ℝ => (Matrix.of fun i j => chartGramOnE (I := I) (g_DT t) α i j y).det)
      s := by
  classical
  have hrewrite :
      (fun t : ℝ => (Matrix.of fun i j => chartGramOnE (I := I) (g_DT t) α i j y).det)
        = fun t : ℝ =>
            ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
              (Equiv.Perm.sign σ : ℝ) *
                ∏ k : Fin (Module.finrank ℝ E),
                  (Matrix.of fun i j => chartGramOnE (I := I) (g_DT t) α i j y) (σ k) k := by
    funext t
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hrewrite]
  refine continuousOn_finsetSum _ (fun σ _ => ?_)
  refine ContinuousOn.fun_mul continuousOn_const ?_
  refine continuousOn_finsetProd _ (fun k _ => ?_)
  have h := h_entry (σ k) k
  refine h.congr ?_
  intro t _
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem chartGramOnE_adjugate_continuous_in_metric_at
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (y : E)
    (s : Set ℝ)
    (h_entry : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => chartGramOnE (I := I) (g_DT t) α i j y) s)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun t : ℝ =>
        (Matrix.of fun a b => chartGramOnE (I := I) (g_DT t) α a b y).adjugate i j)
      s := by
  classical
  have hrewrite :
      (fun t : ℝ =>
          (Matrix.of fun a b => chartGramOnE (I := I) (g_DT t) α a b y).adjugate i j)
        = fun t : ℝ =>
            ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
              (Equiv.Perm.sign σ : ℝ) *
                ∏ k : Fin (Module.finrank ℝ E),
                  ((Matrix.of fun a b => chartGramOnE (I := I) (g_DT t) α a b y).updateRow j
                    (Pi.single i (1 : ℝ))) (σ k) k := by
    funext t
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    simp [Units.smul_def]
  rw [hrewrite]
  refine continuousOn_finsetSum _ (fun σ _ => ?_)
  refine ContinuousOn.fun_mul continuousOn_const ?_
  refine continuousOn_finsetProd _ (fun k _ => ?_)
  by_cases hσk : σ k = j
  · have heq :
        (fun t : ℝ =>
            ((Matrix.of fun a b => chartGramOnE (I := I) (g_DT t) α a b y).updateRow j
              (Pi.single i (1 : ℝ))) (σ k) k)
          = fun _ : ℝ =>
              (Pi.single (M := fun _ : Fin (Module.finrank ℝ E) => ℝ) i (1 : ℝ)) k := by
      funext t
      rw [hσk, Matrix.updateRow_self]
    rw [heq]
    exact continuousOn_const
  · have heq :
        (fun t : ℝ =>
            ((Matrix.of fun a b => chartGramOnE (I := I) (g_DT t) α a b y).updateRow j
              (Pi.single i (1 : ℝ))) (σ k) k)
          = fun t : ℝ =>
              (Matrix.of fun a b => chartGramOnE (I := I) (g_DT t) α a b y) (σ k) k := by
      funext t
      rw [Matrix.updateRow_ne hσk]
    rw [heq]
    have h := h_entry (σ k) k
    refine h.congr ?_
    intro t _
    rfl

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartInvGramOnE_continuous_in_metric_at
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (y : E)
    (s : Set ℝ)
    (h_entry : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => chartGramOnE (I := I) (g_DT t) α i j y) s)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun t : ℝ => chartInvGramOnE (I := I) (g_DT t) α i j y) s := by
  classical
  set Gmat : ℝ → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun t => Matrix.of fun a b => chartGramOnE (I := I) (g_DT t) α a b y with hGmat_def
  have hGmat_eq : ∀ t, Gmat t = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT t) α
      ((extChartAt I α).symm y) := by
    intro t
    ext a b
    rw [hGmat_def]
    simp only [Matrix.of_apply]
    rw [chartGramOnE_def]
  have hcongr : ∀ t ∈ s,
      chartInvGramOnE (I := I) (g_DT t) α i j y =
        ((Gmat t).det)⁻¹ * (Gmat t).adjugate i j := by
    intro t _
    rw [chartInvGramOnE_def]
    unfold chartInvGramMatrix
    have hpos := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) (g_DT t) α hx
    have hdet_ne : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT t) α
        ((extChartAt I α).symm y)).det ≠ 0 := ne_of_gt hpos
    rw [Matrix.inv_def]
    change (Ring.inverse (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT t) α
            ((extChartAt I α).symm y)).det •
          (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT t) α
            ((extChartAt I α).symm y)).adjugate) i j =
      ((Gmat t).det)⁻¹ * (Gmat t).adjugate i j
    rw [Matrix.smul_apply, smul_eq_mul]
    rw [hGmat_eq t]
    congr 1
    exact Ring.inverse_eq_inv _
  refine ContinuousOn.congr ?_ hcongr
  refine ContinuousOn.fun_mul ?_ ?_
  · have hdet_cont : ContinuousOn (fun t : ℝ => (Gmat t).det) s := by
      have h := chartGramOnE_det_continuous_in_metric_at (I := I) g_DT α y s h_entry
      exact h
    refine hdet_cont.inv₀ ?_
    intro t _
    have hpos := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) (g_DT t) α hx
    have : (Gmat t).det = (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT t) α
        ((extChartAt I α).symm y)).det := by
      rw [hGmat_eq t]
    rw [this]
    exact ne_of_gt hpos
  · exact chartGramOnE_adjugate_continuous_in_metric_at (I := I) g_DT α y s h_entry i j

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffel_continuous_in_metric_at
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (y : E)
    (s : Set ℝ)
    (h_entry : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => chartGramOnE (I := I) (g_DT t) α i j y) s)
    (h_partial : ∀ l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun t : ℝ => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT t) α i j) y) s)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (a b k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun t : ℝ => chartChristoffel (I := I) (g_DT t) α a b k y) s := by
  classical
  have hrewrite : (fun t : ℝ => chartChristoffel (I := I) (g_DT t) α a b k y) =
      fun t : ℝ =>
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) (g_DT t) α ((extChartAt I α).symm y) k l *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (chartGramOnE (I := I) (g_DT t) α l b) y +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) b (chartGramOnE (I := I) (g_DT t) α l a) y -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT t) α a b) y) := by
    funext t
    rw [chartChristoffel_def]
  rw [hrewrite]
  refine ContinuousOn.fun_mul continuousOn_const ?_
  refine continuousOn_finsetSum _ (fun l _ => ?_)
  refine ContinuousOn.fun_mul ?_ ?_
  · have hcongr : (fun t : ℝ => chartInvGramMatrix (I := I) (g_DT t) α
            ((extChartAt I α).symm y) k l)
        = fun t : ℝ => chartInvGramOnE (I := I) (g_DT t) α k l y := by
      funext t
      rfl
    rw [hcongr]
    exact chartInvGramOnE_continuous_in_metric_at (I := I) g_DT α y s h_entry hx k l
  · refine ContinuousOn.fun_sub ?_ ?_
    · refine ContinuousOn.fun_add ?_ ?_
      · exact h_partial a l b
      · exact h_partial b l a
    · exact h_partial l a b

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartDeTurckVFComp_continuous_in_metric_at
    (g' : SmoothRiemannianMetric I M) (α : M) (y : E)
    (s : Set ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (h_entry : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => chartGramOnE (I := I) (g_DT t) α i j y) s)
    (h_partial : ∀ l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun t : ℝ => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT t) α i j) y) s)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (k : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun t : ℝ =>
        DeTurckLinearization.chartDeTurckVFComp (I := I) (g_DT t) g' α k y) s := by
  classical
  have hrewrite :
      (fun t : ℝ => DeTurckLinearization.chartDeTurckVFComp (I := I) (g_DT t) g' α k y)
        = fun t : ℝ =>
            ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
              chartInvGramOnE (I := I) (g_DT t) α a b y *
                (chartChristoffel (I := I) (g_DT t) α a b k y -
                  chartChristoffel (I := I) g' α a b k y) := by
    funext t
    rw [DeTurckLinearization.chartDeTurckVFComp_def]
  rw [hrewrite]
  refine continuousOn_finsetSum _ (fun a _ => ?_)
  refine continuousOn_finsetSum _ (fun b _ => ?_)
  refine ContinuousOn.fun_mul ?_ ?_
  · exact chartInvGramOnE_continuous_in_metric_at (I := I) g_DT α y s h_entry hx a b
  · refine ContinuousOn.fun_sub ?_ ?_
    · exact chartChristoffel_continuous_in_metric_at (I := I) g_DT α y s h_entry h_partial hx a b k
    · exact continuousOn_const

end DeTurck
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/DeTurckRicci/VectorField/MetricContinuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/GaugeRecovery/RicciFlowPdeAtZero.lean ======
section

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

theorem differentiableOn_and_deriv_eq_of_hasDerivWithinAt_Ici
    (f : ℝ → ℝ) {T : ℝ} (e : ℝ → ℝ)
    (h_int : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivWithinAt f (e t) (Set.Ici 0) t) :
    DifferentiableOn ℝ f (Set.Ioo 0 T) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) T, deriv f t = e t) := by
  have hsub : Set.Ioo (0 : ℝ) T ⊆ Set.Ici (0 : ℝ) := fun y hy => le_of_lt hy.1
  have h_within : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivWithinAt f (e t) (Set.Ioo 0 T) t := fun t ht => (h_int t ht).mono hsub
  refine ⟨fun t ht => (h_within t ht).differentiableWithinAt, fun t ht => ?_⟩
  have hopen : IsOpen (Set.Ioo (0 : ℝ) T) := isOpen_Ioo
  rw [← derivWithin_of_isOpen hopen ht]
  exact (h_within t ht).derivWithin (hopen.uniqueDiffWithinAt ht)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricci_flow_pde_at_zero
    (g_fam : ℝ → SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T) (x : M)
    (v w : TangentSpace I x)
    (h_cont : ContinuousOn (fun s : ℝ => (g_fam s).inner x v w) (Set.Ico 0 T))
    (h_ric_cont : ContinuousWithinAt
      (fun s : ℝ => (-2) * ricciTensor (I := I) (g_fam s) x v w) (Set.Ioi 0) 0)
    (h_interior : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivWithinAt
      (fun s : ℝ => (g_fam s).inner x v w)
      ((-2) * ricciTensor (I := I) (g_fam t) x v w) (Set.Ici 0) t) :
    HasDerivWithinAt (fun s : ℝ => (g_fam s).inner x v w)
      ((-2) * ricciTensor (I := I) (g_fam 0) x v w) (Set.Ici 0) 0 := by
  set f : ℝ → ℝ := fun s : ℝ => (g_fam s).inner x v w with hf
  set e : ℝ → ℝ := fun s : ℝ => (-2) * ricciTensor (I := I) (g_fam s) x v w with he
  have h_int : ∀ t ∈ Set.Ioo (0 : ℝ) T, HasDerivWithinAt f (e t) (Set.Ici 0) t :=
    h_interior
  obtain ⟨h_diff, h_derivEq⟩ := differentiableOn_and_deriv_eq_of_hasDerivWithinAt_Ici f e h_int
  refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Set.Ioo 0 T) h_diff ?_ ?_ ?_
  · have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) T := ⟨le_rfl, hT⟩
    exact (h_cont.continuousWithinAt h0).mono Set.Ioo_subset_Ico_self
  · exact Ioo_mem_nhdsGT hT
  · have h_eventuallyEq : (fun s : ℝ => deriv f s) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] e :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hT) h_derivEq
    exact (h_ric_cont.tendsto).congr' h_eventuallyEq.symm

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/GaugeRecovery/RicciFlowPdeAtZero.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/GaugeRecovery/RicciContinuityInMetricTime.lean ======
section



open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

namespace RicciContinuityInMetric

open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma chartGramOnE_diffAt_int
    (g : SmoothRiemannianMetric I M) (α : M) (i j : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartGramOnE (I := I) g α i j) y := by
  have hcd : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g α i j)
      (interior (extChartAt I α).target) :=
    (chartGramOnE_contDiffOn (I := I) g α i j).mono interior_subset
  exact (hcd.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma fderiv_chartGramOnE_diffAt_int
    (g : SmoothRiemannianMetric I M) (α : M) (i j : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (fun z : E => fderiv ℝ (chartGramOnE (I := I) g α i j) z) y := by
  have hcd : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g α i j)
      (interior (extChartAt I α).target) :=
    (chartGramOnE_contDiffOn (I := I) g α i j).mono interior_subset
  have hcdAt : ContDiffAt ℝ ∞ (chartGramOnE (I := I) g α i j) y :=
    hcd.contDiffAt (isOpen_interior.mem_nhds hy)
  have hderiv := hcdAt.fderiv_right (m := ∞) le_rfl
  exact hderiv.differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma partialDeriv_partialDeriv_chartGramOnE_eq_iteratedFDeriv_two
    (g : SmoothRiemannianMetric I M) (α : M) (i j m l : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j)) y =
      iteratedFDeriv ℝ 2 (chartGramOnE (I := I) g α i j) y
        ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l] := by
  have hl : (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j))
      = fun z : E => fderiv ℝ (chartGramOnE (I := I) g α i j) z ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l) := by
    funext z; rfl
  rw [show DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j)) y
      = fderiv ℝ (fun z : E => fderiv ℝ (chartGramOnE (I := I) g α i j) z
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l)) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m) from by rw [hl]; rfl]
  rw [iteratedFDeriv_two_apply]
  rw [fderiv_clm_apply (fderiv_chartGramOnE_diffAt_int (I := I) g α i j hy)
    (differentiableAt_const _)]
  simp [ContinuousLinearMap.flip_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma chartGramOnE_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (i j : Fin (Module.finrank ℝ E))
    (y : E) (s : Set ℝ)
    (h0 : ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
      (chartGramOnE (I := I) (g_DT t) α i j) y) s) :
    ContinuousOn (fun t : ℝ => chartGramOnE (I := I) (g_DT t) α i j y) s := by
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ
    ![]).continuous
  have hcomp := hL.comp_continuousOn h0
  refine hcomp.congr ?_
  intro t _
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply,
    iteratedFDeriv_zero_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma partialDeriv_chartGramOnE_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (l i j : Fin (Module.finrank ℝ E)) (y : E) (s : Set ℝ)
    (h1 : ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
      (chartGramOnE (I := I) (g_DT t) α i j) y) s) :
    ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT t) α i j) y) s := by
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) ℝ
    ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l]).continuous
  have hcomp := hL.comp_continuousOn h1
  refine hcomp.congr ?_
  intro t _
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply,
    iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma partialDeriv_partialDeriv_chartGramOnE_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (m l i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (h2 : ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
      (chartGramOnE (I := I) (g_DT t) α i j) y) s) :
    ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT t) α i j)) y) s := by
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
    ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l]).continuous
  have hcomp := hL.comp_continuousOn h2
  refine hcomp.congr ?_
  intro t _
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply]
  rw [← partialDeriv_partialDeriv_chartGramOnE_eq_iteratedFDeriv_two
    (I := I) (g_DT t) α i j m l hy]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma chartChristoffelBracket_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (i j l : Fin (Module.finrank ℝ E)) (y : E) (s : Set ℝ)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ => chartChristoffelBracket (I := I) (g_DT t) α i j l y) s := by
  have heq : (fun t : ℝ => chartChristoffelBracket (I := I) (g_DT t) α i j l y)
      = fun t : ℝ =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) (g_DT t) α l j) y +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) (g_DT t) α l i) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT t) α i j) y := by
    funext t; rfl
  rw [heq]
  refine ContinuousOn.fun_sub (ContinuousOn.fun_add ?_ ?_) ?_
  · exact partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α i l j y s (h1 l j)
  · exact partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α j l i y s (h1 l i)
  · exact partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α l i j y s (h1 i j)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma chartChristoffelBracketDeriv_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (m i j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ => chartChristoffelBracketDeriv (I := I) (g_DT t) α m i j l y) s := by
  have heq : (fun t : ℝ => chartChristoffelBracketDeriv (I := I) (g_DT t) α m i j l y)
      = fun t : ℝ =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) (g_DT t) α l j)) y +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) (g_DT t) α l i)) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT t) α i j)) y := by
    funext t; rfl
  rw [heq]
  refine ContinuousOn.fun_sub (ContinuousOn.fun_add ?_ ?_) ?_
  · exact partialDeriv_partialDeriv_chartGramOnE_continuous_of_hC2
      (I := I) g_DT α m i l j hy s (h2 l j)
  · exact partialDeriv_partialDeriv_chartGramOnE_continuous_of_hC2
      (I := I) g_DT α m j l i hy s (h2 l i)
  · exact partialDeriv_partialDeriv_chartGramOnE_continuous_of_hC2
      (I := I) g_DT α m l i j hy s (h2 i j)

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_chartInvGramOnE_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (m k l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT t) α k l) y) s := by
  classical
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => chartGramOnE (I := I) (g_DT t) α a b y) s :=
    fun a b => chartGramOnE_continuous_of_hC2 (I := I) g_DT α a b y s (h0 a b)
  have heq : ∀ t ∈ s,
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT t) α k l) y =
        -∑ a : Fin (Module.finrank ℝ E),
          ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) (g_DT t) α k a y *
              chartInvGramOnE (I := I) (g_DT t) α b l y *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (g_DT t) α a b) y := by
    intro t _
    exact partialDeriv_chartInvGramOnE_eq (I := I) (g_DT t) α y m k l hy
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.fun_neg ?_
  refine continuousOn_finsetSum _ (fun a _ => ?_)
  refine continuousOn_finsetSum _ (fun b _ => ?_)
  refine ContinuousOn.fun_mul (ContinuousOn.fun_mul ?_ ?_) ?_
  · exact chartInvGramOnE_continuous_in_metric_at (I := I) g_DT α y s hentry hx k a
  · exact chartInvGramOnE_continuous_in_metric_at (I := I) g_DT α y s hentry hx b l
  · exact partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α m a b y s (h1 a b)

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_chartChristoffel_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (m i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) (g_DT t) α i j k) y) s := by
  classical
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => chartGramOnE (I := I) (g_DT t) α a b y) s :=
    fun a b => chartGramOnE_continuous_of_hC2 (I := I) g_DT α a b y s (h0 a b)
  have heq : ∀ t ∈ s,
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) (g_DT t) α i j k) y =
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT t) α k l) y *
              chartChristoffelBracket (I := I) (g_DT t) α i j l y +
            chartInvGramOnE (I := I) (g_DT t) α k l y *
              chartChristoffelBracketDeriv (I := I) (g_DT t) α m i j l y) := by
    intro t _
    exact partialDeriv_chartChristoffel_eq (I := I) (g_DT t) α m i j k hy
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.fun_mul continuousOn_const ?_
  refine continuousOn_finsetSum _ (fun l _ => ?_)
  refine ContinuousOn.fun_add (ContinuousOn.fun_mul ?_ ?_) (ContinuousOn.fun_mul ?_ ?_)
  · exact partialDeriv_chartInvGramOnE_continuous_of_hC2
      (I := I) g_DT α m k l hy s hx h0 h1
  · exact chartChristoffelBracket_continuous_of_hC2 (I := I) g_DT α i j l y s h1
  · exact chartInvGramOnE_continuous_in_metric_at (I := I) g_DT α y s hentry hx k l
  · exact chartChristoffelBracketDeriv_continuous_of_hC2 (I := I) g_DT α m i j l hy s h2

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartRiemannTensor_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (i j k r : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ =>
      chartRiemannTensor (I := I) (g_DT t) α i j k r y) s := by
  classical
  have heq : (fun t : ℝ => chartRiemannTensor (I := I) (g_DT t) α i j k r y)
      = fun t : ℝ =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) (g_DT t) α i k r) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) (g_DT t) α i j r) y +
            (∑ n : Fin (Module.finrank ℝ E),
              (chartChristoffel (I := I) (g_DT t) α j n r y *
                  chartChristoffel (I := I) (g_DT t) α i k n y -
                chartChristoffel (I := I) (g_DT t) α k n r y *
                  chartChristoffel (I := I) (g_DT t) α i j n y)) := by
    funext t; rw [chartRiemannTensor_def]
  rw [heq]
  refine ContinuousOn.fun_add (ContinuousOn.fun_sub ?_ ?_) ?_
  · exact partialDeriv_chartChristoffel_continuous_of_hC2
      (I := I) g_DT α j i k r hy s hx h0 h1 h2
  · exact partialDeriv_chartChristoffel_continuous_of_hC2
      (I := I) g_DT α k i j r hy s hx h0 h1 h2
  · refine continuousOn_finsetSum _ (fun n _ => ?_)
    have hΓ : ∀ a b c : Fin (Module.finrank ℝ E),
        ContinuousOn (fun t : ℝ => chartChristoffel (I := I) (g_DT t) α a b c y) s := by
      intro a b c
      refine chartChristoffel_continuous_in_metric_at (I := I) g_DT α y s ?_ ?_ hx a b c
      · exact fun p q => chartGramOnE_continuous_of_hC2 (I := I) g_DT α p q y s (h0 p q)
      · exact fun p q r' =>
          partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α p q r' y s (h1 q r')
    exact ContinuousOn.sub (ContinuousOn.mul (hΓ j n r) (hΓ i k n))
      (ContinuousOn.mul (hΓ k n r) (hΓ i j n))

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartRicciTensor_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ =>
      chartRicciTensor (I := I) (g_DT t) α i k y) s := by
  classical
  have heq : (fun t : ℝ => chartRicciTensor (I := I) (g_DT t) α i k y)
      = fun t : ℝ => ∑ j : Fin (Module.finrank ℝ E),
          chartRiemannTensor (I := I) (g_DT t) α i j k j y := by
    funext t; rw [chartRicciTensor_def]
  rw [heq]
  refine continuousOn_finsetSum _ (fun j _ => ?_)
  exact chartRiemannTensor_continuous_of_hC2 (I := I) g_DT α i j k j hy s hx h0 h1 h2

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartDeTurckVFComp_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) {y : E}
    (_hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ =>
      DeTurckLinearization.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k y) s := by
  classical
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => chartGramOnE (I := I) (g_DT t) α a b y) s :=
    fun a b => chartGramOnE_continuous_of_hC2 (I := I) g_DT α a b y s (h0 a b)
  have h_partial : ∀ l a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT t) α a b) y) s :=
    fun l a b => partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α l a b y s (h1 a b)
  exact chartDeTurckVFComp_continuous_in_metric_at (I := I) g_bg α y s g_DT hentry h_partial hx k

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_chartDeTurckVFComp_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M) (α : M)
    (m k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ =>
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DeTurckLinearization.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k) y) s := by
  classical
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => chartGramOnE (I := I) (g_DT t) α a b y) s :=
    fun a b => chartGramOnE_continuous_of_hC2 (I := I) g_DT α a b y s (h0 a b)
  have h_partial : ∀ l a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT t) α a b) y) s :=
    fun l a b => partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α l a b y s (h1 a b)
  have hΓ : ∀ a b c : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => chartChristoffel (I := I) (g_DT t) α a b c y) s :=
    fun a b c => chartChristoffel_continuous_in_metric_at (I := I) g_DT α y s hentry
      (fun l p q => h_partial l p q) hx a b c
  have heq : ∀ t ∈ s,
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (DeTurckLinearization.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k) y =
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT t) α a b) y *
              (chartChristoffel (I := I) (g_DT t) α a b k y -
                chartChristoffel (I := I) g_bg α a b k y)
            + chartInvGramOnE (I := I) (g_DT t) α a b y *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) (g_DT t) α a b k) y -
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g_bg α a b k) y)) := by
    intro t _
    exact partialDeriv_chartDeTurckVFComp_eq (I := I) (g_DT t) g_bg α m k hy
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_finsetSum _ (fun a _ => ?_)
  refine continuousOn_finsetSum _ (fun b _ => ?_)
  refine ContinuousOn.fun_add (ContinuousOn.fun_mul ?_ ?_) (ContinuousOn.fun_mul ?_ ?_)
  · exact partialDeriv_chartInvGramOnE_continuous_of_hC2 (I := I) g_DT α m a b hy s hx h0 h1
  · exact (hΓ a b k).sub continuousOn_const
  · exact chartInvGramOnE_continuous_in_metric_at (I := I) g_DT α y s hentry hx a b
  · exact (partialDeriv_chartChristoffel_continuous_of_hC2
      (I := I) g_DT α m a b k hy s hx h0 h1 h2).sub continuousOn_const

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartLieDeTurckComp_continuous_of_hC2
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) (s : Set ℝ)
    (hx : ((extChartAt I α).symm y) ∈
      (trivializationAt E (TangentSpace I) α).baseSet)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT t) α a b) y) s)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT t) α a b) y) s) :
    ContinuousOn (fun t : ℝ =>
      chartLieDeTurckComp (I := I) (g_DT t) g_bg α i j y) s := by
  classical
  have hVF : ∀ k : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ =>
        DeTurckLinearization.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k y) s :=
    fun k => chartDeTurckVFComp_continuous_of_hC2 (I := I) g_DT g_bg α k hy s hx h0 h1
  have hVFp : ∀ m k : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (DeTurckLinearization.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k) y) s :=
    fun m k => partialDeriv_chartDeTurckVFComp_continuous_of_hC2
      (I := I) g_DT g_bg α m k hy s hx h0 h1 h2
  have hgram : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => chartGramOnE (I := I) (g_DT t) α a b y) s :=
    fun a b => chartGramOnE_continuous_of_hC2 (I := I) g_DT α a b y s (h0 a b)
  have hgp : ∀ l a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT t) α a b) y) s :=
    fun l a b => partialDeriv_chartGramOnE_continuous_of_hC2 (I := I) g_DT α l a b y s (h1 a b)
  have heq : (fun t : ℝ => chartLieDeTurckComp (I := I) (g_DT t) g_bg α i j y)
      = fun t : ℝ =>
          (∑ k : Fin (Module.finrank ℝ E),
              DeTurckLinearization.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartGramOnE (I := I) (g_DT t) α i j) y)
          + (∑ k : Fin (Module.finrank ℝ E),
              chartGramOnE (I := I) (g_DT t) α k j y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                  (DeTurckLinearization.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k) y)
          + (∑ k : Fin (Module.finrank ℝ E),
              chartGramOnE (I := I) (g_DT t) α i k y *
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                  (DeTurckLinearization.chartDeTurckVFComp (I := I) (g_DT t) g_bg α k) y) := by
    funext t; rw [chartLieDeTurckComp_def]
  rw [heq]
  refine ContinuousOn.fun_add (ContinuousOn.fun_add ?_ ?_) ?_
  · exact continuousOn_finsetSum _ (fun k _ => (hVF k).mul (hgp k i j))
  · exact continuousOn_finsetSum _ (fun k _ => (hgram k j).mul (hVFp i k))
  · exact continuousOn_finsetSum _ (fun k _ => (hgram i k).mul (hVFp j k))

end RicciContinuityInMetric

namespace JointRicciContinuity

open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (Sp : Set (ℝ × M))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointGram_continuousOn
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (a b : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M => chartGramOnE (I := I) (g_DT q.1) α a b
      (extChartAt I α q.2)) Sp := by
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ ![]).continuous
  refine (hL.comp_continuousOn (h0 a b)).congr ?_
  intro q _
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply,
    iteratedFDeriv_zero_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointGramPartial_continuousOn
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (l a b : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT q.1) α a b)
        (extChartAt I α q.2)) Sp := by
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) ℝ
    ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l]).continuous
  refine (hL.comp_continuousOn (h1 a b)).congr ?_
  intro q _
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply,
    iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointGramPartialPartial_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (m l a b : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT q.1) α a b))
        (extChartAt I α q.2)) Sp := by
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
    ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l]).continuous
  refine (hL.comp_continuousOn (h2 a b)).congr ?_
  intro q hq
  have hy : extChartAt I α q.2 ∈ interior ((extChartAt I α).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) (hgood q hq)
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply]
  rw [← RicciContinuityInMetric.partialDeriv_partialDeriv_chartGramOnE_eq_iteratedFDeriv_two
    (I := I) (g_DT q.1) α a b m l hy]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointDet_continuousOn
    (hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)) Sp) :
    ContinuousOn (fun q : ℝ × M =>
      (Matrix.of fun a b => chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)).det) Sp := by
  classical
  have hrewrite : (fun q : ℝ × M =>
      (Matrix.of fun a b => chartGramOnE (I := I) (g_DT q.1) α a b (extChartAt I α q.2)).det)
        = fun q : ℝ × M => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
            (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin (Module.finrank ℝ E),
              chartGramOnE (I := I) (g_DT q.1) α (σ k) k (extChartAt I α q.2) := by
    funext q; rw [Matrix.det_apply]; simp [Units.smul_def]
  rw [hrewrite]
  refine continuousOn_finsetSum _ (fun σ _ => ?_)
  refine ContinuousOn.fun_mul continuousOn_const ?_
  exact continuousOn_finsetProd _ (fun k _ => hentry (σ k) k)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointAdjugate_continuousOn
    (hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)) Sp)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      (Matrix.of fun a b => chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)).adjugate i j) Sp := by
  classical
  have hrewrite : (fun q : ℝ × M =>
      (Matrix.of fun a b => chartGramOnE (I := I) (g_DT q.1) α a b (extChartAt I α q.2)).adjugate i
        j)
        = fun q : ℝ × M => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
            (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin (Module.finrank ℝ E),
              ((Matrix.of fun a b => chartGramOnE (I := I) (g_DT q.1) α a b
                (extChartAt I α q.2)).updateRow j (Pi.single i (1 : ℝ))) (σ k) k := by
    funext q; rw [Matrix.adjugate_apply, Matrix.det_apply]; simp [Units.smul_def]
  rw [hrewrite]
  refine continuousOn_finsetSum _ (fun σ _ => ?_)
  refine ContinuousOn.fun_mul continuousOn_const ?_
  refine continuousOn_finsetProd _ (fun k _ => ?_)
  by_cases hσk : σ k = j
  · have heq : (fun q : ℝ × M =>
        ((Matrix.of fun a b => chartGramOnE (I := I) (g_DT q.1) α a b
          (extChartAt I α q.2)).updateRow j
          (Pi.single i (1 : ℝ))) (σ k) k)
          = fun _ : ℝ × M =>
              (Pi.single (M := fun _ : Fin (Module.finrank ℝ E) => ℝ) i (1 : ℝ)) k := by
      funext q; rw [hσk, Matrix.updateRow_self]
    rw [heq]; exact continuousOn_const
  · have heq : (fun q : ℝ × M =>
        ((Matrix.of fun a b => chartGramOnE (I := I) (g_DT q.1) α a b
          (extChartAt I α q.2)).updateRow j
          (Pi.single i (1 : ℝ))) (σ k) k)
          = fun q : ℝ × M =>
              chartGramOnE (I := I) (g_DT q.1) α (σ k) k (extChartAt I α q.2) := by
      funext q; rw [Matrix.updateRow_ne hσk]; rfl
    rw [heq]; exact hentry (σ k) k

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointInvGram_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)) Sp)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      chartInvGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2)) Sp := by
  classical
  set Gmat : ℝ × M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun q => Matrix.of fun a b => chartGramOnE (I := I) (g_DT q.1) α a b (extChartAt I α q.2)
    with hGmat
  have hGmat_eq : ∀ q : ℝ × M, Gmat q = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT q.1) α
      ((extChartAt I α).symm (extChartAt I α q.2)) := by
    intro q; ext a b; rw [hGmat]; simp only [Matrix.of_apply]; rw [chartGramOnE_def]
  have hbase : ∀ q ∈ Sp, ((extChartAt I α).symm (extChartAt I α q.2)) ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    intro q hq
    rw [(extChartAt I α).left_inv
      (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) (hgood q hq))]
    exact chartLeviCivitaGoodSet_mem_baseSet (I := I) (hgood q hq)
  have hcongr : ∀ q ∈ Sp,
      chartInvGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2) =
        ((Gmat q).det)⁻¹ * (Gmat q).adjugate i j := by
    intro q hq
    rw [chartInvGramOnE_def]
    unfold chartInvGramMatrix
    have hpos := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) (g_DT q.1) α (hbase q hq)
    rw [Matrix.inv_def]
    change (Ring.inverse (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT q.1) α
            ((extChartAt I α).symm (extChartAt I α q.2))).det •
          (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT q.1) α
            ((extChartAt I α).symm (extChartAt I α q.2))).adjugate) i j =
      ((Gmat q).det)⁻¹ * (Gmat q).adjugate i j
    rw [Matrix.smul_apply, smul_eq_mul, hGmat_eq q]
    congr 1
    exact Ring.inverse_eq_inv _
  refine ContinuousOn.congr ?_ hcongr
  refine ContinuousOn.fun_mul ?_ (jointAdjugate_continuousOn g_DT α Sp hentry i j)
  refine (jointDet_continuousOn g_DT α Sp hentry).inv₀ ?_
  intro q hq
  have hpos := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) (g_DT q.1) α (hbase q hq)
  have : (Gmat q).det = (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT q.1) α
      ((extChartAt I α).symm (extChartAt I α q.2))).det := by rw [hGmat_eq q]
  rw [this]; exact ne_of_gt hpos

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointChartChristoffelBracket_continuousOn
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (i j l : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M => chartChristoffelBracket (I := I) (g_DT q.1) α i j l
      (extChartAt I α q.2)) Sp := by
  have heq : (fun q : ℝ × M => chartChristoffelBracket (I := I) (g_DT q.1) α i j l (extChartAt I α q.2))
      = fun q : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) (g_DT q.1) α l j) (extChartAt I α q.2) +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) (g_DT q.1) α l i) (extChartAt I α q.2) -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT q.1) α i j)
              (extChartAt I α q.2) := by
    funext q; rfl
  rw [heq]
  exact ((jointGramPartial_continuousOn g_DT α Sp h1 i l j).add
    (jointGramPartial_continuousOn g_DT α Sp h1 j l i)).sub
    (jointGramPartial_continuousOn g_DT α Sp h1 l i j)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointChartChristoffelBracketDeriv_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (m i j l : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M => chartChristoffelBracketDeriv (I := I) (g_DT q.1) α m i j l
      (extChartAt I α q.2)) Sp := by
  have heq : (fun q : ℝ × M => chartChristoffelBracketDeriv (I := I) (g_DT q.1) α m i j l (extChartAt I α q.2))
      = fun q : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) (g_DT q.1) α l j))
                (extChartAt I α q.2) +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) (g_DT q.1) α l i))
                (extChartAt I α q.2) -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT q.1) α i j))
                (extChartAt I α q.2) := by
    funext q; rfl
  rw [heq]
  exact ((jointGramPartialPartial_continuousOn g_DT α Sp hgood h2 m i l j).add
    (jointGramPartialPartial_continuousOn g_DT α Sp hgood h2 m j l i)).sub
    (jointGramPartialPartial_continuousOn g_DT α Sp hgood h2 m l i j)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointInvGramPartial_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (m k l : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT q.1) α k l)
        (extChartAt I α q.2)) Sp := by
  classical
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)) Sp :=
    fun a b => jointGram_continuousOn g_DT α Sp h0 a b
  have heq : ∀ q ∈ Sp,
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT q.1) α k l) (extChartAt I α q.2) =
        -∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) (g_DT q.1) α k a (extChartAt I α q.2) *
              chartInvGramOnE (I := I) (g_DT q.1) α b l (extChartAt I α q.2) *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (g_DT q.1) α a b)
                (extChartAt I α q.2) := by
    intro q hq
    exact partialDeriv_chartInvGramOnE_eq (I := I) (g_DT q.1) α (extChartAt I α q.2) m k l
      (chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) (hgood q hq))
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.fun_neg ?_
  refine continuousOn_finsetSum _ (fun a _ => ?_)
  refine continuousOn_finsetSum _ (fun b _ => ?_)
  exact ((jointInvGram_continuousOn g_DT α Sp hgood hentry k a).mul
    (jointInvGram_continuousOn g_DT α Sp hgood hentry b l)).mul
    (jointGramPartial_continuousOn g_DT α Sp h1 m a b)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointChristoffel_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (i j k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      chartChristoffel (I := I) (g_DT q.1) α i j k (extChartAt I α q.2)) Sp := by
  classical
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)) Sp :=
    fun a b => jointGram_continuousOn g_DT α Sp h0 a b
  have heq : (fun q : ℝ × M => chartChristoffel (I := I) (g_DT q.1) α i j k (extChartAt I α q.2))
      = fun q : ℝ × M =>
          (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) (g_DT q.1) α
              ((extChartAt I α).symm (extChartAt I α q.2)) k l *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) (g_DT q.1) α l j)
                  (extChartAt I α q.2) +
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) (g_DT q.1) α l i)
                  (extChartAt I α q.2) -
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT q.1) α i j)
                  (extChartAt I α q.2)) := by
    funext q; rw [chartChristoffel_def]
  rw [heq]
  refine ContinuousOn.fun_mul continuousOn_const ?_
  refine continuousOn_finsetSum _ (fun l _ => ?_)
  refine ContinuousOn.fun_mul ?_ ?_
  · have hcongr : (fun q : ℝ × M => chartInvGramMatrix (I := I) (g_DT q.1) α
          ((extChartAt I α).symm (extChartAt I α q.2)) k l)
        = fun q : ℝ × M => chartInvGramOnE (I := I) (g_DT q.1) α k l (extChartAt I α q.2) := by
      funext q; rfl
    rw [hcongr]
    exact jointInvGram_continuousOn g_DT α Sp hgood hentry k l
  · exact ((jointGramPartial_continuousOn g_DT α Sp h1 i l j).add
      (jointGramPartial_continuousOn g_DT α Sp h1 j l i)).sub
      (jointGramPartial_continuousOn g_DT α Sp h1 l i j)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointChristoffelPartial_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (m i j k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) (g_DT q.1) α i j k)
        (extChartAt I α q.2)) Sp := by
  classical
  have heq : ∀ q ∈ Sp,
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) (g_DT q.1) α i j k) (extChartAt I α q.2) =
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT q.1) α k l)
              (extChartAt I α q.2) *
            chartChristoffelBracket (I := I) (g_DT q.1) α i j l (extChartAt I α q.2) +
          chartInvGramOnE (I := I) (g_DT q.1) α k l (extChartAt I α q.2) *
            chartChristoffelBracketDeriv (I := I) (g_DT q.1) α m i j l (extChartAt I α q.2)) := by
    intro q hq
    exact partialDeriv_chartChristoffel_eq (I := I) (g_DT q.1) α m i j k
      (chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) (hgood q hq))
  refine ContinuousOn.congr ?_ heq
  refine ContinuousOn.fun_mul continuousOn_const ?_
  refine continuousOn_finsetSum _ (fun l _ => ?_)
  have hentry : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => chartGramOnE (I := I) (g_DT q.1) α a b
        (extChartAt I α q.2)) Sp :=
    fun a b => jointGram_continuousOn g_DT α Sp h0 a b
  refine ContinuousOn.fun_add (ContinuousOn.fun_mul ?_ ?_) (ContinuousOn.fun_mul ?_ ?_)
  · exact jointInvGramPartial_continuousOn g_DT α Sp hgood h0 h1 m k l
  · exact jointChartChristoffelBracket_continuousOn g_DT α Sp h1 i j l
  · exact jointInvGram_continuousOn g_DT α Sp hgood hentry k l
  · exact jointChartChristoffelBracketDeriv_continuousOn g_DT α Sp hgood h2 m i j l

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointRiemann_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (i j k r : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      chartRiemannTensor (I := I) (g_DT q.1) α i j k r (extChartAt I α q.2)) Sp := by
  classical
  have heq : (fun q : ℝ × M => chartRiemannTensor (I := I) (g_DT q.1) α i j k r
    (extChartAt I α q.2))
      = fun q : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartChristoffel (I := I) (g_DT q.1) α i k r)
              (extChartAt I α q.2) -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (chartChristoffel (I := I) (g_DT q.1) α i j r)
              (extChartAt I α q.2) +
            (∑ n : Fin (Module.finrank ℝ E),
              (chartChristoffel (I := I) (g_DT q.1) α j n r (extChartAt I α q.2) *
                  chartChristoffel (I := I) (g_DT q.1) α i k n (extChartAt I α q.2) -
                chartChristoffel (I := I) (g_DT q.1) α k n r (extChartAt I α q.2) *
                  chartChristoffel (I := I) (g_DT q.1) α i j n (extChartAt I α q.2))) := by
    funext q; rw [chartRiemannTensor_def]
  rw [heq]
  refine ContinuousOn.fun_add (ContinuousOn.fun_sub ?_ ?_) ?_
  · exact jointChristoffelPartial_continuousOn g_DT α Sp hgood h0 h1 h2 j i k r
  · exact jointChristoffelPartial_continuousOn g_DT α Sp hgood h0 h1 h2 k i j r
  · refine continuousOn_finsetSum _ (fun n _ => ?_)
    have hΓ : ∀ a b c : Fin (Module.finrank ℝ E),
        ContinuousOn (fun q : ℝ × M => chartChristoffel (I := I) (g_DT q.1) α a b c
          (extChartAt I α q.2)) Sp :=
      fun a b c => jointChristoffel_continuousOn g_DT α Sp hgood h0 h1 a b c
    exact ((hΓ j n r).mul (hΓ i k n)).sub ((hΓ k n r).mul (hΓ i j n))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma jointRicci_continuousOn
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (i k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      chartRicciTensor (I := I) (g_DT q.1) α i k (extChartAt I α q.2)) Sp := by
  classical
  have heq : (fun q : ℝ × M => chartRicciTensor (I := I) (g_DT q.1) α i k (extChartAt I α q.2))
      = fun q : ℝ × M => ∑ j : Fin (Module.finrank ℝ E),
          chartRiemannTensor (I := I) (g_DT q.1) α i j k j (extChartAt I α q.2) := by
    funext q; rw [chartRicciTensor_def]
  rw [heq]
  refine continuousOn_finsetSum _ (fun j _ => ?_)
  exact jointRiemann_continuousOn g_DT α Sp hgood h0 h1 h2 i j k j

end JointRicciContinuity

namespace MovingPushforwardContinuity

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma moving_chartCoord_continuousWithinAt
    (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)) (x : M) (u : TangentSpace I x)
    (α : M) (S : Set ℝ) (s₀ : ℝ)
    (hbase0 : (Φ_fam s₀ : M → M) x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (horbit : ContinuousWithinAt (fun s : ℝ => (Φ_fam s : M → M) x) S s₀)
    (htotal : ContinuousWithinAt
      (fun s : ℝ => (TotalSpace.mk' E ((Φ_fam s : M → M) x)
        (mfderiv I I (Φ_fam s : M → M) x u) : TangentBundle I M)) S s₀) :
    ContinuousWithinAt
      (fun s : ℝ => (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
        ((Φ_fam s : M → M) x) (mfderiv I I (Φ_fam s : M → M) x u)) S s₀ := by
  classical
  set e := trivializationAt E (TangentSpace I) α with he
  set F : ℝ → TangentBundle I M := fun s : ℝ =>
    (TotalSpace.mk' E ((Φ_fam s : M → M) x)
      (mfderiv I I (Φ_fam s : M → M) x u) : TangentBundle I M) with hF
  have hsrc0 : F s₀ ∈ e.source := by
    rw [he, Bundle.Trivialization.mem_source]; exact hbase0
  have hcontTriv : ContinuousWithinAt (fun p : TangentBundle I M => (e p).2) e.source (F s₀) :=
    (e.continuousOn.continuousWithinAt hsrc0).snd
  have hpre : F ⁻¹' e.source ∈ nhdsWithin s₀ S :=
    htotal.preimage_mem_nhdsWithin (e.open_source.mem_nhds hsrc0)
  have hcomp : ContinuousWithinAt (fun s : ℝ => (e (F s)).2) S s₀ :=
    hcontTriv.comp_of_preimage_mem_nhdsWithin htotal hpre
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · have hbnhds : e.baseSet ∈ nhds ((Φ_fam s₀ : M → M) x) := e.open_baseSet.mem_nhds hbase0
    have hpb : (fun s : ℝ => (Φ_fam s : M → M) x) ⁻¹' e.baseSet ∈ nhdsWithin s₀ S :=
      horbit.preimage_mem_nhdsWithin hbnhds
    filter_upwards [hpb] with s hs
    change e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
        (mfderiv I I (Φ_fam s : M → M) x u) = (e (F s)).2
    rw [hF, e.apply_eq_prod_continuousLinearEquivAt ℝ _ hs,
      e.coe_continuousLinearEquivAt_eq (R := ℝ) hs]
  · change e.continuousLinearMapAt ℝ ((Φ_fam s₀ : M → M) x)
        (mfderiv I I (Φ_fam s₀ : M → M) x u) = (e (F s₀)).2
    rw [hF, e.apply_eq_prod_continuousLinearEquivAt ℝ _ hbase0,
      e.coe_continuousLinearEquivAt_eq (R := ℝ) hbase0]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem moving_chartCoord_jointContinuousWithinAt
    (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)) (x₀ : M) (i : Fin (Module.finrank ℝ E)) (α : M)
    (S : Set (ℝ × M)) (p₀ : ℝ × M)
    (hbase0 : (Φ_fam p₀.1 : M → M) p₀.2 ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (horbit : ContinuousWithinAt (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2) S p₀)
    (htotal : ContinuousWithinAt
      (fun p : ℝ × M => (TotalSpace.mk' E ((Φ_fam p.1 : M → M) p.2)
        (mfderiv I I (Φ_fam p.1 : M → M) p.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2))
          : TangentBundle I M)) S p₀) :
    ContinuousWithinAt
      (fun p : ℝ × M => (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
        ((Φ_fam p.1 : M → M) p.2)
        (mfderiv I I (Φ_fam p.1 : M → M) p.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2))) S p₀ := by
  classical
  set e := trivializationAt E (TangentSpace I) α with he
  set F : ℝ × M → TangentBundle I M := fun p : ℝ × M =>
    (TotalSpace.mk' E ((Φ_fam p.1 : M → M) p.2)
      (mfderiv I I (Φ_fam p.1 : M → M) p.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2))
        : TangentBundle I M) with hF
  have hsrc0 : F p₀ ∈ e.source := by
    rw [he, Bundle.Trivialization.mem_source]; exact hbase0
  have hcontTriv : ContinuousWithinAt (fun b : TangentBundle I M => (e b).2) e.source (F p₀) :=
    (e.continuousOn.continuousWithinAt hsrc0).snd
  have hpre : F ⁻¹' e.source ∈ nhdsWithin p₀ S :=
    htotal.preimage_mem_nhdsWithin (e.open_source.mem_nhds hsrc0)
  have hcomp : ContinuousWithinAt (fun p : ℝ × M => (e (F p)).2) S p₀ :=
    hcontTriv.comp_of_preimage_mem_nhdsWithin htotal hpre
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · have hbnhds : e.baseSet ∈ nhds ((Φ_fam p₀.1 : M → M) p₀.2) := e.open_baseSet.mem_nhds hbase0
    have hpb : (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2) ⁻¹' e.baseSet ∈ nhdsWithin p₀ S :=
      horbit.preimage_mem_nhdsWithin hbnhds
    filter_upwards [hpb] with p hs
    change e.continuousLinearMapAt ℝ ((Φ_fam p.1 : M → M) p.2)
        (mfderiv I I (Φ_fam p.1 : M → M) p.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2))
          = (e (F p)).2
    rw [hF, e.apply_eq_prod_continuousLinearEquivAt ℝ _ hs,
      e.coe_continuousLinearEquivAt_eq (R := ℝ) hs]
  · change e.continuousLinearMapAt ℝ ((Φ_fam p₀.1 : M → M) p₀.2)
        (mfderiv I I (Φ_fam p₀.1 : M → M) p₀.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p₀.2))
          = (e (F p₀)).2
    rw [hF, e.apply_eq_prod_continuousLinearEquivAt ℝ _ hbase0,
      e.coe_continuousLinearEquivAt_eq (R := ℝ) hbase0]

private lemma cwa_finset_sum {ι : Type*} {N : Type*} [AddCommMonoid N] [TopologicalSpace N]
    [ContinuousAdd N] {f : ι → ℝ → N} (s : Finset ι) {t : Set ℝ} {x : ℝ}
    (h : ∀ i ∈ s, ContinuousWithinAt (f i) t x) :
    ContinuousWithinAt (fun a : ℝ => ∑ i ∈ s, f i a) t x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousWithinAt_const
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

omit [NeZero (Module.finrank ℝ E)] in
private lemma repr_continuousWithinAt {S : Set ℝ} {s₀ : ℝ} {f : ℝ → E}
    (hf : ContinuousWithinAt f S s₀) (p : Fin (Module.finrank ℝ E)) :
    ContinuousWithinAt (fun s : ℝ => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (f s)) p) S s₀ := by
  have hlin : Continuous (fun y : E => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr y) p) :=
    ((Finsupp.lapply (R := ℝ) (M := ℝ) (α := Fin (Module.finrank ℝ E)) p).comp
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr.toLinearMap).continuous_of_finiteDimensional
  exact hlin.continuousWithinAt.comp hf (Set.mapsTo_univ _ _)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma ricci_moving_chart_sum
    (g : SmoothRiemannianMetric I M) (α : M) {y : M}
    (hy : y ∈ chartLeviCivitaGoodSet (I := I) α)
    (vy wy : TangentSpace I y) :
    ricciTensor (I := I) g y vy wy =
      ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ y vy)) p *
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ y wy)) q *
        chartRicciTensor (I := I) g α p q (extChartAt I α y) := by
  classical
  have hbase : y ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hy
  set bv : Fin (Module.finrank ℝ E) → ℝ := fun p => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
    ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ y vy)) p with hbv
  set bw : Fin (Module.finrank ℝ E) → ℝ := fun q => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
    ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ y wy)) q with hbw
  have hvy : vy = ∑ p : Fin (Module.finrank ℝ E), bv p • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p y :=
    chartBasisVecFiber_recompose (I := I) α hbase vy
  have hwy : wy = ∑ q : Fin (Module.finrank ℝ E), bw q • DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α q y :=
    chartBasisVecFiber_recompose (I := I) α hbase wy
  conv_lhs => rw [hvy, hwy]
  rw [map_sum (ricciTensor (I := I) g y), sum_apply]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [map_smul, smul_apply, smul_eq_mul]
  rw [map_sum (ricciTensor (I := I) g y (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p y)), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [map_smul, smul_eq_mul]
  rw [ricciTensor_chartBasisVec_alpha_eq (I := I) g α p q hy]
  ring

end MovingPushforwardContinuity

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem gfam_inner_continuous_on
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)) (x : M) (v w : TangentSpace I x)
    (hg_joint : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × M =>
          DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j
            (extChartAt I α q.2))
        (Set.Icc 0 T ×ˢ (chartAt H α).source))
    (hΦ_orbit : ∀ y : M,
      ContinuousOn (fun s : ℝ => (Φ_fam s : M → M) y) (Set.Ico 0 T))
    (hΦ_total : ∀ (y : M) (u : TangentSpace I y),
      ContinuousOn
        (fun s : ℝ => (TotalSpace.mk' E ((Φ_fam s : M → M) y)
          (mfderiv I I (Φ_fam s : M → M) y u) : TangentBundle I M)) (Set.Ico 0 T)) :
    ContinuousOn
      (fun s : ℝ => (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)).inner x v w)
      (Set.Ico 0 T) := by
  classical
  open MovingPushforwardContinuity in
  rw [pullbackMetric_inner_funext g_DT Φ_fam x v w]
  intro s₀ hs₀
  set α : M := (Φ_fam s₀ : M → M) x with hα
  set e := trivializationAt E (TangentSpace I) α with he
  have hbase0 : (Φ_fam s₀ : M → M) x ∈ e.baseSet := by
    rw [he, hα]; exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hsrc0 : (Φ_fam s₀ : M → M) x ∈ (extChartAt I α).source := by
    rw [hα]; exact mem_extChartAt_source (I := I) α
  have horbit : ContinuousWithinAt (fun s : ℝ => (Φ_fam s : M → M) x) (Set.Ico 0 T) s₀ :=
    (hΦ_orbit x).continuousWithinAt hs₀
  have hcoordV : ∀ i : Fin (Module.finrank ℝ E),
      ContinuousWithinAt
        (fun s : ℝ => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x v))) i) (Set.Ico 0 T) s₀ :=
    fun i => repr_continuousWithinAt
      (moving_chartCoord_continuousWithinAt Φ_fam x v α (Set.Ico 0 T) s₀
        hbase0 horbit ((hΦ_total x v).continuousWithinAt hs₀)) i
  have hcoordW : ∀ j : Fin (Module.finrank ℝ E),
      ContinuousWithinAt
        (fun s : ℝ => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x w))) j) (Set.Ico 0 T) s₀ :=
    fun j => repr_continuousWithinAt
      (moving_chartCoord_continuousWithinAt Φ_fam x w α (Set.Ico 0 T) s₀
        hbase0 horbit ((hΦ_total x w).continuousWithinAt hs₀)) j
  have hgram : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousWithinAt
        (fun s : ℝ => DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT s) α i j
          (extChartAt I α ((Φ_fam s : M → M) x))) (Set.Ico 0 T) s₀ := by
    intro i j
    set Sp : Set (ℝ × M) := Set.Icc 0 T ×ˢ (chartAt H α).source with hSp
    have hsrc0' : (Φ_fam s₀ : M → M) x ∈ (chartAt H α).source := by
      rw [hα]; exact mem_chart_source H α
    have hpair : ContinuousWithinAt (fun s : ℝ => (s, (Φ_fam s : M → M) x))
        (Set.Ico 0 T) s₀ :=
      continuousWithinAt_id.prodMk horbit
    have hpre : (fun s : ℝ => (s, (Φ_fam s : M → M) x)) ⁻¹' Sp
        ∈ nhdsWithin s₀ (Set.Ico 0 T) := by
      have hsnhds : (chartAt H α).source ∈ nhds ((Φ_fam s₀ : M → M) x) :=
        (chartAt H α).open_source.mem_nhds hsrc0'
      have hs : (fun s : ℝ => (Φ_fam s : M → M) x) ⁻¹' (chartAt H α).source
          ∈ nhdsWithin s₀ (Set.Ico 0 T) :=
        horbit.preimage_mem_nhdsWithin hsnhds
      have hself : (Set.Ico 0 T : Set ℝ) ∈ nhdsWithin s₀ (Set.Ico 0 T) := self_mem_nhdsWithin
      filter_upwards [hs, hself] with s hssrc hsico
      exact ⟨⟨hsico.1, le_of_lt hsico.2⟩, hssrc⟩
    have hpt0 : ((s₀, (Φ_fam s₀ : M → M) x) : ℝ × M) ∈ Sp :=
      ⟨⟨hs₀.1, le_of_lt hs₀.2⟩, hsrc0'⟩
    have hcomp := ((hg_joint α i j).continuousWithinAt hpt0).comp_of_preimage_mem_nhdsWithin_of_eq
      hpair hpre rfl
    simpa only [Function.comp_def] using hcomp
  have hsum : ∀ s, (Φ_fam s : M → M) x ∈ e.baseSet →
      (Φ_fam s : M → M) x ∈ (extChartAt I α).source →
      (g_DT s).inner ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam s : M → M) x v) (mfderiv I I (Φ_fam s : M → M) x w)
        = ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
                (mfderiv I I (Φ_fam s : M → M) x v))) i *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
                (mfderiv I I (Φ_fam s : M → M) x w))) j *
            DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT s) α i j
              (extChartAt I α ((Φ_fam s : M → M) x)) := by
    intro s hb hsr
    exact g_inner_eq_chart_sum (I := I) (g_DT s) α hb hsr
      (mfderiv I I (Φ_fam s : M → M) x v) (mfderiv I I (Φ_fam s : M → M) x w)
  have hsumcont : ContinuousWithinAt
      (fun s : ℝ => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x v))) i *
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x w))) j *
        DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT s) α i j
          (extChartAt I α ((Φ_fam s : M → M) x))) (Set.Ico 0 T) s₀ := by
    refine cwa_finset_sum _ (fun i _ => ?_)
    refine cwa_finset_sum _ (fun j _ => ?_)
    exact ((hcoordV i).mul (hcoordW j)).mul (hgram i j)
  refine hsumcont.congr_of_eventuallyEq ?_ ?_
  · have hbnhds : e.baseSet ∈ nhds ((Φ_fam s₀ : M → M) x) := e.open_baseSet.mem_nhds hbase0
    have hsrcnhds : (extChartAt I α).source ∈ nhds ((Φ_fam s₀ : M → M) x) :=
      (isOpen_extChartAt_source (I := I) α).mem_nhds hsrc0
    have hpb : (fun s : ℝ => (Φ_fam s : M → M) x) ⁻¹' e.baseSet ∈ nhdsWithin s₀ (Set.Ico 0 T) :=
      horbit.preimage_mem_nhdsWithin hbnhds
    have hps : (fun s : ℝ => (Φ_fam s : M → M) x) ⁻¹' (extChartAt I α).source
        ∈ nhdsWithin s₀ (Set.Ico 0 T) :=
      horbit.preimage_mem_nhdsWithin hsrcnhds
    filter_upwards [hpb, hps] with s hb hsr
    exact hsum s hb hsr
  · exact hsum s₀ hbase0 hsrc0

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem ricci_gfam_continuous_on
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)) (x : M) (v w : TangentSpace I x)
    (hC2 : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 →
        ContinuousOn
          (fun q : ℝ × M => iteratedFDeriv ℝ k
            (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j)
            (extChartAt I α q.2))
          (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α))
    (hΦ0 : ∀ y : M,
      ContinuousOn (fun s : ℝ => (Φ_fam s : M → M) y) (Set.Ico 0 T))
    (hΦ_total : ∀ (y : M) (u : TangentSpace I y),
      ContinuousOn
        (fun s : ℝ => (TotalSpace.mk' E ((Φ_fam s : M → M) y)
          (mfderiv I I (Φ_fam s : M → M) y u) : TangentBundle I M)) (Set.Ico 0 T)) :
    ContinuousOn
      (fun s : ℝ => ricciTensor (I := I)
        (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) x v w)
      (Set.Ico 0 T) := by
  classical
  open MovingPushforwardContinuity JointRicciContinuity in
  have hnat : (fun s : ℝ => ricciTensor (I := I)
        (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) x v w)
      = fun s : ℝ => ricciTensor (I := I) (g_DT s) (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w) := by
    funext s
    exact DifferentialGeometry.Geometry.Curvature.ricciTensor_pullback (I := I) (g_DT s) (Φ_fam s) x v w
  rw [hnat]
  intro s₀ hs₀
  set α : M := (Φ_fam s₀ : M → M) x with hα
  set e := trivializationAt E (TangentSpace I) α with he
  have hgood0 : (Φ_fam s₀ : M → M) x ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [hα]; exact self_mem_chartLeviCivitaGoodSet (I := I) (α := α)
  have hbase0 : (Φ_fam s₀ : M → M) x ∈ e.baseSet := by
    rw [he, hα]; exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have horbit : ContinuousWithinAt (fun s : ℝ => (Φ_fam s : M → M) x) (Set.Ico 0 T) s₀ :=
    (hΦ0 x).continuousWithinAt hs₀
  have hcoordV : ∀ p : Fin (Module.finrank ℝ E),
      ContinuousWithinAt
        (fun s : ℝ => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x v))) p) (Set.Ico 0 T) s₀ :=
    fun p => repr_continuousWithinAt
      (moving_chartCoord_continuousWithinAt Φ_fam x v α (Set.Ico 0 T) s₀
        hbase0 horbit ((hΦ_total x v).continuousWithinAt hs₀)) p
  have hcoordW : ∀ q : Fin (Module.finrank ℝ E),
      ContinuousWithinAt
        (fun s : ℝ => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x w))) q) (Set.Ico 0 T) s₀ :=
    fun q => repr_continuousWithinAt
      (moving_chartCoord_continuousWithinAt Φ_fam x w α (Set.Ico 0 T) s₀
        hbase0 horbit ((hΦ_total x w).continuousWithinAt hs₀)) q
  set Sp : Set (ℝ × M) := Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α with hSp
  have hgoodSp : ∀ qp ∈ Sp, qp.2 ∈ chartLeviCivitaGoodSet (I := I) α := fun qp hqp => hqp.2
  have hjet : ∀ (k : ℕ), k ≤ 2 → ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun qp : ℝ × M => iteratedFDeriv ℝ k
        (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT qp.1) α a b)
        (extChartAt I α qp.2)) Sp :=
    fun k hk a b => hC2 α a b k hk
  have hric : ∀ p q : Fin (Module.finrank ℝ E),
      ContinuousWithinAt
        (fun s : ℝ => chartRicciTensor (I := I) (g_DT s) α p q
          (extChartAt I α ((Φ_fam s : M → M) x))) (Set.Ico 0 T) s₀ := by
    intro p q
    have hjoint := jointRicci_continuousOn g_DT α Sp hgoodSp
      (hjet 0 (by norm_num)) (hjet 1 (by norm_num)) (hjet 2 (by norm_num)) p q
    have hpair : ContinuousWithinAt (fun s : ℝ => (s, (Φ_fam s : M → M) x))
        (Set.Ico 0 T) s₀ :=
      continuousWithinAt_id.prodMk horbit
    have hpre : (fun s : ℝ => (s, (Φ_fam s : M → M) x)) ⁻¹' Sp ∈ nhdsWithin s₀ (Set.Ico 0 T) := by
      have hgnhds : chartLeviCivitaGoodSet (I := I) α ∈ nhds ((Φ_fam s₀ : M → M) x) :=
        (chartLeviCivitaGoodSet_isOpen (I := I) α).mem_nhds hgood0
      have hg := horbit.preimage_mem_nhdsWithin hgnhds
      have hicc : (Set.Ico 0 T : Set ℝ) ⊆ Set.Icc 0 T := Set.Ico_subset_Icc_self
      have hself : (Set.Ico 0 T : Set ℝ) ∈ nhdsWithin s₀ (Set.Ico 0 T) := self_mem_nhdsWithin
      filter_upwards [hg, hself] with s hsg hsicc
      exact ⟨hicc hsicc, hsg⟩
    have hpt0 : ((s₀, (Φ_fam s₀ : M → M) x) : ℝ × M) ∈ Sp :=
      ⟨Set.Ico_subset_Icc_self hs₀, hgood0⟩
    have hcomp := (hjoint.continuousWithinAt hpt0).comp_of_preimage_mem_nhdsWithin_of_eq
      hpair hpre rfl
    simpa only [Function.comp_def] using hcomp
  have hsum : ∀ s, (Φ_fam s : M → M) x ∈ chartLeviCivitaGoodSet (I := I) α →
      ricciTensor (I := I) (g_DT s) ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam s : M → M) x v) (mfderiv I I (Φ_fam s : M → M) x w)
        = ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
                (mfderiv I I (Φ_fam s : M → M) x v))) p *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
                (mfderiv I I (Φ_fam s : M → M) x w))) q *
            chartRicciTensor (I := I) (g_DT s) α p q (extChartAt I α ((Φ_fam s : M → M) x)) := by
    intro s hg
    exact ricci_moving_chart_sum (I := I) (g_DT s) α hg
      (mfderiv I I (Φ_fam s : M → M) x v) (mfderiv I I (Φ_fam s : M → M) x w)
  have hsumcont : ContinuousWithinAt
      (fun s : ℝ => ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x v))) p *
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam s : M → M) x)
            (mfderiv I I (Φ_fam s : M → M) x w))) q *
        chartRicciTensor (I := I) (g_DT s) α p q
          (extChartAt I α ((Φ_fam s : M → M) x))) (Set.Ico 0 T) s₀ := by
    refine cwa_finset_sum _ (fun p _ => ?_)
    refine cwa_finset_sum _ (fun q _ => ?_)
    exact ((hcoordV p).mul (hcoordW q)).mul (hric p q)
  refine hsumcont.congr_of_eventuallyEq ?_ ?_
  · have hgnhds : chartLeviCivitaGoodSet (I := I) α ∈ nhds ((Φ_fam s₀ : M → M) x) :=
      (chartLeviCivitaGoodSet_isOpen (I := I) α).mem_nhds hgood0
    have hpg : (fun s : ℝ => (Φ_fam s : M → M) x) ⁻¹' chartLeviCivitaGoodSet (I := I) α
        ∈ nhdsWithin s₀ (Set.Ico 0 T) :=
      horbit.preimage_mem_nhdsWithin hgnhds
    filter_upwards [hpg] with s hg
    exact hsum s hg
  · exact hsum s₀ hgood0

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricci_continuous_in_metric_time
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ) (x : M) (v w : TangentSpace I x)
    (hC2 : ∀ (α : M) (y : M), y ∈ chartLeviCivitaGoodSet (I := I) α →
      ∀ i j : Fin (Module.finrank ℝ E), ∀ k : ℕ, k ≤ 2 →
        ContinuousOn
          (fun s : ℝ => iteratedFDeriv ℝ k
            (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT s) α i j)
            (extChartAt I α y))
          (Set.Icc 0 T)) :
    ContinuousOn (fun s : ℝ => ricciTensor (I := I) (g_DT s) x v w) (Set.Icc 0 T) := by
  classical
  open RicciContinuityInMetric in
  have hxgood : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hx_int : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hxgood
  have hx_base : ((extChartAt I x).symm (extChartAt I x x)) ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [(extChartAt I x).left_inv (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hxgood)]
    exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hxgood
  have h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT t) x a b)
        (extChartAt I x x)) (Set.Icc 0 T) :=
    fun a b => hC2 x x hxgood a b 0 (by norm_num)
  have h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT t) x a b)
        (extChartAt I x x)) (Set.Icc 0 T) :=
    fun a b => hC2 x x hxgood a b 1 (by norm_num)
  have h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT t) x a b)
        (extChartAt I x x)) (Set.Icc 0 T) :=
    fun a b => hC2 x x hxgood a b 2 (by norm_num)
  have hbridge : ∀ t : ℝ,
      ricciTensor (I := I) (g_DT t) x v w =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) k *
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) i *
              chartRicciTensor (I := I) (g_DT t) x i k (extChartAt I x x) := by
    intro t
    exact ricciTensor_eq_chartRicciSwap_of_basis_identity (I := I) (g_DT t) x
      (chartRiemannBasisIdentity_holds (I := I) (g_DT t) x) v w
  rw [show (fun s : ℝ => ricciTensor (I := I) (g_DT s) x v w)
        = fun s : ℝ => ∑ i : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) k *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) i *
                chartRicciTensor (I := I) (g_DT s) x i k (extChartAt I x x) from by
    funext s; exact hbridge s]
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  refine continuousOn_finsetSum _ (fun k _ => ?_)
  refine ContinuousOn.fun_mul continuousOn_const ?_
  exact chartRicciTensor_continuous_of_hC2 (I := I) g_DT x i k hx_int (Set.Icc 0 T)
    hx_base h0 h1 h2

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem chartRicci_jointContinuousOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (Sp : Set (ℝ × M))
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (i k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      chartRicciTensor (I := I) (g_DT q.1) α i k (extChartAt I α q.2)) Sp :=
  JointRicciContinuity.jointRicci_continuousOn g_DT α Sp hgood h0 h1 h2 i k

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem chartRiemann_jointContinuousOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (Sp : Set (ℝ × M))
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (i j k r : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      chartRiemannTensor (I := I) (g_DT q.1) α i j k r (extChartAt I α q.2)) Sp :=
  JointRicciContinuity.jointRiemann_continuousOn g_DT α Sp hgood h0 h1 h2 i j k r

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciChartFrameComp_jointContinuousOn [I.Boundaryless]
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (Sp : Set (ℝ × M))
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun q : ℝ × M =>
      ricciTensor (I := I) (g_DT q.1) q.2
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i q.2)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j q.2)) Sp :=
  (chartRicci_jointContinuousOn g_DT α Sp hgood h0 h1 h2 i j).congr
    (fun q hq => ricciTensor_chartBasisVec_alpha_eq (I := I) (g_DT q.1) α i j (hgood q hq))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [SigmaCompactSpace M] in
theorem chartScalar_jointContinuousOn [I.Boundaryless]
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (Sp : Set (ℝ × M))
    (hgood : ∀ q ∈ Sp, q.2 ∈ chartLeviCivitaGoodSet (I := I) α)
    (h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 0
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 1
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp)
    (h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun q : ℝ × M => iteratedFDeriv ℝ 2
        (chartGramOnE (I := I) (g_DT q.1) α a b) (extChartAt I α q.2)) Sp) :
    ContinuousOn (fun q : ℝ × M => metricScalarAt (I := I) (g_DT q.1) q.2) Sp := by
  refine (?_ : ContinuousOn (fun q : ℝ × M =>
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2) *
          ricciTensor (I := I) (g_DT q.1) q.2
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i q.2)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j q.2)) Sp).congr
    (fun q hq => metricScalar_chartTrace_eq (I := I) (g_DT q.1) α (hgood q hq))
  refine continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ => ?_))
  exact (JointRicciContinuity.jointInvGram_continuousOn g_DT α Sp hgood
      (fun a b => JointRicciContinuity.jointGram_continuousOn g_DT α Sp h0 a b) i j).mul
    (ricciChartFrameComp_jointContinuousOn (I := I) g_DT α Sp hgood h0 h1 h2 i j)

open RicciContinuityInMetric
  DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients in
omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lieDeriv_deTurckVF_continuous_in_metric_time
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (x : M) (v w : TangentSpace I x)
    (hC2 : ∀ (α : M) (y : M), y ∈ chartLeviCivitaGoodSet (I := I) α →
      ∀ i j : Fin (Module.finrank ℝ E), ∀ k : ℕ, k ≤ 2 →
        ContinuousOn
          (fun s : ℝ => iteratedFDeriv ℝ k
            (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT s) α i j)
            (extChartAt I α y))
          (Set.Icc 0 T)) :
    ContinuousOn (fun s : ℝ =>
      lieDerivMetric (I := I) (g_DT s)
        (deTurckVF (I := I) (g_DT s) g_bg) x v w) (Set.Icc 0 T) := by
  classical
  have hxgood : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hx_int : extChartAt I x x ∈ interior ((extChartAt I x).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hxgood
  have hx_base : ((extChartAt I x).symm (extChartAt I x x)) ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [(extChartAt I x).left_inv (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hxgood)]
    exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hxgood
  have h0 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 0
        (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT t) x a b)
        (extChartAt I x x)) (Set.Icc 0 T) :=
    fun a b => hC2 x x hxgood a b 0 (by norm_num)
  have h1 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 1
        (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT t) x a b)
        (extChartAt I x x)) (Set.Icc 0 T) :=
    fun a b => hC2 x x hxgood a b 1 (by norm_num)
  have h2 : ∀ a b : Fin (Module.finrank ℝ E),
      ContinuousOn (fun t : ℝ => iteratedFDeriv ℝ 2
        (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT t) x a b)
        (extChartAt I x x)) (Set.Icc 0 T) :=
    fun a b => hC2 x x hxgood a b 2 (by norm_num)
  have hbridge : ∀ t : ℝ,
      lieDerivMetric (I := I) (g_DT t)
          (deTurckVF (I := I) (g_DT t) g_bg) x v w =
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) i *
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) j *
              chartLieDeTurckComp (I := I) (g_DT t) g_bg x i j (extChartAt I x x) := by
    intro t
    rw [lieDerivMetric_apply]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [lieDerivMetricMatrix_def_chart,
      chartLieDerivMetricMatrix_deTurckVF_eq_chartLieDeTurckComp (I := I) (g_DT t) g_bg x i j
        hxgood]
  rw [show (fun s : ℝ =>
        lieDerivMetric (I := I) (g_DT s)
          (deTurckVF (I := I) (g_DT s) g_bg) x v w)
        = fun s : ℝ => ∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr v) i *
                ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr w) j *
                chartLieDeTurckComp (I := I) (g_DT s) g_bg x i j (extChartAt I x x) from by
    funext s; exact hbridge s]
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  refine continuousOn_finsetSum _ (fun j _ => ?_)
  refine ContinuousOn.fun_mul continuousOn_const ?_
  exact chartLieDeTurckComp_continuous_of_hC2 (I := I) g_DT g_bg x i j hx_int (Set.Icc 0 T)
    hx_base h0 h1 h2

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/GaugeRecovery/RicciContinuityInMetricTime.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/ConjugatingFlow/Variation.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.PDE.DeTurck

open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma covDerivAlong_locality
    (g : SmoothRiemannianMetric I M) (γ₁ γ₂ : ℝ → M)
    (V₁ : ∀ s, TangentSpace I (γ₁ s)) (V₂ : ∀ s, TangentSpace I (γ₂ s)) (t : ℝ)
    (hfoot : γ₁ t = γ₂ t)
    (hγ₁ : ContinuousAt γ₁ t)
    (htot : (fun s => (TotalSpace.mk' E (γ₁ s) (V₁ s) : TangentBundle I M)) =ᶠ[𝓝 t]
      (fun s => (TotalSpace.mk' E (γ₂ s) (V₂ s) : TangentBundle I M))) :
    covDerivAlong (I := I) g γ₁ V₁ t = covDerivAlong (I := I) g γ₂ V₂ t := by
  set α : M := γ₁ t with hα
  have hbase₀ : α ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hopen : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
    (trivializationAt E (TangentSpace I) α).open_baseSet
  have hpre : γ₁ ⁻¹' (trivializationAt E (TangentSpace I) α).baseSet ∈ 𝓝 t :=
    hγ₁.preimage_mem_nhds (hopen.mem_nhds hbase₀)
  have hcurve_eq : γ₁ =ᶠ[𝓝 t] γ₂ := by
    filter_upwards [htot] with s hs
    exact congrArg (fun p : TangentBundle I M => p.proj) hs
  have hcurve : chartCurve (I := I) α γ₁ =ᶠ[𝓝 t] chartCurve (I := I) α γ₂ := by
    filter_upwards [hcurve_eq] with s hs
    rw [chartCurve_def, chartCurve_def, hs]
  have hrep : chartRepAt (I := I) γ₁ V₁ t =ᶠ[𝓝 t] chartRepAt (I := I) γ₂ V₂ t := by
    have hpre₂ : γ₂ ⁻¹' (trivializationAt E (TangentSpace I) α).baseSet ∈ 𝓝 t := by
      filter_upwards [hpre, hcurve_eq] with s hs hseq
      simp only [Set.mem_preimage] at hs ⊢; rwa [← hseq]
    filter_upwards [htot, hpre, hpre₂] with s hs hsmem hsmem₂
    simp only [Set.mem_preimage] at hsmem hsmem₂
    have h1 : chartRepAt (I := I) γ₁ V₁ t s
        = ((trivializationAt E (TangentSpace I) α) (TotalSpace.mk' E (γ₁ s) (V₁ s))).2 := by
      rw [chartRepAt_apply, ← hα,
        (trivializationAt E (TangentSpace I) α).continuousLinearMapAt_apply (R := ℝ),
        (trivializationAt E (TangentSpace I) α).coe_linearMapAt_of_mem hsmem]
    have h2 : chartRepAt (I := I) γ₂ V₂ t s
        = ((trivializationAt E (TangentSpace I) α) (TotalSpace.mk' E (γ₂ s) (V₂ s))).2 := by
      rw [chartRepAt_apply, ← hfoot,
        (trivializationAt E (TangentSpace I) α).continuousLinearMapAt_apply (R := ℝ),
        (trivializationAt E (TangentSpace I) α).coe_linearMapAt_of_mem hsmem₂]
    rw [h1, h2, hs]
  rw [covDerivAlong_def, covDerivAlong_def, chartCovDerivAlong_def, chartCovDerivAlong_def]
  rw [← hfoot, ← hα]
  congr 1
  rw [hrep.deriv_eq, hrep.eq_of_nhds, hcurve.deriv_eq, hcurve.eq_of_nhds]

private noncomputable def flowTimeRetract (t δ w : ℝ) (s : ℝ) : ℝ :=
  t + (s - t) * (1 - Real.smoothTransition ((s - t - δ) / w))
    * (1 - Real.smoothTransition ((t - δ - s) / w))

private lemma flowTimeRetract_contDiff (t δ w : ℝ) :
    ContDiff ℝ ∞ (flowTimeRetract t δ w) := by
  unfold flowTimeRetract
  have h1 : ContDiff ℝ ∞ (fun s : ℝ => (1 : ℝ) - Real.smoothTransition ((s - t - δ) / w)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  have h2 : ContDiff ℝ ∞ (fun s : ℝ => (1 : ℝ) - Real.smoothTransition ((t - δ - s) / w)) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  exact contDiff_const.add (((contDiff_id.sub contDiff_const).mul h1).mul h2)

private lemma flowTimeRetract_eq_self (t δ w : ℝ) (hw : 0 < w) {s : ℝ}
    (hs : s ∈ Set.Icc (t - δ) (t + δ)) :
    flowTimeRetract t δ w s = s := by
  obtain ⟨hs1, hs2⟩ := hs
  unfold flowTimeRetract
  have hL : Real.smoothTransition ((s - t - δ) / w) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hw)
  have hR : Real.smoothTransition ((t - δ - s) / w) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hw)
  rw [hL, hR]; ring

private lemma flowTimeRetract_abs_le (t δ w : ℝ) (hδ : 0 ≤ δ) (hw : 0 < w) (s : ℝ) :
    |flowTimeRetract t δ w s - t| ≤ δ + w := by
  unfold flowTimeRetract
  rw [add_sub_cancel_left]
  by_cases hin : s ∈ Set.Icc (t - δ - w) (t + δ + w)
  · obtain ⟨hin1, hin2⟩ := hin
    have hf1 : (1 : ℝ) - Real.smoothTransition ((s - t - δ) / w) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by linarith [Real.smoothTransition.le_one ((s - t - δ) / w)],
        by linarith [Real.smoothTransition.nonneg ((s - t - δ) / w)]⟩
    have hf2 : (1 : ℝ) - Real.smoothTransition ((t - δ - s) / w) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by linarith [Real.smoothTransition.le_one ((t - δ - s) / w)],
        by linarith [Real.smoothTransition.nonneg ((t - δ - s) / w)]⟩
    rw [abs_mul, abs_mul]
    have hb1 : |(1 : ℝ) - Real.smoothTransition ((s - t - δ) / w)| ≤ 1 := by
      rw [abs_of_nonneg hf1.1]; exact hf1.2
    have hb2 : |(1 : ℝ) - Real.smoothTransition ((t - δ - s) / w)| ≤ 1 := by
      rw [abs_of_nonneg hf2.1]; exact hf2.2
    have hsdt : |s - t| ≤ δ + w := by rw [abs_le]; constructor <;> linarith
    calc |s - t| * |(1 : ℝ) - Real.smoothTransition ((s - t - δ) / w)|
            * |(1 : ℝ) - Real.smoothTransition ((t - δ - s) / w)|
        ≤ (δ + w) * 1 * 1 := by
          apply mul_le_mul (mul_le_mul hsdt hb1 (abs_nonneg _) (by linarith)) hb2 (abs_nonneg _)
          positivity
      _ = δ + w := by ring
  · rw [Set.mem_Icc, not_and_or] at hin
    have hzero : (s - t) * (1 - Real.smoothTransition ((s - t - δ) / w))
        * (1 - Real.smoothTransition ((t - δ - s) / w)) = 0 := by
      rcases hin with h | h
      · have hlt : s < t - δ - w := lt_of_not_ge h
        have : Real.smoothTransition ((t - δ - s) / w) = 1 := by
          apply Real.smoothTransition.one_of_one_le
          rw [le_div_iff₀ hw]; linarith
        rw [this]; ring
      · have hlt : t + δ + w < s := lt_of_not_ge h
        have : Real.smoothTransition ((s - t - δ) / w) = 1 := by
          apply Real.smoothTransition.one_of_one_le
          rw [le_div_iff₀ hw]; linarith
        rw [this]; ring
    rw [hzero, abs_zero]; linarith

private lemma flowTimeRetract_mem_Ioo (t T δ w : ℝ) (hδ : 0 ≤ δ) (hw : 0 < w)
    (hlo : 0 < t - (δ + w)) (hhi : t + (δ + w) < T) (s : ℝ) :
    flowTimeRetract t δ w s ∈ Set.Ioo (0 : ℝ) T := by
  have h := flowTimeRetract_abs_le t δ w hδ hw s
  rw [abs_le] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private noncomputable def chartLineCurve (x : M) (v : TangentSpace I x) (δ : ℝ) : ℝ → M :=
  fun r => (extChartAt I x).symm
    (extChartAt I x x + (reparam δ r) • tangentSpaceModelContinuousLinearEquiv (I := I) x v)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma exists_chartLineCurve_global
    (x : M) (v : TangentSpace I x) :
    ∃ δ : ℝ, 0 < δ ∧
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (chartLineCurve (I := I) x v δ) ∧
      chartLineCurve (I := I) x v δ 0 = x ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) I (chartLineCurve (I := I) x v δ) 0
        (tangentLinearMapOfModel (I := 𝓘(ℝ, ℝ)) (I' := I)
          (x := 0) (y := chartLineCurve (I := I) x v δ 0)
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (tangentSpaceModelContinuousLinearEquiv (I := I) x v))) := by
  classical
  set φ : E := extChartAt I x x with hφ
  set vE : E := tangentSpaceModelContinuousLinearEquiv (I := I) x v with hvE
  set L : ℝ → E := fun t : ℝ => φ + t • vE with hL
  have hLcont : Continuous L := by fun_prop
  have hL0 : L 0 = φ := by simp [hL]
  have htgt : (extChartAt I x).target ∈ 𝓝 φ := by
    rw [hφ]; exact extChartAt_target_mem_nhds x
  have hpre : L ⁻¹' (extChartAt I x).target ∈ 𝓝 (0 : ℝ) := by
    have := hLcont.continuousAt (x := (0 : ℝ))
    rw [ContinuousAt, hL0] at this
    exact this htgt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hcurve : chartLineCurve (I := I) x v ε =
      fun r : ℝ => (extChartAt I x).symm (φ + (reparam ε r) • vE) := by
    funext r
    simp only [chartLineCurve, hφ, hvE]
  refine ⟨ε, hε, ?_, ?_, ?_⟩
  · have hreparam : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun r : ℝ => φ + (reparam ε r) • vE) := by
      rw [contMDiff_iff_contDiff]
      have : ContDiff ℝ ∞ (fun r : ℝ => φ + (reparam ε r) • vE) :=
        contDiff_const.add ((contDiff_reparam ε).smul contDiff_const)
      simpa using this
    have hmaps : ∀ r : ℝ, (fun r : ℝ => φ + (reparam ε r) • vE) r ∈ (extChartAt I x).target := by
      intro r
      have hin : (reparam ε r) ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact abs_reparam_lt ε hε r
      have := hball hin
      simpa [hL] using this
    have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I x).symm (extChartAt I x).target :=
      contMDiffOn_extChartAt_symm (n := (∞ : WithTop ℕ∞)) x
    have hcomp := hsymm.comp_contMDiff hreparam hmaps
    rw [hcurve]
    exact hcomp
  · simp [chartLineCurve, reparam_zero]
  · have hLine : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => φ + (reparam ε r) • vE) 0
        (modelLinearMapToTangent
          (A := (1 : ℝ →L[ℝ] ℝ).smulRight vE)) := by
      have hrd : HasDerivAt (reparam ε) 1 0 := hasDerivAt_reparam_zero ε hε
      have hsmul : HasDerivAt (fun r : ℝ => (reparam ε r) • vE) ((1 : ℝ) • vE) 0 := by
        have := hrd.smul_const vE
        simpa using this
      have hadd0 : HasDerivAt (fun r : ℝ => φ + (reparam ε r) • vE) (0 + (1 : ℝ) • vE) 0 :=
        (hasDerivAt_const (0 : ℝ) φ).add hsmul
      rw [zero_add, one_smul] at hadd0
      exact HasFDerivAt.hasMFDerivAt_model hadd0.hasFDerivAt
    have hsymmD : HasMFDerivAt 𝓘(ℝ, E) I (extChartAt I x).symm φ
        (tangentLinearMapOfModel (I := 𝓘(ℝ, E)) (I' := I)
          (x := φ) (y := (extChartAt I x).symm φ) (ContinuousLinearMap.id ℝ E)) := by
      have hmem : φ ∈ (extChartAt I x).target := by rw [hφ]; exact mem_extChartAt_target x
      have hdiff : MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I x).symm univ φ := by
        have := mdifferentiableWithinAt_extChartAt_symm (I := I) (x := x) hmem
        rwa [I.range_eq_univ] at this
      have heq : tangentLinearMapToModel
          (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm univ φ) =
          ContinuousLinearMap.id ℝ E := by
        rw [hφ, ← I.range_eq_univ]
        have hraw := mfderivWithin_range_extChartAt_symm (I := I) (x := x)
        exact congrArg tangentLinearMapToModel hraw
      have heqNative : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm univ φ =
          tangentLinearMapOfModel (I := 𝓘(ℝ, E)) (I' := I)
            (x := φ) (y := (extChartAt I x).symm φ) (ContinuousLinearMap.id ℝ E) := by
        apply tangentLinearMapToModel_injective
        rw [heq, tangentLinearMapToModel_ofModel]
      rw [← hasMFDerivWithinAt_univ]
      exact heqNative ▸ hdiff.hasMFDerivWithinAt
    have hLine0 : (fun r : ℝ => φ + (reparam ε r) • vE) 0 = φ := by
      simp [reparam_zero]
    have hcomp := (hLine0.symm ▸ hsymmD).comp (f := fun r : ℝ => φ + (reparam ε r) • vE) 0 hLine
    rw [Function.comp_def] at hcomp
    have hmap :
        (tangentLinearMapOfModel (I := 𝓘(ℝ, E)) (I' := I)
          (x := (fun r : ℝ => φ + (reparam ε r) • vE) 0)
          (y := (extChartAt I x).symm ((fun r : ℝ => φ + (reparam ε r) • vE) 0))
          (ContinuousLinearMap.id ℝ E)).comp
            (modelLinearMapToTangent
              (A := (1 : ℝ →L[ℝ] ℝ).smulRight vE)) =
          tangentLinearMapOfModel (I := 𝓘(ℝ, ℝ)) (I' := I)
            (x := 0)
            (y := (extChartAt I x).symm ((fun r : ℝ => φ + (reparam ε r) • vE) 0))
            ((1 : ℝ →L[ℝ] ℝ).smulRight vE) := by
      apply tangentLinearMapToModel_injective
      rw [tangentLinearMapToModel_comp, tangentLinearMapToModel_ofModel,
        tangentLinearMapToModel_modelLinearMapToTangent, ContinuousLinearMap.id_comp,
        tangentLinearMapToModel_ofModel]
    rw [hmap] at hcomp
    rw [hcurve]
    simpa [hLine0, hvE] using hcomp

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem flow_cov_variation
    (g : SmoothRiemannianMetric I M)
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hΦode : ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => (Φ_fam s : M → M) x)
        (Set.Ici (0 : ℝ)) t
        ((tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, ℝ)) t).toContinuousLinearMap.smulRight
            (-(X t ((Φ_fam t : M → M) x)))))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) T) (x : M) (v : TangentSpace I x) :
    covDerivAlong (I := I) g (fun s : ℝ => (Φ_fam s : M → M) x)
        (fun s : ℝ => mfderiv I I (Φ_fam s : M → M) x v) t =
      -((LeviCivita (I := I) g) (X t : ∀ y : M, TangentSpace I y)
        ((Φ_fam t : M → M) x)
        (mfderiv I I (Φ_fam t : M → M) x v)) := by
  classical
  obtain ⟨ht0, htT⟩ := ht
  obtain ⟨δc, hδc, hcc_smooth, hcc0, hcc_velocity⟩ := exists_chartLineCurve_global (I := I) x v
  set cc : ℝ → M := chartLineCurve (I := I) x v δc with hcc_def
  have h8le : ((8 : ℕ) : WithTop ℕ∞) ≤ ∞ := by
    show ((8 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr (le_top : ((8 : ℕ) : ℕ∞) ≤ ⊤)
  have hcc_mderiv : mfderiv 𝓘(ℝ, ℝ) I cc 0
      (constantModelVectorField (1 : ℝ) 0) = v := by
    rw [hcc_velocity.mfderiv]
    rw [hcc0]
    simp [tangentLinearMapOfModel, constantModelVectorField]
  have hcc_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I cc 0 :=
    hcc_smooth.contMDiffAt.mdifferentiableAt (by simp)
  set η : ℝ := min t (T - t) / 4 with hη_def
  have hη_pos : 0 < η := by
    rw [hη_def]; have : 0 < min t (T - t) := lt_min ht0 (by linarith); positivity
  have hsum_lt : η + η < min t (T - t) := by
    rw [hη_def]; have : 0 < min t (T - t) := lt_min ht0 (by linarith); linarith
  have hlo : 0 < t - (η + η) := by
    have := lt_of_lt_of_le hsum_lt (min_le_left _ _); linarith
  have hhi : t + (η + η) < T := by
    have := lt_of_lt_of_le hsum_lt (min_le_right _ _); linarith
  set ρ : ℝ → ℝ := flowTimeRetract t η η with hρ_def
  have hρ_mem : ∀ s : ℝ, ρ s ∈ Set.Ioo (0 : ℝ) T := fun s =>
    flowTimeRetract_mem_Ioo t T η η (le_of_lt hη_pos) hη_pos hlo hhi s
  have hρ_eq : ∀ s ∈ Set.Icc (t - η) (t + η), ρ s = s := fun s hs =>
    flowTimeRetract_eq_self t η η hη_pos hs
  have hρt : ρ t = t := hρ_eq t ⟨by linarith, by linarith⟩
  have hρ_nhds : (fun s : ℝ => ρ s) =ᶠ[𝓝 t] (fun s : ℝ => s) := by
    have hmem : Set.Icc (t - η) (t + η) ∈ 𝓝 t :=
      Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [hmem] with s hs using hρ_eq s hs
  have hρ_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ρ := by
    rw [contMDiff_iff_contDiff]; exact flowTimeRetract_contDiff t η η
  set Gg : ℝ → ℝ → M := fun s r => (Φ_fam (ρ s) : M → M) (cc r) with hGg_def
  have hGg_var : IsSmoothVariation (I := I) Gg := by
    have hρ8 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (8 : ℕ) ρ := hρ_smooth.of_le h8le
    have hcc8 : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) cc := hcc_smooth.of_le h8le
    have hinner : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) (8 : ℕ)
        (fun p : ℝ × ℝ => (ρ p.1, cc p.2)) :=
      (hρ8.comp contMDiff_fst).prodMk (hcc8.comp contMDiff_snd)
    have hmaps : ∀ p : ℝ × ℝ, (ρ p.1, cc p.2) ∈ Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) :=
      fun p => ⟨hρ_mem p.1, Set.mem_univ _⟩
    have hjoint8 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I (8 : ℕ)
        (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) :=
      hjoint.of_le h8le
    have hcomp := hjoint8.comp_contMDiff hinner hmaps
    exact (hcomp : ContMDiff _ _ _ _)
  have hchain : ∀ u : ℝ,
      mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => (Φ_fam u : M → M) (cc w)) 0
        (constantModelVectorField (1 : ℝ) 0)
        = mfderiv I I (Φ_fam u : M → M) x v := by
    intro u
    have hg : MDifferentiableAt I I (Φ_fam u : M → M) (cc 0) :=
      (((Φ_fam u).contMDiff).contMDiffAt).mdifferentiableAt (by simp)
    have hcompeq : (fun w : ℝ => (Φ_fam u : M → M) (cc w)) = (Φ_fam u : M → M) ∘ cc := rfl
    rw [hcompeq, mfderiv_comp 0 hg hcc_mdiff, ContinuousLinearMap.comp_apply,
      hcc_mderiv, hcc0]
  have horbit_nhds : ∀ r : ℝ,
      (fun w : ℝ => Gg w r) =ᶠ[𝓝 t] (fun w : ℝ => (Φ_fam w : M → M) (cc r)) := by
    intro r
    filter_upwards [hρ_nhds] with w hw
    simp only [hGg_def]
    rw [hw]
  have hsec : ∀ r : ℝ,
      mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => Gg w r) t
        (constantModelVectorField (1 : ℝ) t)
        = -(X t ((Φ_fam t : M → M) (cc r))) := by
    intro r
    have hbase : Gg t r = (Φ_fam t : M → M) (cc r) :=
      (horbit_nhds r).eq_of_nhds
    rw [(horbit_nhds r).mfderiv_eq]
    have hmf : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun w : ℝ => (Φ_fam w : M → M) (cc r)) t
        ((tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, ℝ)) t).toContinuousLinearMap.smulRight
            (-(X t ((Φ_fam t : M → M) (cc r))))) :=
      (hΦode (cc r) t ⟨ht0, htT⟩).hasMFDerivAt (Ici_mem_nhds ht0)
    rw [hmf.mfderiv, hbase, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
    simp [constantModelVectorField, tangentSpaceCast]
  have hGg0 : ∀ s : ℝ, Gg s 0 = (Φ_fam (ρ s) : M → M) x := by
    intro s; simp only [hGg_def]; rw [hcc0]
  have hbundle : ∀ u : ℝ,
      (TotalSpace.mk' E ((Φ_fam u : M → M) (cc 0))
          (mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => (Φ_fam u : M → M) (cc w)) 0
            (constantModelVectorField (1 : ℝ) 0))
          : TangentBundle I M)
        = TotalSpace.mk' E ((Φ_fam u : M → M) x) (mfderiv I I (Φ_fam u : M → M) x v) := by
    intro u
    have hbase : (Φ_fam u : M → M) (cc 0) = (Φ_fam u : M → M) x := by rw [hcc0]
    rw [hchain u, hbase]
  have hcomm := commute_ds_dt_intrinsic_shifted (I := I) g Gg hGg_var 0
  have hcomm_t := congrFun hcomm t
  have hfoot_t : Gg t 0 = (Φ_fam t : M → M) x := by rw [hGg0 t, hρt]
  have hL : covDerivAlong (I := I) g (fun s' : ℝ => Gg s' 0)
        (fun s' : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => Gg s' w) 0
          (constantModelVectorField (1 : ℝ) 0)) t
      = covDerivAlong (I := I) g (fun s' : ℝ => (Φ_fam s' : M → M) x)
        (fun s' : ℝ => mfderiv I I (Φ_fam s' : M → M) x v) t := by
    refine covDerivAlong_locality (I := I) g (fun s' : ℝ => Gg s' 0)
      (fun s' : ℝ => (Φ_fam s' : M → M) x) _ _ t hfoot_t ?_ ?_
    · have hslice : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (fun s' : ℝ => Gg s' 0) :=
        (hGg_var : ContMDiff _ _ _ _).comp (f := fun s' : ℝ => (s', (0 : ℝ)))
          (contMDiff_id.prodMk contMDiff_const)
      exact hslice.continuous.continuousAt
    · filter_upwards [hρ_nhds] with s' hs'
      have hslice : (fun w : ℝ => Gg s' w) = (fun w : ℝ => (Φ_fam s' : M → M) (cc w)) := by
        funext w; simp only [hGg_def]; rw [hs']
      have hpt : Gg s' 0 = (Φ_fam s' : M → M) (cc 0) := by simp only [hGg_def, hs']
      calc (TotalSpace.mk' E (Gg s' 0)
              (mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => Gg s' w) 0
                (constantModelVectorField (1 : ℝ) 0)) : TangentBundle I M)
          = TotalSpace.mk' E ((Φ_fam s' : M → M) (cc 0))
              (mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => (Φ_fam s' : M → M) (cc w)) 0
                (constantModelVectorField (1 : ℝ) 0)) :=
            congrArg (fun g : ℝ → M =>
              (TotalSpace.mk' E (g 0) (mfderiv 𝓘(ℝ, ℝ) I g 0
                (constantModelVectorField (1 : ℝ) 0)) : TangentBundle I M)) hslice
        _ = TotalSpace.mk' E ((Φ_fam s' : M → M) x) (mfderiv I I (Φ_fam s' : M → M) x v) :=
            hbundle s'
  have hR : covDerivAlong (I := I) g (fun r : ℝ => Gg t r)
        (fun r : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => Gg w r) t
          (constantModelVectorField (1 : ℝ) t)) 0
      = -((LeviCivita (I := I) g) (X t : ∀ y : M, TangentSpace I y)
        ((Φ_fam t : M → M) x)
        (mfderiv I I (Φ_fam t : M → M) x v)) := by
    have hRb : ∀ r : ℝ, Gg t r = (Φ_fam t : M → M) (cc r) := by
      intro r; simp only [hGg_def, hρt]
    have hstep1 : covDerivAlong (I := I) g (fun r : ℝ => Gg t r)
          (fun r : ℝ => mfderiv 𝓘(ℝ, ℝ) I (fun w : ℝ => Gg w r) t
            (constantModelVectorField (1 : ℝ) t)) 0
        = covDerivAlong (I := I) g (fun r : ℝ => (Φ_fam t : M → M) (cc r))
          (fun r : ℝ => -(X t ((Φ_fam t : M → M) (cc r)))) 0 := by
      refine covDerivAlong_locality (I := I) g (fun r : ℝ => Gg t r)
        (fun r : ℝ => (Φ_fam t : M → M) (cc r)) _ _ 0 (hRb 0) ?_ ?_
      · have hslice : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (fun r : ℝ => Gg t r) :=
          (hGg_var : ContMDiff _ _ _ _).comp (f := fun r : ℝ => (t, r))
            (contMDiff_const.prodMk contMDiff_id)
        exact hslice.continuous.continuousAt
      · filter_upwards with r
        rw [hsec r, hRb r]
    rw [hstep1]
    have hneg : (fun r : ℝ => -(X t ((Φ_fam t : M → M) (cc r))))
        = (fun r : ℝ => (-1 : ℝ) • X t ((Φ_fam t : M → M) (cc r))) := by
      funext r; rw [neg_one_smul]
    rw [hneg, covDerivAlong_smul]
    have hleaf5 : covDerivAlong (I := I) g
          (fun r : ℝ => (Φ_fam t : M → M) (cc r))
          (fun r : ℝ => X t ((Φ_fam t : M → M) (cc r))) 0
        = (LeviCivita (I := I) g) (X t : ∀ y : M, TangentSpace I y)
          ((Φ_fam t : M → M) (cc 0))
          (mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ => (Φ_fam t : M → M) (cc r)) 0
            (constantModelVectorField (1 : ℝ) 0)) := by
      have hγsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun r : ℝ => (Φ_fam t : M → M) (cc r)) :=
        ((Φ_fam t).contMDiff).comp hcc_smooth
      exact covDerivAlong_restrict_eq_leviCivita (I := I) g
        (fun r : ℝ => (Φ_fam t : M → M) (cc r))
        (X t : ∀ y : M, TangentSpace I y) 0 hγsmooth
        (X t).mdifferentiableAt
    rw [hleaf5, hchain t, hcc0]
    rw [neg_one_smul]
  exact hL.symm.trans (hcomm_t.trans hR)

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M] [SigmaCompactSpace M] in
theorem conjugating_flow_covariant_variational_eq
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hΦode : ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => (Φ_fam s : M → M) x)
        (Set.Ici (0 : ℝ)) t
        ((tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, ℝ)) t).toContinuousLinearMap.smulRight
            (-(deTurckVF (I := I) (g_DT t) g_bg ((Φ_fam t : M → M) x)))))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) T) (x : M) (v : TangentSpace I x) :
    covDerivAlong (I := I) (g_DT t) (fun s : ℝ => (Φ_fam s : M → M) x)
        (fun s : ℝ => mfderiv I I (Φ_fam s : M → M) x v) t =
      -((LeviCivita (I := I) (g_DT t))
        (fun y : M => deTurckVF (I := I) (g_DT t) g_bg y)
        ((Φ_fam t : M → M) x)
        (mfderiv I I (Φ_fam t : M → M) x v)) := by
  exact flow_cov_variation (I := I) (g_DT t)
    (fun s => deTurckVF (I := I) (g_DT s) g_bg) T Φ_fam hΦode hjoint t ht x v

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/ConjugatingFlow/Variation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/ConjugatingFlow/CutoffExtension.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

namespace CutoffExtension

noncomputable def cutoffEta (a b δ : ℝ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - (a - 2 * δ)) / δ) *
    Real.smoothTransition (((b + 2 * δ) - s) / δ)

theorem cutoffEta_contDiff (a b δ : ℝ) : ContDiff ℝ ∞ (cutoffEta a b δ) := by
  unfold cutoffEta
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem cutoffEta_eq_one (a b δ s : ℝ) (hδ : 0 < δ) (hs : s ∈ Set.Ioo (a - δ) (b + δ)) :
    cutoffEta a b δ s = 1 := by
  obtain ⟨hs1, hs2⟩ := hs
  unfold cutoffEta
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ hδ]; linarith
  · rw [le_div_iff₀ hδ]; linarith

theorem cutoffEta_mem_Icc_of_ne_zero (a b δ s : ℝ) (hδ : 0 < δ)
    (hs : cutoffEta a b δ s ≠ 0) : s ∈ Set.Icc (a - 2 * δ) (b + 2 * δ) := by
  unfold cutoffEta at hs
  refine ⟨?_, ?_⟩
  · by_contra h
    have hlt : s < a - 2 * δ := lt_of_not_ge h
    have hnum : s - (a - 2 * δ) < 0 := by linarith
    have hle : (s - (a - 2 * δ)) / δ ≤ 0 := (div_neg_of_neg_of_pos hnum hδ).le
    rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul] at hs
    exact hs rfl
  · by_contra h
    have hlt : b + 2 * δ < s := lt_of_not_ge h
    have hnum : (b + 2 * δ) - s < 0 := by linarith
    have hle : ((b + 2 * δ) - s) / δ ≤ 0 := (div_neg_of_neg_of_pos hnum hδ).le
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero] at hs
    exact hs rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [IsManifold I ∞ M] in
theorem cutoffEta_section_contMDiff (a b δ : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => cutoffEta a b δ q.1) :=
  (cutoffEta_contDiff a b δ).contMDiff.comp contMDiff_fst

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem smul_tangentMap_cmdwa
    (X : ℝ → ∀ x : M, TangentSpace I x) (η : ℝ → ℝ)
    {u : Set (ℝ × M)} {q₀ : ℝ × M}
    (hη : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => η q.1) u q₀)
    (hX : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)) u q₀) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (η q.1 • X q.1 q.2) : TangentBundle I M))
      u q₀ := by
  rw [Bundle.contMDiffWithinAt_totalSpace] at hX ⊢
  obtain ⟨hXproj, hXfib⟩ := hX
  refine ⟨hXproj, ?_⟩
  set e := trivializationAt E (TangentSpace I) (q₀.2) with he
  have hfib := hη.smul hXfib
  have hbase : ContinuousWithinAt (fun q : ℝ × M => q.2) u q₀ :=
    continuous_snd.continuousWithinAt
  have hmem : e.baseSet ∈ 𝓝 (q₀.2) :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' q₀.2)
  have hpre : (fun q : ℝ × M => q.2) ⁻¹' e.baseSet ∈ 𝓝[u] q₀ := hbase hmem
  refine hfib.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hpre] with x hx
    simpa using (e.linear ℝ hx).2 (η x.1) (X x.1 x.2)
  · simpa using
      (e.linear ℝ (FiberBundle.mem_baseSet_trivializationAt' q₀.2)).2 (η q₀.1) (X q₀.1 q₀.2)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] in
theorem smul_tangentMap_global
    (X : ℝ → ∀ x : M, TangentSpace I x) (η : ℝ → ℝ) (T : ℝ)
    (hηsm : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => η q.1))
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (htsupp : tsupport (fun q : ℝ × M => η q.1) ⊆
      Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (TotalSpace.mk' E q.2 (η q.1 • X q.1 q.2) : TangentBundle I M)) := by
  set U : Set (ℝ × M) := Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) with hU
  set V : Set (ℝ × M) := (tsupport (fun q : ℝ × M => η q.1))ᶜ with hV
  have hUopen : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hVopen : IsOpen V := (isClosed_tsupport _).isOpen_compl
  have honU : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (TotalSpace.mk' E q.2 (η q.1 • X q.1 q.2) : TangentBundle I M)) U :=
    fun q hq => smul_tangentMap_cmdwa X η (hηsm.contMDiffOn q hq) (hX q hq)
  have honV : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M =>
        (TotalSpace.mk' E q.2 (η q.1 • X q.1 q.2) : TangentBundle I M)) V := by
    have hzero : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M =>
          (TotalSpace.mk' E q.2 (0 : TangentSpace I q.2) : TangentBundle I M)) V :=
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := M))).comp
        contMDiff_snd).contMDiffOn
    refine hzero.congr ?_
    intro q hq
    have hη0 : η q.1 = 0 := by
      have hnotsupp : q ∉ Function.support (fun q : ℝ × M => η q.1) :=
        fun hc => hq (subset_tsupport _ hc)
      simpa [Function.mem_support] using hnotsupp
    simp [hη0]
  have hcover : U ∪ V = Set.univ := by
    refine Set.eq_univ_of_forall (fun q => ?_)
    by_cases h : q ∈ tsupport (fun q : ℝ × M => η q.1)
    · exact Or.inl (htsupp h)
    · exact Or.inr h
  exact contMDiff_of_contMDiffOn_union_of_isOpen honU honV hcover hUopen hVopen

end CutoffExtension

open CutoffExtension in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem interior_field_global_cutoff_extension
    (X_DT : ℝ → ∀ x : M, TangentSpace I x) (T : ℝ)
    (hint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X_DT q.1 q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    {a b : ℝ} (hab : 0 < a) (hbT : b < T) :
    ∃ (Xt : ℝ → ∀ x : M, TangentSpace I x) (δ : ℝ), 0 < δ ∧
      (∀ s ∈ Set.Ioo (a - δ) (b + δ), ∀ x : M, Xt s x = X_DT s x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (Xt q.1 q.2) : TangentBundle I M)) ∧
      AutonomizedFieldJointC1 (I := I) Xt := by
  set δ : ℝ := min a (T - b) / 3 with hδ_def
  have hTb : 0 < T - b := by linarith
  have hmin_pos : 0 < min a (T - b) := lt_min hab hTb
  have hle_a : min a (T - b) ≤ a := min_le_left _ _
  have hle_Tb : min a (T - b) ≤ T - b := min_le_right _ _
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have hlo : 0 < a - 2 * δ := by
    rw [hδ_def]
    have : 2 * (min a (T - b) / 3) ≤ 2 * (a / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith
  have hhi : b + 2 * δ < T := by
    rw [hδ_def]
    have : 2 * (min a (T - b) / 3) ≤ 2 * ((T - b) / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    linarith
  refine ⟨fun s x => cutoffEta a b δ s • X_DT s x, δ, hδ_pos, ?_, ?_, ?_⟩
  · intro s hs x
    simp only [cutoffEta_eq_one a b δ s hδ_pos hs, one_smul]
  · have hηsm : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => cutoffEta a b δ q.1) := cutoffEta_section_contMDiff a b δ
    have htsupp : tsupport (fun q : ℝ × M => cutoffEta a b δ q.1) ⊆
        Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) := by
      have hclosed : IsClosed (Set.Icc (a - 2 * δ) (b + 2 * δ) ×ˢ (Set.univ : Set M)) :=
        isClosed_Icc.prod isClosed_univ
      have hsupp_sub : Function.support (fun q : ℝ × M => cutoffEta a b δ q.1) ⊆
          Set.Icc (a - 2 * δ) (b + 2 * δ) ×ˢ (Set.univ : Set M) := by
        intro q hq
        rw [Function.mem_support] at hq
        exact ⟨cutoffEta_mem_Icc_of_ne_zero a b δ q.1 hδ_pos hq, Set.mem_univ _⟩
      refine (closure_minimal hsupp_sub hclosed).trans ?_
      refine Set.prod_mono (fun x hx => ?_) (subset_refl _)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact smul_tangentMap_global X_DT (cutoffEta a b δ) T hηsm hint htsupp
  · have hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M =>
          (TotalSpace.mk' E q.2 (cutoffEta a b δ q.1 • X_DT q.1 q.2) :
            TangentBundle I M)) := by
      have hηsm : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => cutoffEta a b δ q.1) := cutoffEta_section_contMDiff a b δ
      have htsupp : tsupport (fun q : ℝ × M => cutoffEta a b δ q.1) ⊆
          Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) := by
        have hclosed : IsClosed (Set.Icc (a - 2 * δ) (b + 2 * δ) ×ˢ (Set.univ : Set M)) :=
          isClosed_Icc.prod isClosed_univ
        have hsupp_sub : Function.support (fun q : ℝ × M => cutoffEta a b δ q.1) ⊆
            Set.Icc (a - 2 * δ) (b + 2 * δ) ×ˢ (Set.univ : Set M) := by
          intro q hq
          rw [Function.mem_support] at hq
          exact ⟨cutoffEta_mem_Icc_of_ne_zero a b δ q.1 hδ_pos hq, Set.mem_univ _⟩
        refine (closure_minimal hsupp_sub hclosed).trans ?_
        refine Set.prod_mono (fun x hx => ?_) (subset_refl _)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact smul_tangentMap_global X_DT (cutoffEta a b δ) T hηsm hint htsupp
    exact autonomizedFieldJointC1_of_contMDiff (fun s x => cutoffEta a b δ s • X_DT s x) hsm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem deturck_vf_autonomized_c1
    (Xt : ℝ → ∀ x : M, TangentSpace I x)
    (hXt : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (Xt q.1 q.2) : TangentBundle I M))) :
    AutonomizedFieldJointC1 (I := I) Xt :=
  autonomizedFieldJointC1_of_contMDiff Xt hXt

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/ConjugatingFlow/CutoffExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/ConjugatingFlow/Properties.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow.Pullback


variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem conjugating_flow_jointContMDiffOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hΦode : ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => (Φ_fam s : M → M) x)
        (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (-(deTurckVF (I := I) (g_DT t) g_bg ((Φ_fam t : M → M) x)))))
    (hfield_regularity : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
        : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) := by
  set Y : ℝ → ∀ x : M, TangentSpace I x :=
    fun s x => -(deTurckVF (I := I) (g_DT s) g_bg x) with hY_def
  have hint_Y : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (Y q.1 q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) := by
    have hYeq : (fun q : ℝ × M => (TotalSpace.mk' E q.2 (Y q.1 q.2) : TangentBundle I M))
        = (fun q : ℝ × M => (TotalSpace.mk' E q.2
            ((-1 : ℝ) • deTurckVF (I := I) (g_DT q.1) g_bg q.2) : TangentBundle I M)) := by
      funext q; simp only [hY_def, neg_one_smul]
    rw [hYeq]
    intro q hq
    exact CutoffExtension.smul_tangentMap_cmdwa
      (fun s x => (deTurckVF (I := I) (g_DT s) g_bg x : TangentSpace I x)) (fun _ => (-1 : ℝ))
      contMDiffWithinAt_const (hfield_regularity q hq)
  intro q₀ hq₀
  obtain ⟨ht₀_lo, ht₀_hi⟩ := hq₀.1
  obtain ⟨a, ha0, hat₀⟩ := exists_between ht₀_lo
  obtain ⟨b, ht₀b, hbT⟩ := exists_between ht₀_hi
  obtain ⟨Xt, δ, hδ, hXt_eq, hXt_cont, hXt_auto⟩ :=
    interior_field_global_cutoff_extension Y T hint_Y ha0 hbT
  obtain ⟨T', hT', Φ, hΦ_initial, hΦ_smooth, hΦ_bare⟩ :=
    global_flow_jointContMDiffOn_on_closed_manifold Xt hXt_cont q₀.1
  set c : ℝ := max (max (a - δ) (q₀.1 - T')) 0 with hc_def
  set d : ℝ := min (min (b + δ) (q₀.1 + T')) T with hd_def
  have hc_lt : c < q₀.1 := by
    rw [hc_def]
    refine max_lt (max_lt ?_ (by linarith)) ht₀_lo
    have : a - δ < a := by linarith
    linarith [hat₀]
  have hlt_d : q₀.1 < d := by
    rw [hd_def]
    refine lt_min (lt_min ?_ (by linarith)) ht₀_hi
    have : b < b + δ := by linarith
    linarith [ht₀b]
  have ht₀_cd : q₀.1 ∈ Set.Ioo c d := ⟨hc_lt, hlt_d⟩
  have hc_ge0 : 0 ≤ c := le_max_right _ _
  have hcd_aδ : Set.Ioo c d ⊆ Set.Ioo (a - δ) (b + δ) :=
    Set.Ioo_subset_Ioo (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_trans (min_le_left _ _) (min_le_left _ _))
  have hcd_T' : Set.Ioo c d ⊆ Set.Ioo (q₀.1 - T') (q₀.1 + T') :=
    Set.Ioo_subset_Ioo (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_trans (min_le_left _ _) (min_le_right _ _))
  have hcd_0T : Set.Ioo c d ⊆ Set.Ioo (0 : ℝ) T :=
    Set.Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  have hcd_Ici : Set.Ioo c d ⊆ Set.Ici (0 : ℝ) := fun s hs => le_of_lt (lt_of_le_of_lt hc_ge0 hs.1)
  have hident : ∀ y : M, ∀ s ∈ Set.Ioo c d,
      (Φ_fam s : M → M) y = Φ ((Φ_fam q₀.1 : M → M) y) s := by
    intro y
    have hflow : ∀ s ∈ Set.Ioo c d,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => (Φ_fam u : M → M) y) (Set.Ioo c d) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Xt s ((Φ_fam s : M → M) y))) := by
      intro s hs
      have heq : Xt s ((Φ_fam s : M → M) y) = -(deTurckVF (I := I) (g_DT s) g_bg
          ((Φ_fam s : M → M) y)) := by
        rw [hXt_eq s (hcd_aδ hs) ((Φ_fam s : M → M) y)]
      rw [heq]
      exact (hΦode y s (hcd_0T hs)).mono hcd_Ici
    have hflow' : ∀ s ∈ Set.Ioo c d,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => Φ ((Φ_fam q₀.1 : M → M) y) u)
          (Set.Ioo c d) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Xt s (Φ ((Φ_fam q₀.1 : M → M) y) s))) := fun s hs =>
      (hΦ_bare ((Φ_fam q₀.1 : M → M) y) s (hcd_T' hs)).hasMFDerivWithinAt.mono (subset_refl _)
    have hstart : (fun u : ℝ => (Φ_fam u : M → M) y) q₀.1
        = (fun u : ℝ => Φ ((Φ_fam q₀.1 : M → M) y) u) q₀.1 := by
      simp only [hΦ_initial]
    exact integral_curves_eqOn_of_jointC1 (a := c) (b := d) (t₀ := q₀.1)
      Xt hXt_auto (fun u : ℝ => (Φ_fam u : M → M))
      (fun u : ℝ => fun p : M => Φ p u) y ((Φ_fam q₀.1 : M → M) y) ht₀_cd hflow hflow' hstart
  set W : Set (ℝ × M) := Set.Ioo c d ×ˢ (Set.univ : Set M) with hW_def
  have hW_open : IsOpen W := isOpen_Ioo.prod isOpen_univ
  have hq₀_W : q₀ ∈ W := ⟨ht₀_cd, Set.mem_univ _⟩
  have hΦfam_t₀ : ContMDiff I I ∞ (Φ_fam q₀.1 : M → M) := Diffeomorph.mfderiv_contMDiff _
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => (q.1, (Φ_fam q₀.1 : M → M) q.2)) :=
    contMDiff_fst.prodMk (hΦfam_t₀.comp contMDiff_snd)
  have ht₀_T' : q₀.1 ∈ Set.Ioo (q₀.1 - T') (q₀.1 + T') := ⟨by linarith, by linarith⟩
  have hG_at : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.2 p.1)
      (Set.Ioo (q₀.1 - T') (q₀.1 + T') ×ˢ (Set.univ : Set M))
      ((fun q : ℝ × M => (q.1, (Φ_fam q₀.1 : M → M) q.2)) q₀) :=
    hΦ_smooth _ ⟨ht₀_T', Set.mem_univ _⟩
  have hmaps : Set.MapsTo (fun q : ℝ × M => (q.1, (Φ_fam q₀.1 : M → M) q.2))
      W (Set.Ioo (q₀.1 - T') (q₀.1 + T') ×ˢ (Set.univ : Set M)) := by
    rintro ⟨s, y⟩ ⟨hs, -⟩
    exact ⟨hcd_T' hs, Set.mem_univ _⟩
  have hcomp : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => Φ ((Φ_fam q₀.1 : M → M) q.2) q.1) W q₀ :=
    (hG_at.comp q₀ (hF.contMDiffAt.contMDiffWithinAt) hmaps)
  have hcongr_W : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) W q₀ := by
    refine hcomp.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact hident q.2 q.1 hq.1
    · exact hident q₀.2 q₀.1 ht₀_cd
  have hW_nhds : W ∈ 𝓝[Set.Ioo (0 : ℝ) T ×ˢ Set.univ] q₀ :=
    mem_nhdsWithin_of_mem_nhds (hW_open.mem_nhds hq₀_W)
  exact hcongr_W.mono_of_mem_nhdsWithin hW_nhds

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem spatial_pushforward_chartCoord_contMDiffAt
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) T) (x : M) (v : TangentSpace I x) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (5 : ℕ)
      (fun p : ℝ × ℝ =>
        (trivializationAt E (TangentSpace I) ((Φ_fam t : M → M) x)).continuousLinearMapAt ℝ
          ((Φ_fam p.2 : M → M) x) (mfderiv I I (Φ_fam p.2 : M → M) x v)) (t, t) := by
  classical
  have h8le : ((8 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact WithTop.coe_le_coe.mpr (le_top : ((8 : ℕ) : ℕ∞) ≤ ⊤)
  set α : M := (Φ_fam t : M → M) x with hα
  have hflow_at : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I (8 : ℕ)
      (Function.uncurry (fun q : ℝ × ℝ => fun y : M => (Φ_fam q.2 : M → M) y)) ((t, t), x) := by
    have hcompfun : (Function.uncurry (fun q : ℝ × ℝ => fun y : M => (Φ_fam q.2 : M → M) y))
        = (fun r : ((ℝ × ℝ) × M) => (Φ_fam r.1.2 : M → M) r.2) := rfl
    rw [hcompfun]
    have hmaps : (fun r : ((ℝ × ℝ) × M) => (r.1.2, r.2)) ((t, t), x)
        ∈ Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) := ⟨ht, Set.mem_univ _⟩
    have hmem_nhds : Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M)
        ∈ nhds ((fun r : ((ℝ × ℝ) × M) => (r.1.2, r.2)) ((t, t), x)) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds hmaps
    have hjoint_at : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I (8 : ℕ)
        (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
        ((fun r : ((ℝ × ℝ) × M) => (r.1.2, r.2)) ((t, t), x)) :=
      ((hjoint.of_le h8le).contMDiffAt hmem_nhds)
    have hinner : ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) (𝓘(ℝ, ℝ).prod I) (8 : ℕ)
        (fun r : ((ℝ × ℝ) × M) => (r.1.2, r.2)) ((t, t), x) :=
      (contMDiffAt_fst.snd).prodMk contMDiffAt_snd
    exact hjoint_at.comp ((t, t), x) hinner
  have h_smooth_mfd := ContMDiffAt.mfderiv_apply
    (I := I) (I' := I)
    (f := fun q : ℝ × ℝ => fun y : M => (Φ_fam q.2 : M → M) y)
    (g := fun _ : ℝ × ℝ => x)
    (g₁ := id) (g₂ := fun _ : ℝ × ℝ => v)
    (x₀ := (t, t)) (n := (8 : ℕ)) (m := (5 : ℕ))
    (by simpa using hflow_at) contMDiffAt_const contMDiffAt_id contMDiffAt_const
    (by exact_mod_cast (by norm_num : (5 : ℕ) + 1 ≤ 8))
  refine h_smooth_mfd.congr_of_eventuallyEq ?_
  have hcontAt : ContinuousAt (fun p : ℝ × ℝ => (Φ_fam p.2 : M → M) x) (t, t) := by
    have hflowAt : ContinuousAt (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (t, x) := by
      have hmem : Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) ∈ nhds (t, x) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ _⟩
      exact (hjoint.continuousOn.continuousAt hmem)
    have hcomp : ContinuousAt (fun p : ℝ × ℝ => ((p.2, x) : ℝ × M)) (t, t) :=
      (continuous_snd.prodMk continuous_const).continuousAt
    exact ContinuousAt.comp (g := fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
      (x := (t, t)) (by simpa using hflowAt) hcomp
  have hαsource : α ∈ (chartAt H α).source := mem_chart_source H α
  have hpre : (fun p : ℝ × ℝ => (Φ_fam p.2 : M → M) x) ⁻¹' (chartAt H α).source ∈ nhds (t, t) :=
    hcontAt.preimage_mem_nhds ((chartAt H α).open_source.mem_nhds (by rw [hα]; exact hαsource))
  filter_upwards [hpre] with p hp
  have hxsrc : (id ((fun _ : ℝ × ℝ => x) p)) ∈
    (chartAt H ((fun _ : ℝ × ℝ => x) (t, t))).source := by
    simp [mem_chart_source]
  have hysrc : ((fun q : ℝ × ℝ => (Φ_fam q.2 : M → M) x) p)
      ∈ (chartAt H ((fun q : ℝ × ℝ => (Φ_fam q.2 : M → M) x) (t, t))).source := by
    simpa [hα] using hp
  symm
  simp only [id_eq]
  rw [inTangentCoordinates_eq (I := I) (I' := I)
        (f := fun _ : ℝ × ℝ => x) (g := fun q : ℝ × ℝ => (Φ_fam q.2 : M → M) x)
        (ϕ := fun q : ℝ × ℝ => mfderiv I I (fun y : M => (Φ_fam q.2 : M → M) y) x) hxsrc hysrc]
  have htarget_eq : (tangentBundleCore I M).coordChange
        (achart H ((fun q : ℝ × ℝ => (Φ_fam q.2 : M → M) x) p))
        (achart H ((fun q : ℝ × ℝ => (Φ_fam q.2 : M → M) x) (t, t)))
        ((fun q : ℝ × ℝ => (Φ_fam q.2 : M → M) x) p)
      = (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
        ((Φ_fam p.2 : M → M) x) := by
    change (tangentBundleCore I M).coordChange (achart H ((Φ_fam p.2 : M → M) x)) (achart H α)
        ((Φ_fam p.2 : M → M) x)
      = (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
    have hsrcα : (Φ_fam p.2 : M → M) x ∈ (chartAt H α).source := hp
    exact (TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
      (b₀ := α) (b := (Φ_fam p.2 : M → M) x) hsrcα).symm
  rw [htarget_eq]
  change (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
      ((Φ_fam p.2 : M → M) x)
        (mfderiv I I (Φ_fam p.2 : M → M) x
          ((tangentBundleCore I M).coordChange (achart H x) (achart H x) x v)) =
    (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
      ((Φ_fam p.2 : M → M) x) (mfderiv I I (Φ_fam p.2 : M → M) x v)
  rw [show ((tangentBundleCore I M).coordChange (achart H x) (achart H x) x) v = v from
    (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem flow_chartGram_contMDiffAt
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (hgram_DT : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
        (Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) T) (x : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (5 : ℕ)
      (fun p : ℝ × ℝ =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1)
          ((Φ_fam t : M → M) x) ((Φ_fam p.2 : M → M) x) i j) (t, t) := by
  classical
  set α : M := (Φ_fam t : M → M) x with hα
  have h8le : ((8 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact WithTop.coe_le_coe.mpr (le_top : ((8 : ℕ) : ℕ∞) ≤ ⊤)
  have hbase0 : α ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [hα]; exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) (5 : ℕ)
      (fun p : ℝ × ℝ => (p.1, (Φ_fam p.2 : M → M) x)) (t, t) := by
    have hflowAt : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (5 : ℕ)
        (fun p : ℝ × ℝ => (Φ_fam p.2 : M → M) x) (t, t) := by
      have hmem : Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) ∈ nhds (t, x) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ _⟩
      have hflow_tx : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I (5 : ℕ)
          (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (t, x) :=
        (hjoint.of_le h8le).contMDiffAt hmem |>.of_le
          (by exact_mod_cast (by norm_num : (5 : ℕ) ≤ (8 : ℕ)) : (5 : WithTop ℕ∞) ≤ (8 : ℕ))
      have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) (5 : ℕ)
          (fun p : ℝ × ℝ => ((p.2, x) : ℝ × M)) (t, t) :=
        contMDiffAt_snd.prodMk contMDiffAt_const
      exact ContMDiffAt.comp (g := fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
        (x := (t, t)) (by simpa using hflow_tx) hcomp
    exact contMDiffAt_fst.prodMk hflowAt
  have hmem_dom : ((t : ℝ), α) ∈ Set.Ioo (0 : ℝ) T ×ˢ
    (trivializationAt E (TangentSpace I) α).baseSet :=
    ⟨ht, hbase0⟩
  have hdom_nhds : Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet
      ∈ nhds ((t : ℝ), α) :=
    (isOpen_Ioo.prod (trivializationAt E (TangentSpace I) α).open_baseSet).mem_nhds hmem_dom
  have hgramAt : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (5 : ℕ)
      (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α p.2 i j) (t, α) :=
    ((hgram_DT α i j).of_le h8le).contMDiffAt hdom_nhds |>.of_le
      (by exact_mod_cast (by norm_num : (5 : ℕ) ≤ (8 : ℕ)) : (5 : WithTop ℕ∞) ≤ (8 : ℕ))
  exact ContMDiffAt.comp (x := (t, t))
    (g := fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α p.2 i j)
    (by simpa [hα] using hgramAt) hpair

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem evalForm_joint
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (hgram_DT : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
        (Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) T) (x : M) (v w : TangentSpace I x) :
    ∃ Q' : (ℝ × ℝ) →L[ℝ] ℝ,
      HasFDerivWithinAt (evalFormTwoVar (I := I) g_DT Φ_fam x v w) Q'
        ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t) := by
  classical
  set α : M := (Φ_fam t : M → M) x with hα
  set e := trivializationAt E (TangentSpace I) α with he
  have hsummand : ∀ i j : Fin (Module.finrank ℝ E),
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (5 : ℕ)
        (fun p : ℝ × ℝ =>
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
              (mfderiv I I (Φ_fam p.2 : M → M) x v))) i *
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
              (mfderiv I I (Φ_fam p.2 : M → M) x w))) j *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α ((Φ_fam p.2 : M → M) x) i j)
        (t, t) := by
    intro i j
    have hV := spatial_pushforward_chartCoord_contMDiffAt (I := I) T Φ_fam hjoint t ht x v
    have hW := spatial_pushforward_chartCoord_contMDiffAt (I := I) T Φ_fam hjoint t ht x w
    have hlinCLM : ∀ p : Fin (Module.finrank ℝ E),
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (5 : ℕ)
          (fun y : E => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr y) p) := by
      intro p
      set L : E →ₗ[ℝ] ℝ :=
        (Finsupp.lapply (R := ℝ) (M := ℝ) (α := Fin (Module.finrank ℝ E)) p).comp
          (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr.toLinearMap with hL
      set Lclm : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap L with hLclm
      have hfun : (fun y : E => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr y) p)
          = fun y : E => Lclm y := by funext y; rfl
      rw [hfun, contMDiff_iff_contDiff]
      exact Lclm.contDiff.of_le le_top
    have hVrepr : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (5 : ℕ)
        (fun p : ℝ × ℝ => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
            (mfderiv I I (Φ_fam p.2 : M → M) x v))) i) (t, t) :=
      (hlinCLM i).contMDiffAt.comp (t, t) hV
    have hWrepr : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (5 : ℕ)
        (fun p : ℝ × ℝ => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
            (mfderiv I I (Φ_fam p.2 : M → M) x w))) j) (t, t) :=
      (hlinCLM j).contMDiffAt.comp (t, t) hW
    have hG := flow_chartGram_contMDiffAt (I := I) g_DT T Φ_fam hjoint hgram_DT t ht x i j
    exact (hVrepr.mul hWrepr).mul (by simpa [hα] using hG)
  have hsum : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (5 : ℕ)
      (fun p : ℝ × ℝ => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
            (mfderiv I I (Φ_fam p.2 : M → M) x v))) i *
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
            (mfderiv I I (Φ_fam p.2 : M → M) x w))) j *
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α ((Φ_fam p.2 : M → M) x) i j)
      (t, t) :=
    ContMDiffAt.sum (fun i _ => ContMDiffAt.sum (fun j _ => hsummand i j))
  have hcontAt : ContinuousAt (fun p : ℝ × ℝ => (Φ_fam p.2 : M → M) x) (t, t) := by
    have hflowAt : ContinuousAt (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (t, x) := by
      have hmem : Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) ∈ nhds (t, x) :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ _⟩
      exact (hjoint.continuousOn.continuousAt hmem)
    exact ContinuousAt.comp (g := fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
      (x := (t, t)) (by simpa using hflowAt) ((continuous_snd.prodMk continuous_const).continuousAt)
  have hbase0 : α ∈ e.baseSet := by
    rw [he, hα]; exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hsrc0 : α ∈ (extChartAt I α).source := mem_extChartAt_source (I := I) α
  have hpre : (fun p : ℝ × ℝ => (Φ_fam p.2 : M → M) x) ⁻¹' (e.baseSet ∩ (extChartAt I α).source)
      ∈ nhds (t, t) := by
    refine hcontAt.preimage_mem_nhds ((IsOpen.inter e.open_baseSet
      (isOpen_extChartAt_source (I := I) α)).mem_nhds ?_)
    exact ⟨by rw [← hα]; exact hbase0, by rw [← hα]; exact hsrc0⟩
  have heq : (evalFormTwoVar (I := I) g_DT Φ_fam x v w) =ᶠ[nhds (t, t)]
      (fun p : ℝ × ℝ => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
            (mfderiv I I (Φ_fam p.2 : M → M) x v))) i *
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam p.2 : M → M) x)
            (mfderiv I I (Φ_fam p.2 : M → M) x w))) j *
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α ((Φ_fam p.2 : M → M) x) i j) := by
    filter_upwards [hpre] with p hp
    obtain ⟨hb, hsr⟩ := hp
    have hbE : (Φ_fam p.2 : M → M) x ∈ e.baseSet := hb
    have hexpand := g_inner_eq_chart_sum (I := I) (g_DT p.1) α (by rw [he] at hbE; exact hbE) hsr
      (mfderiv I I (Φ_fam p.2 : M → M) x v) (mfderiv I I (Φ_fam p.2 : M → M) x w)
    change evalFormTwoVar (I := I) g_DT Φ_fam x v w p = _
    unfold evalFormTwoVar
    rw [hexpand]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hgramEq : DifferentialGeometry.Geometry.Operator.chartGramOnE
          (I := I) (g_DT p.1) α i j (extChartAt I α ((Φ_fam p.2 : M → M) x))
        = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α ((Φ_fam p.2 : M → M) x) i j := by
      unfold DifferentialGeometry.Geometry.Operator.chartGramOnE
      rw [(extChartAt I α).left_inv hsr]
    rw [hgramEq]
  have hevalAt : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) (5 : ℕ)
      (evalFormTwoVar (I := I) g_DT Φ_fam x v w) (t, t) :=
    hsum.congr_of_eventuallyEq heq
  have hdiff : DifferentiableAt ℝ (evalFormTwoVar (I := I) g_DT Φ_fam x v w) (t, t) := by
    have hcd : ContDiffAt ℝ (5 : ℕ) (evalFormTwoVar (I := I) g_DT Φ_fam x v w) (t, t) := by
      rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hevalAt
    exact hcd.differentiableAt (by norm_num)
  exact ⟨fderiv ℝ (evalFormTwoVar (I := I) g_DT Φ_fam x v w) (t, t),
    hdiff.hasFDerivAt.hasFDerivWithinAt⟩

open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
omit [SigmaCompactSpace M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem flow_slot_deriv
    (g : SmoothRiemannianMetric I M)
    (X : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hΦode : ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => (Φ_fam s : M → M) x)
        (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-(X t ((Φ_fam t : M → M) x)))))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) T) (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt
      (fun s : ℝ => g.inner ((Φ_fam s : M → M) x)
        (mfderiv I I (Φ_fam s : M → M) x v) (mfderiv I I (Φ_fam s : M → M) x w))
      (- lieDerivMetric (I := I) g (X t) ((Φ_fam t : M → M) x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w)) (Set.Ici 0) t := by
  classical
  set γ : ℝ → M := fun s : ℝ => (Φ_fam s : M → M) x with hγ
  set V : ∀ s : ℝ, TangentSpace I (γ s) := fun s : ℝ => mfderiv I I (Φ_fam s : M → M) x v with hV
  set W : ∀ s : ℝ, TangentSpace I (γ s) := fun s : ℝ => mfderiv I I (Φ_fam s : M → M) x w with hW
  have h8le : ((8 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact WithTop.coe_le_coe.mpr (le_top : ((8 : ℕ) : ℕ∞) ≤ ⊤)
  have hchartRepDiff : ∀ u : TangentSpace I x,
      DifferentiableAt ℝ (chartRepAt (I := I) γ
        (fun s : ℝ => mfderiv I I (Φ_fam s : M → M) x u) t) t := by
    intro u
    have hlin := spatial_pushforward_chartCoord_contMDiffAt (I := I) T Φ_fam hjoint t ht x u
    have hrestr : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (5 : ℕ)
        (fun s : ℝ =>
          (trivializationAt E (TangentSpace I) ((Φ_fam t : M → M) x)).continuousLinearMapAt ℝ
            ((Φ_fam s : M → M) x) (mfderiv I I (Φ_fam s : M → M) x u)) t := by
      have hincl : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (5 : ℕ)
          (fun s : ℝ => (t, s)) t := contMDiffAt_const.prodMk contMDiffAt_id
      exact hlin.comp t hincl
    have hcd : ContDiffAt ℝ (5 : ℕ)
        (fun s : ℝ =>
          (trivializationAt E (TangentSpace I) ((Φ_fam t : M → M) x)).continuousLinearMapAt ℝ
            ((Φ_fam s : M → M) x) (mfderiv I I (Φ_fam s : M → M) x u)) t := by
      rw [← contMDiffAt_iff_contDiffAt]; exact hrestr
    have hdiffAt : DifferentiableAt ℝ
        (fun s : ℝ =>
          (trivializationAt E (TangentSpace I) ((Φ_fam t : M → M) x)).continuousLinearMapAt ℝ
            ((Φ_fam s : M → M) x) (mfderiv I I (Φ_fam s : M → M) x u)) t :=
      hcd.differentiableAt (by norm_num)
    have hfun : chartRepAt (I := I) γ (fun s : ℝ => mfderiv I I (Φ_fam s : M → M) x u) t
        = (fun s : ℝ =>
          (trivializationAt E (TangentSpace I) ((Φ_fam t : M → M) x)).continuousLinearMapAt ℝ
            ((Φ_fam s : M → M) x) (mfderiv I I (Φ_fam s : M → M) x u)) := by
      funext s; rw [chartRepAt_apply]
    rw [hfun]; exact hdiffAt
  have hγ_at : ContMDiffAt 𝓘(ℝ, ℝ) I (8 : ℕ) γ t := by
    have hmem : Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) ∈ nhds (t, x) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ _⟩
    have hflow_tx : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I (8 : ℕ)
        (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (t, x) :=
      (hjoint.of_le h8le).contMDiffAt hmem
    have hincl : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (8 : ℕ)
        (fun s : ℝ => ((s, x) : ℝ × M)) t := contMDiffAt_id.prodMk contMDiffAt_const
    exact ContMDiffAt.comp (g := fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (x := t)
      (by simpa using hflow_tx) hincl
  have hchartDeriv : DifferentiableAt ℝ (chartCurve (I := I) (γ t) γ) t := by
    have hmdiff : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (8 : ℕ) ((extChartAt I (γ t)) ∘ γ) t := by
      have hφ : ContMDiffAt I 𝓘(ℝ, E) (8 : ℕ) (extChartAt I (γ t)) (γ t) :=
        (contMDiffAt_extChartAt (I := I) (x := γ t)).of_le h8le
      exact hφ.comp t hγ_at
    exact (contMDiffAt_iff_contDiffAt.mp hmdiff).differentiableAt (by norm_num)
  have hmc := metric_compat_hasDerivAt_inner_of_chartCurveDeriv (I := I)
    g γ V W t hγ_at.continuousAt hchartDeriv (hchartRepDiff v) (hchartRepDiff w)
  have hG2v := flow_cov_variation (I := I) g X T Φ_fam hΦode hjoint t ht x v
  have hG2w := flow_cov_variation (I := I) g X T Φ_fam hΦode hjoint t ht x w
  have hAval : g.inner (γ t) (covDerivAlong (I := I) g γ V t) (W t)
      = -g.inner ((Φ_fam t : M → M) x)
          ((LeviCivita (I := I) g) (X t : ∀ y : M, TangentSpace I y)
            ((Φ_fam t : M → M) x)
            (mfderiv I I (Φ_fam t : M → M) x v))
          (mfderiv I I (Φ_fam t : M → M) x w) := by
    rw [hV, hG2v, map_neg]; rfl
  have hBval : g.inner (γ t) (V t) (covDerivAlong (I := I) g γ W t)
      = -g.inner ((Φ_fam t : M → M) x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          ((LeviCivita (I := I) g) (X t : ∀ y : M, TangentSpace I y)
            ((Φ_fam t : M → M) x)
            (mfderiv I I (Φ_fam t : M → M) x w)) := by
    rw [hW, hG2w, map_neg]
  have hsumval : g.inner (γ t) (covDerivAlong (I := I) g γ V t) (W t)
        + g.inner (γ t) (V t) (covDerivAlong (I := I) g γ W t)
      = -lieDerivMetric (I := I) g (X t) ((Φ_fam t : M → M) x)
          (mfderiv I I (Φ_fam t : M → M) x v) (mfderiv I I (Φ_fam t : M → M) x w) := by
    rw [hAval, hBval]
    exact lie_deriv_metric_neg_eq_pushforward_variation_sum (I := I) g (X t)
      ((Φ_fam t : M → M) x)
      (mfderiv I I (Φ_fam t : M → M) x v) (mfderiv I I (Φ_fam t : M → M) x w) _ _ rfl rfl
  have hmc' : HasDerivAt (fun s : ℝ => g.inner (γ s) (V s) (W s))
      (-lieDerivMetric (I := I) g (X t) ((Φ_fam t : M → M) x)
          (mfderiv I I (Φ_fam t : M → M) x v) (mfderiv I I (Φ_fam t : M → M) x w)) t := by
    rw [← hsumval]; exact hmc
  exact hmc'.hasDerivWithinAt

omit [NeZero (Module.finrank ℝ E)]
  [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem flow_slot_pos
    (g : SmoothRiemannianMetric I M)
    (Y : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hΦode : ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => (Φ_fam s : M → M) x)
        (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Y t ((Φ_fam t : M → M) x))))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) T) (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt
      (fun s : ℝ => g.inner ((Φ_fam s : M → M) x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (lieDerivMetric (I := I) g (Y t) ((Φ_fam t : M → M) x)
        (mfderiv I I (Φ_fam t : M → M) x v)
        (mfderiv I I (Φ_fam t : M → M) x w)) (Set.Ici 0) t := by
  have hneg : ∀ z : M, ∀ s ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => (Φ_fam u : M → M) z)
        (Set.Ici (0 : ℝ)) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-((-Y s) ((Φ_fam s : M → M) z)))) := by
    intro z s hs
    simpa using hΦode z s hs
  have h := flow_slot_deriv (I := I) g (fun s => -Y s) T Φ_fam hneg hjoint
    t ht x v w
  convert h using 1
  rw [show -Y t = (-1 : ℝ) • Y t by simp,
    lieDerivMetric_smul_vectorField]
  ring

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem conjugating_flow_pullback_metric_hasDerivWithinAt
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hDT_deriv : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ y : M, ∀ a b : TangentSpace I y,
      HasDerivWithinAt (fun u : ℝ => (g_DT u).inner y a b)
        (deTurckRicciRHS (I := I) g_bg (g_DT s) y a b) (Set.Ici 0) s)
    (hΦode : ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => (Φ_fam s : M → M) x)
        (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (-(deTurckVF (I := I) (g_DT t) g_bg ((Φ_fam t : M → M) x)))))
    (hfield_regularity : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
        : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (hgram_DT : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
        (Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ =>
          (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)).inner x v w)
        ((-2) * ricciTensor (I := I)
          (Diffeomorph.pullbackMetric (g_DT t) (Φ_fam t)) x v w) (Set.Ici 0) t := by
  have hjoint := conjugating_flow_jointContMDiffOn (I := I) g_DT g_bg T Φ_fam hΦode hfield_regularity
  intro t ht x v w
  have ht_Ico : t ∈ Set.Ico (0 : ℝ) T := ⟨le_of_lt ht.1, ht.2⟩
  have h_metric : HasDerivWithinAt
      (fun s : ℝ => (g_DT s).inner ((Φ_fam t : M → M) x)
        (mfderiv I I (Φ_fam t : M → M) x v) (mfderiv I I (Φ_fam t : M → M) x w))
      ((-2 : ℝ) * ricciTensor (I := I) (g_DT t) ((Φ_fam t : M → M) x)
          (mfderiv I I (Φ_fam t : M → M) x v) (mfderiv I I (Φ_fam t : M → M) x w)
        + lieDerivMetric (I := I) (g_DT t)
            (deTurckVF (I := I) (g_DT t) g_bg) ((Φ_fam t : M → M) x)
            (mfderiv I I (Φ_fam t : M → M) x v)
            (mfderiv I I (Φ_fam t : M → M) x w)) (Set.Ici 0) t := by
    have h := hDT_deriv t ht_Ico ((Φ_fam t : M → M) x)
      (mfderiv I I (Φ_fam t : M → M) x v) (mfderiv I I (Φ_fam t : M → M) x w)
    rwa [deTurckRicciRHS_apply] at h
  have h_push := flow_slot_deriv (I := I) (g_DT t)
    (fun s => deTurckVF (I := I) (g_DT s) g_bg) T Φ_fam hΦode hjoint t ht x v w
  obtain ⟨Q', hQ'⟩ := evalForm_joint (I := I) g_DT T Φ_fam hjoint hgram_DT
    t ht x v w
  have h_total := deTurck_evalForm_chain_hasDerivWithinAt (I := I) g_DT Φ_fam
    t (le_of_lt ht.1) x v w _ _ h_metric h_push hQ'
  exact deTurck_pullback_eval_value_hasDerivWithinAt (I := I) g_bg g_DT Φ_fam t x v w h_total

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem conjugating_flow_orbit_pushforward_continuousOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hΦode : ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => (Φ_fam s : M → M) x)
        (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (-(deTurckVF (I := I) (g_DT t) g_bg ((Φ_fam t : M → M) x)))))
    (hfield_regularity : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
        : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (hΦorbit0 : ∀ y : M,
      ContinuousWithinAt (fun s : ℝ => (Φ_fam s : M → M) y) (Set.Ici (0 : ℝ)) 0)
    (hΦmfderiv0 : ∀ (y : M) (u : TangentSpace I y),
      ContinuousWithinAt (fun s : ℝ => (TotalSpace.mk' E ((Φ_fam s : M → M) y)
        (mfderiv I I (Φ_fam s : M → M) y u) : TangentBundle I M)) (Set.Ici (0 : ℝ)) 0) :
    (∀ y : M,
      ContinuousOn (fun s : ℝ => (Φ_fam s : M → M) y) (Set.Ico 0 T)) ∧
    (∀ (y : M) (u : TangentSpace I y),
      ContinuousOn
        (fun s : ℝ => (TotalSpace.mk' E ((Φ_fam s : M → M) y)
          (mfderiv I I (Φ_fam s : M → M) y u) : TangentBundle I M)) (Set.Ico 0 T)) := by
  have hjoint := conjugating_flow_jointContMDiffOn (I := I) g_DT g_bg T Φ_fam hΦode hfield_regularity
  have horbit_interior : ∀ y : M, ∀ s₀ ∈ Set.Ioo (0 : ℝ) T,
      ContinuousWithinAt (fun s : ℝ => (Φ_fam s : M → M) y) (Set.Ico 0 T) s₀ := by
    intro y s₀ hs₀
    have hmem : Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) ∈ nhds (s₀, y) :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs₀, Set.mem_univ _⟩
    have hflow_at : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
        (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (s₀, y) :=
      hjoint.contMDiffAt hmem
    have hincl : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun s : ℝ => ((s, y) : ℝ × M)) s₀ := contMDiffAt_id.prodMk contMDiffAt_const
    have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ => (Φ_fam s : M → M) y) s₀ :=
      ContMDiffAt.comp (g := fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (x := s₀)
        (by simpa using hflow_at) hincl
    exact hcomp.continuousAt.continuousWithinAt
  have horbit : ∀ y : M,
      ContinuousOn (fun s : ℝ => (Φ_fam s : M → M) y) (Set.Ico 0 T) := by
    intro y s₀ hs₀
    rcases eq_or_lt_of_le hs₀.1 with h0 | h0
    · subst h0
      exact (hΦorbit0 y).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset self_mem_nhdsWithin Set.Ico_subset_Ici_self)
    · exact horbit_interior y s₀ ⟨h0, hs₀.2⟩
  refine ⟨horbit, ?_⟩
  intro y u s₀ hs₀
  rcases eq_or_lt_of_le hs₀.1 with h0 | h0
  · subst h0
    exact (hΦmfderiv0 y u).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset self_mem_nhdsWithin Set.Ico_subset_Ici_self)
  · have hs₀_ioo : s₀ ∈ Set.Ioo (0 : ℝ) T := ⟨h0, hs₀.2⟩
    have hchartRepDiff : DifferentiableAt ℝ
        (chartRepAt (I := I) (fun s : ℝ => (Φ_fam s : M → M) y)
          (fun s : ℝ => mfderiv I I (Φ_fam s : M → M) y u) s₀) s₀ := by
      have hlin := spatial_pushforward_chartCoord_contMDiffAt (I := I) T Φ_fam hjoint s₀ hs₀_ioo y u
      have hincl : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (5 : ℕ)
          (fun s : ℝ => (s₀, s)) s₀ := contMDiffAt_const.prodMk contMDiffAt_id
      have hrestr : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (5 : ℕ)
          (fun s : ℝ =>
            (trivializationAt E (TangentSpace I) ((Φ_fam s₀ : M → M) y)).continuousLinearMapAt ℝ
              ((Φ_fam s : M → M) y) (mfderiv I I (Φ_fam s : M → M) y u)) s₀ :=
        hlin.comp s₀ hincl
      have hcd : ContDiffAt ℝ (5 : ℕ)
          (fun s : ℝ =>
            (trivializationAt E (TangentSpace I) ((Φ_fam s₀ : M → M) y)).continuousLinearMapAt ℝ
              ((Φ_fam s : M → M) y) (mfderiv I I (Φ_fam s : M → M) y u)) s₀ := by
        rw [← contMDiffAt_iff_contDiffAt]; exact hrestr
      have hfun : chartRepAt (I := I) (fun s : ℝ => (Φ_fam s : M → M) y)
            (fun s : ℝ => mfderiv I I (Φ_fam s : M → M) y u) s₀
          = (fun s : ℝ =>
            (trivializationAt E (TangentSpace I) ((Φ_fam s₀ : M → M) y)).continuousLinearMapAt ℝ
              ((Φ_fam s : M → M) y) (mfderiv I I (Φ_fam s : M → M) y u)) := by
        funext s; rw [chartRepAt_apply]
      rw [hfun]; exact hcd.differentiableAt (by norm_num)
    exact sectionAlongCurve_continuousWithinAt_totalSpace (I := I)
      (fun s : ℝ => (Φ_fam s : M → M) y) (fun s : ℝ => mfderiv I I (Φ_fam s : M → M) y u)
      ⟨hs₀.1, hs₀.2⟩ (horbit y |>.continuousWithinAt hs₀) hchartRepDiff

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem conjugating_flow_pullback_metric_continuousOn_and_ricci_continuousWithinAt
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (T : ℝ) (hT : 0 < T) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hg_joint : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × M =>
          DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j
            (extChartAt I α q.2))
        (Set.Icc 0 T ×ˢ (chartAt H α).source))
    (hC2 : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 →
      ContinuousOn
        (fun q : ℝ × M => iteratedFDeriv ℝ k
          (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j)
          (extChartAt I α q.2))
        (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α))
    (hΦ_orbit : ∀ y : M,
      ContinuousOn (fun s : ℝ => (Φ_fam s : M → M) y) (Set.Ico 0 T))
    (hΦ_total : ∀ (y : M) (u : TangentSpace I y),
      ContinuousOn
        (fun s : ℝ => (TotalSpace.mk' E ((Φ_fam s : M → M) y)
          (mfderiv I I (Φ_fam s : M → M) y u) : TangentBundle I M)) (Set.Ico 0 T))
    (x : M) (v w : TangentSpace I x) :
    ContinuousOn
        (fun s : ℝ =>
          (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)).inner x v w) (Set.Ico 0 T) ∧
      ContinuousWithinAt
        (fun s : ℝ => (-2 : ℝ) *
          DifferentialGeometry.Geometry.Curvature.ricciTensor (I := I)
            (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) x v w) (Set.Ioi 0) 0 := by
  refine ⟨gfam_inner_continuous_on (I := I) g_DT T Φ_fam x v w hg_joint hΦ_orbit hΦ_total, ?_⟩
  have hric : ContinuousOn
      (fun s : ℝ => ricciTensor (I := I)
        (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) x v w) (Set.Ico 0 T) :=
    ricci_gfam_continuous_on (I := I) g_DT T Φ_fam x v w hC2 hΦ_orbit hΦ_total
  have h0mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hcwa_Ioo : ContinuousWithinAt
      (fun s : ℝ => ricciTensor (I := I)
        (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) x v w) (Set.Ioo 0 T) 0 :=
    (hric.continuousWithinAt h0mem).mono Set.Ioo_subset_Ico_self
  have hcwa_Ioi : ContinuousWithinAt
      (fun s : ℝ => ricciTensor (I := I)
        (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) x v w) (Set.Ioi 0) 0 :=
    hcwa_Ioo.mono_of_mem_nhdsWithin (Ioo_mem_nhdsGT hT)
  exact hcwa_Ioi.const_mul (-2 : ℝ)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private theorem flow_pushforward_chartBasisVec_section_cmwa
    (J : Set ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (J ×ˢ Set.univ))
    (x₀ : M) (i : Fin (Module.finrank ℝ E)) (m : ℕ)
    (t₀ : ℝ) (ht₀ : t₀ ∈ J) (b₀ : M)
    (hb₀ : b₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) (m : ℕ)
      (fun p : ℝ × M =>
        (TotalSpace.mk' E ((Φ_fam p.1 : M → M) p.2)
          (mfderiv I I (Φ_fam p.1 : M → M) p.2
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2))
          : TangentBundle I M))
      (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) (t₀, b₀) := by
  classical
  set S : Set (ℝ × M) := J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet
    with hS
  have hS_sub : S ⊆ J ×ˢ (Set.univ : Set M) := by
    rw [hS]; exact Set.prod_mono_right (Set.subset_univ _)
  have ht₀b₀ : (t₀, b₀) ∈ S := ⟨ht₀, hb₀⟩
  have hm1top : (((m : ℕ) + 1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (((m : ℕ) + 1 : ℕ) : ℕ∞) ≤ ⊤)
  have hmtop : ((m : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : ((m : ℕ) : ℕ∞) ≤ ⊤)
  set f : (ℝ × M) → M → M := fun q y => (Φ_fam q.1 : M → M) y with hf_def
  have hf_uncurry_eq : Function.uncurry f
      = (fun r : (ℝ × M) × M => (Φ_fam r.1.1 : M → M) r.2) := rfl
  have hf : ContMDiffWithinAt ((𝓘(ℝ, ℝ).prod I).prod I) I ((m : ℕ) + 1 : ℕ)
      (Function.uncurry f) (S ×ˢ (Set.univ : Set M)) ((t₀, b₀), b₀) := by
    rw [hf_uncurry_eq]
    have hjointN : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ((m : ℕ) + 1 : ℕ)
        (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (J ×ˢ Set.univ) :=
      hjoint.of_le hm1top
    have hpre : ContMDiffWithinAt ((𝓘(ℝ, ℝ).prod I).prod I) (𝓘(ℝ, ℝ).prod I) ((m : ℕ) + 1 : ℕ)
        (fun r : (ℝ × M) × M => ((r.1.1, r.2) : ℝ × M)) (S ×ˢ (Set.univ : Set M)) ((t₀, b₀), b₀) :=
      (contMDiffWithinAt_fst.fst).prodMk contMDiffWithinAt_snd
    have hmaps : Set.MapsTo (fun r : (ℝ × M) × M => ((r.1.1, r.2) : ℝ × M))
        (S ×ˢ (Set.univ : Set M)) (J ×ˢ (Set.univ : Set M)) := by
      rintro ⟨⟨t, b⟩, y⟩ ⟨hq, -⟩
      exact ⟨(hS_sub hq).1, Set.mem_univ _⟩
    have hmem' : ((fun r : (ℝ × M) × M => ((r.1.1, r.2) : ℝ × M)) ((t₀, b₀), b₀))
        ∈ J ×ˢ (Set.univ : Set M) := ⟨ht₀, Set.mem_univ _⟩
    exact (hjointN _ hmem').comp ((t₀, b₀), b₀) hpre hmaps
  have hg : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I (m : ℕ)
      (fun q : ℝ × M => q.2) S (t₀, b₀) := contMDiffWithinAt_snd
  have hu : Set.MapsTo (fun q : ℝ × M => q.2) S (Set.univ : Set M) := fun _ _ => Set.mem_univ _
  have hϕ := ContMDiffWithinAt.mfderivWithin
    (I := I) (I' := I) (n := ((m : ℕ) + 1 : ℕ)) (m := (m : ℕ))
    (f := f) (g := fun q : ℝ × M => q.2) (t := S) (u := (Set.univ : Set M))
    (x₀ := (t₀, b₀))
    hf hg ht₀b₀ hu le_rfl uniqueMDiffOn_univ
  have hv : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) (m : ℕ)
      (fun q : ℝ × M => (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := I) x₀ i q.2 : TangentBundle I M))
      S (t₀, b₀) := by
    have hcb : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E)) (m : ℕ)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := I) x₀ i)
        (trivializationAt E (TangentSpace I) x₀).baseSet b₀ :=
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) x₀ i b₀ hb₀).of_le hmtop
    have hsnd : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I (m : ℕ)
        (fun q : ℝ × M => q.2) S (t₀, b₀) := contMDiffWithinAt_snd
    have hmaps2 : Set.MapsTo (fun q : ℝ × M => q.2) S
        (trivializationAt E (TangentSpace I) x₀).baseSet := fun q hq => hq.2
    exact hcb.comp (t₀, b₀) hsnd hmaps2
  have hb₂ : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I (m : ℕ)
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) S (t₀, b₀) :=
    ((hjoint.of_le hmtop) _ (hS_sub ht₀b₀)).mono hS_sub
  have hkey := ContMDiffWithinAt.clm_apply_of_inCoordinates
    (IB₁ := I) (IB₂ := I) (F₁ := E) (F₂ := E)
    (E₁ := TangentSpace I (M := M)) (E₂ := TangentSpace I (M := M))
    (b₁ := fun q : ℝ × M => q.2) (b₂ := fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
    (ϕ := fun q : ℝ × M => mfderiv I I (Φ_fam q.1 : M → M) q.2)
    (v := fun q : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i q.2)
    (m₀ := (t₀, b₀)) (s := S) (n := (m : ℕ))
    ?_ hv hb₂
  · convert hkey using 2
  · have hrw : (fun q : ℝ × M =>
          ContinuousLinearMap.inCoordinates E (TangentSpace I (M := M)) E (TangentSpace I (M := M))
          ((fun q : ℝ × M => q.2) (t₀, b₀)) ((fun q : ℝ × M => q.2) q)
          ((fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (t₀, b₀))
          ((fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) q)
          ((fun q : ℝ × M => mfderiv I I (Φ_fam q.1 : M → M) q.2) q))
        = (fun q : ℝ × M => inTangentCoordinates I I (fun q : ℝ × M => q.2)
            (fun x => f x ((fun q : ℝ × M => q.2) x))
            (fun x => mfderivWithin I I (f x) (Set.univ) ((fun q : ℝ × M => q.2) x))
            (t₀, b₀) q) := by
      funext q
      unfold inTangentCoordinates
      have hfq : f q = fun y => (Φ_fam q.1 : M → M) y := congrFun hf_def q
      dsimp only
      rw [hfq, mfderivWithin_univ]
    rw [hrw]
    exact hϕ

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private theorem flow_pushforward_chartCoord_cmwa
    (J : Set ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (J ×ˢ Set.univ))
    (x₀ : M) (i : Fin (Module.finrank ℝ E)) (m : ℕ)
    (t₀ : ℝ) (ht₀ : t₀ ∈ J) (b₀ : M)
    (hb₀ : b₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) (m : ℕ)
      (fun p : ℝ × M =>
        (trivializationAt E (TangentSpace I) ((Φ_fam t₀ : M → M) b₀)).continuousLinearMapAt ℝ
          ((Φ_fam p.1 : M → M) p.2)
          (mfderiv I I (Φ_fam p.1 : M → M) p.2
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2)))
      (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) (t₀, b₀) := by
  classical
  set α : M := (Φ_fam t₀ : M → M) b₀ with hα
  set e := trivializationAt E (TangentSpace I) α with he
  set S : Set (ℝ × M) := J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet
    with hS
  set F : (ℝ × M) → TangentBundle I M := fun p : ℝ × M =>
    (TotalSpace.mk' E ((Φ_fam p.1 : M → M) p.2)
      (mfderiv I I (Φ_fam p.1 : M → M) p.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2))
      : TangentBundle I M) with hF
  have hsection := flow_pushforward_chartBasisVec_section_cmwa
    (I := I) J Φ_fam hjoint x₀ i m t₀ ht₀ b₀ hb₀
  rw [Bundle.contMDiffWithinAt_totalSpace] at hsection
  obtain ⟨hsec_proj, hsec_fib⟩ := hsection
  have hbase0 : α ∈ e.baseSet := by
    rw [he, hα]; exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hS_sub : S ⊆ J ×ˢ (Set.univ : Set M) := by
    rw [hS]; exact Set.prod_mono_right (Set.subset_univ _)
  have horbit_cwa : ContinuousWithinAt (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2) S (t₀, b₀) :=
    ((hjoint.continuousOn).mono hS_sub).continuousWithinAt ⟨ht₀, hb₀⟩
  have hbnhds : e.baseSet ∈ nhds ((Φ_fam t₀ : M → M) b₀) := by
    rw [← hα]; exact e.open_baseSet.mem_nhds hbase0
  have hpb : (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2) ⁻¹' e.baseSet ∈ nhdsWithin (t₀, b₀) S :=
    horbit_cwa.preimage_mem_nhdsWithin hbnhds
  refine hsec_fib.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hpb] with p hp
    change e.continuousLinearMapAt ℝ ((Φ_fam p.1 : M → M) p.2)
        (mfderiv I I (Φ_fam p.1 : M → M) p.2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2))
      = (e (F p)).2
    rw [hF, e.apply_eq_prod_continuousLinearEquivAt ℝ _ hp,
      e.coe_continuousLinearEquivAt_eq (R := ℝ) hp]
  · change e.continuousLinearMapAt ℝ ((Φ_fam t₀ : M → M) b₀)
        (mfderiv I I (Φ_fam t₀ : M → M) b₀ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i b₀))
      = (e (F (t₀, b₀))).2
    have hb0 : (Φ_fam t₀ : M → M) b₀ ∈ e.baseSet := by rw [← hα]; exact hbase0
    rw [hF, e.apply_eq_prod_continuousLinearEquivAt ℝ _ hb0,
      e.coe_continuousLinearEquivAt_eq (R := ℝ) hb0]

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem chartModelBasis_repr_cmwa {n : ℕ}
    {S : Set (ℝ × M)} {p₀ : ℝ × M} {f : (ℝ × M) → E}
    (hf : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) (n : ℕ) f S p₀)
    (p : Fin (Module.finrank ℝ E)) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n : ℕ)
      (fun q : ℝ × M => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (f q)) p) S p₀ := by
  set L : E →ₗ[ℝ] ℝ :=
    (Finsupp.lapply (R := ℝ) (M := ℝ) (α := Fin (Module.finrank ℝ E)) p).comp
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr.toLinearMap with hL
  set Lclm : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap L with hLclm
  have hlin : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n : ℕ) (fun y : E => Lclm y) := by
    rw [contMDiff_iff_contDiff]; exact Lclm.contDiff.of_le le_top
  exact hlin.contMDiffAt.comp_contMDiffWithinAt p₀ hf

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private theorem flow_chartGramMatrix_alpha_cmwa
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (J J_g : Set ℝ) (hJJ : J ⊆ J_g) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (J ×ˢ Set.univ))
    (hgram_DT : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
        (J_g ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (α : M) (p q : Fin (Module.finrank ℝ E)) (n : ℕ)
    (t₀ : ℝ) (ht₀ : t₀ ∈ J) (b₀ : M) (x₀ : M)
    (hb₀ : b₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hαbase : (Φ_fam t₀ : M → M) b₀ ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n : ℕ)
      (fun r : ℝ × M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT r.1) α ((Φ_fam r.1 : M → M) r.2) p q)
      (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) (t₀, b₀) := by
  classical
  set S : Set (ℝ × M) := J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet
    with hS
  set eα := trivializationAt E (TangentSpace I) α with heα
  have hntop : ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : ((n : ℕ) : ℕ∞) ≤ ⊤)
  have hS_sub : S ⊆ J ×ˢ (Set.univ : Set M) := by
    rw [hS]; exact Set.prod_mono_right (Set.subset_univ _)
  have ht₀b₀ : (t₀, b₀) ∈ S := ⟨ht₀, hb₀⟩
  have horbit_cwa : ContinuousWithinAt (fun r : ℝ × M => (Φ_fam r.1 : M → M) r.2) S (t₀, b₀) :=
    ((hjoint.continuousOn).mono hS_sub).continuousWithinAt ht₀b₀
  set S' : Set (ℝ × M) := S ∩ ((fun r : ℝ × M => (Φ_fam r.1 : M → M) r.2) ⁻¹' eα.baseSet)
    with hS'
  have hS'_mem : S' ∈ nhdsWithin (t₀, b₀) S := by
    refine Filter.inter_mem self_mem_nhdsWithin ?_
    have hbnhds : eα.baseSet ∈ nhds ((Φ_fam t₀ : M → M) b₀) := eα.open_baseSet.mem_nhds hαbase
    exact horbit_cwa.preimage_mem_nhdsWithin hbnhds
  have hpair : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (n : ℕ)
      (fun r : ℝ × M => (r.1, (Φ_fam r.1 : M → M) r.2)) S' (t₀, b₀) := by
    have hfst : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (n : ℕ)
        (fun r : ℝ × M => r.1) S' (t₀, b₀) := contMDiffWithinAt_fst
    have hb₂S : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I (n : ℕ)
        (fun r : ℝ × M => (Φ_fam r.1 : M → M) r.2) S (t₀, b₀) :=
      ((hjoint.of_le hntop) _ (hS_sub ht₀b₀)).mono hS_sub
    exact hfst.prodMk (hb₂S.mono Set.inter_subset_left)
  have hmaps : Set.MapsTo (fun r : ℝ × M => (r.1, (Φ_fam r.1 : M → M) r.2))
      S' (J_g ×ˢ eα.baseSet) := by
    rintro r ⟨hrS, hrpre⟩
    exact ⟨hJJ (hS_sub hrS).1, hrpre⟩
  have hgramAt : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n : ℕ)
      (fun s : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT s.1) α s.2 p q)
      (J_g ×ˢ eα.baseSet) (t₀, (Φ_fam t₀ : M → M) b₀) :=
    ((hgram_DT α p q).of_le hntop) _ ⟨hJJ ht₀, hαbase⟩
  have hcompS' : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n : ℕ)
      (fun r : ℝ × M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT r.1) α ((Φ_fam r.1 : M → M) r.2) p q)
      S' (t₀, b₀) :=
    hgramAt.comp (t₀, b₀) hpair hmaps
  exact hcompS'.mono_of_mem_nhdsWithin hS'_mem

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private theorem flow_pushforward_chartCoord_continuousWithinAt
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)) (x₀ : M) (i : Fin (Module.finrank ℝ E))
    (hΦsection_joint : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E ((Φ_fam p.1 : M → M) p.2)
        (mfderiv I I (Φ_fam p.1 : M → M) p.2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2))
        : TangentBundle I M))
      (Set.Ico 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hΦorbit_joint : ContinuousOn (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2)
      (Set.Ico 0 T ×ˢ Set.univ))
    (α : M) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ico 0 T) (b₀ : M)
    (hb₀ : b₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hαbase : (Φ_fam t₀ : M → M) b₀ ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ContinuousWithinAt (fun p : ℝ × M =>
        (trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ
          ((Φ_fam p.1 : M → M) p.2)
          (mfderiv I I (Φ_fam p.1 : M → M) p.2
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2)))
      (Set.Ico 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) (t₀, b₀) := by
  classical
  set e := trivializationAt E (TangentSpace I) α with he
  set S : Set (ℝ × M) := Set.Ico 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet with hS
  set F : (ℝ × M) → TangentBundle I M := fun p : ℝ × M =>
    (TotalSpace.mk' E ((Φ_fam p.1 : M → M) p.2)
      (mfderiv I I (Φ_fam p.1 : M → M) p.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2))
      : TangentBundle I M) with hF
  have ht₀b₀ : (t₀, b₀) ∈ S := ⟨ht₀, hb₀⟩
  have hsec_cwa : ContinuousWithinAt F S (t₀, b₀) := hΦsection_joint.continuousWithinAt ht₀b₀
  have hsrc0 : F (t₀, b₀) ∈ e.source := by
    rw [hF, he, Bundle.Trivialization.mem_source]; exact hαbase
  have hcontTriv : ContinuousWithinAt (fun r : TangentBundle I M => (e r).2) e.source
    (F (t₀, b₀)) :=
    (e.continuousOn.continuousWithinAt hsrc0).snd
  have hpre : F ⁻¹' e.source ∈ nhdsWithin (t₀, b₀) S :=
    hsec_cwa.preimage_mem_nhdsWithin (e.open_source.mem_nhds hsrc0)
  have hcomp : ContinuousWithinAt (fun p : ℝ × M => (e (F p)).2) S (t₀, b₀) :=
    hcontTriv.comp_of_preimage_mem_nhdsWithin hsec_cwa hpre
  have horbit_cwa : ContinuousWithinAt (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2) S (t₀, b₀) := by
    have hS_sub : S ⊆ Set.Ico 0 T ×ˢ (Set.univ : Set M) := by
      rw [hS]; exact Set.prod_mono_right (Set.subset_univ _)
    exact (hΦorbit_joint.mono hS_sub).continuousWithinAt ht₀b₀
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · have hbnhds : e.baseSet ∈ nhds ((Φ_fam t₀ : M → M) b₀) := e.open_baseSet.mem_nhds hαbase
    have hpb : (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2) ⁻¹' e.baseSet ∈ nhdsWithin (t₀, b₀) S :=
      horbit_cwa.preimage_mem_nhdsWithin hbnhds
    filter_upwards [hpb] with p hp
    change e.continuousLinearMapAt ℝ ((Φ_fam p.1 : M → M) p.2)
        (mfderiv I I (Φ_fam p.1 : M → M) p.2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2))
      = (e (F p)).2
    rw [hF, e.apply_eq_prod_continuousLinearEquivAt ℝ _ hp,
      e.coe_continuousLinearEquivAt_eq (R := ℝ) hp]
  · change e.continuousLinearMapAt ℝ ((Φ_fam t₀ : M → M) b₀)
        (mfderiv I I (Φ_fam t₀ : M → M) b₀ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i b₀))
      = (e (F (t₀, b₀))).2
    rw [hF, e.apply_eq_prod_continuousLinearEquivAt ℝ _ hαbase,
      e.coe_continuousLinearEquivAt_eq (R := ℝ) hαbase]

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem chartModelBasis_repr_continuousWithinAt
    {S : Set (ℝ × M)} {p₀ : ℝ × M} {f : (ℝ × M) → E}
    (hf : ContinuousWithinAt f S p₀) (p : Fin (Module.finrank ℝ E)) :
    ContinuousWithinAt (fun q : ℝ × M => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (f q)) p)
      S p₀ := by
  have hlin : Continuous (fun y : E => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr y) p) :=
    ((Finsupp.lapply (R := ℝ) (M := ℝ) (α := Fin (Module.finrank ℝ E)) p).comp
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr.toLinearMap).continuous_of_finiteDimensional
  exact hlin.continuousWithinAt.comp hf (Set.mapsTo_univ _ _)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem cwa_finset_sum {ι : Type*} {N : Type*} [AddCommMonoid N] [TopologicalSpace N]
    [ContinuousAdd N] {f : ι → (ℝ × M) → N} (s : Finset ι) {t : Set (ℝ × M)} {x : ℝ × M}
    (h : ∀ i ∈ s, ContinuousWithinAt (f i) t x) :
    ContinuousWithinAt (fun a : ℝ × M => ∑ i ∈ s, f i a) t x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousWithinAt_const
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self i s)).add
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private theorem flow_chartGramMatrix_alpha_continuousWithinAt
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hΦorbit_joint : ContinuousOn (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2)
      (Set.Ico 0 T ×ˢ Set.univ))
    (hgram0_DT : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
        (Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (α : M) (p q : Fin (Module.finrank ℝ E))
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ico 0 T) (b₀ : M) (x₀ : M)
    (hb₀ : b₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hαbase : (Φ_fam t₀ : M → M) b₀ ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    ContinuousWithinAt
      (fun r : ℝ × M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT r.1) α ((Φ_fam r.1 : M → M) r.2) p q)
      (Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) (t₀, b₀) := by
  classical
  set S : Set (ℝ × M) := Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet
    with hS
  set eα := trivializationAt E (TangentSpace I) α with heα
  have hS_sub : S ⊆ Set.Ico (0 : ℝ) T ×ˢ (Set.univ : Set M) := by
    rw [hS]; exact Set.prod_mono_right (Set.subset_univ _)
  have ht₀b₀ : (t₀, b₀) ∈ S := ⟨ht₀, hb₀⟩
  have horbit_cwa : ContinuousWithinAt (fun r : ℝ × M => (Φ_fam r.1 : M → M) r.2) S (t₀, b₀) :=
    (hΦorbit_joint.mono hS_sub).continuousWithinAt ht₀b₀
  set S' : Set (ℝ × M) := S ∩ ((fun r : ℝ × M => (Φ_fam r.1 : M → M) r.2) ⁻¹' eα.baseSet)
    with hS'
  have hS'_mem : S' ∈ nhdsWithin (t₀, b₀) S := by
    refine Filter.inter_mem self_mem_nhdsWithin ?_
    have hbnhds : eα.baseSet ∈ nhds ((Φ_fam t₀ : M → M) b₀) := eα.open_baseSet.mem_nhds hαbase
    exact horbit_cwa.preimage_mem_nhdsWithin hbnhds
  have hpair : ContinuousWithinAt (fun r : ℝ × M => (r.1, (Φ_fam r.1 : M → M) r.2)) S'
    (t₀, b₀) := by
    have hfst : ContinuousWithinAt (fun r : ℝ × M => r.1) S' (t₀, b₀) :=
      continuous_fst.continuousWithinAt
    have hb₂S : ContinuousWithinAt (fun r : ℝ × M => (Φ_fam r.1 : M → M) r.2) S (t₀, b₀) :=
      horbit_cwa
    exact hfst.prodMk (hb₂S.mono Set.inter_subset_left)
  have hmaps : Set.MapsTo (fun r : ℝ × M => (r.1, (Φ_fam r.1 : M → M) r.2))
      S' (Set.Ico (0 : ℝ) T ×ˢ eα.baseSet) := by
    rintro r ⟨hrS, hrpre⟩
    exact ⟨(hS_sub hrS).1, hrpre⟩
  have hgramAt : ContinuousWithinAt
      (fun s : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT s.1) α s.2 p q)
      (Set.Ico (0 : ℝ) T ×ˢ eα.baseSet) (t₀, (Φ_fam t₀ : M → M) b₀) :=
    (hgram0_DT α p q).continuousWithinAt ⟨ht₀, hαbase⟩
  have hcompS' :
      ContinuousWithinAt ((fun s : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT s.1) α s.2 p q) ∘
        (fun r : ℝ × M => (r.1, (Φ_fam r.1 : M → M) r.2))) S' (t₀, b₀) :=
    ContinuousWithinAt.comp_of_eq hgramAt hpair hmaps rfl
  have hcompS'' : ContinuousWithinAt
      (fun r : ℝ × M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT r.1) α ((Φ_fam r.1 : M → M) r.2) p q)
      S' (t₀, b₀) := by
    simpa only [Function.comp_def] using hcompS'
  exact hcompS''.mono_of_mem_nhdsWithin hS'_mem

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem conjugating_flow_pullback_chartGram_joint_regular
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hΦode : ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => (Φ_fam s : M → M) x)
        (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (-(deTurckVF (I := I) (g_DT t) g_bg ((Φ_fam t : M → M) x)))))
    (hfield_regularity : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
        : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (hgram_DT : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
        (Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hgram0_DT : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
        (Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hΦorbit_joint : ContinuousOn (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2)
      (Set.Ico 0 T ×ˢ Set.univ))
    (hΦsection_joint : ∀ (x₀ : M) (i : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun p : ℝ × M =>
        (TotalSpace.mk' E ((Φ_fam p.1 : M → M) p.2)
          (mfderiv I I (Φ_fam p.1 : M → M) p.2
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2)) : TangentBundle I M))
        (Set.Ico 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (Diffeomorph.pullbackMetric (g_DT p.1) (Φ_fam p.1)) x₀ p.2 i j)
        (Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
    (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (Diffeomorph.pullbackMetric (g_DT p.1) (Φ_fam p.1)) x₀ p.2 i j)
        (Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) := by
  classical
  have hjoint := conjugating_flow_jointContMDiffOn (I := I) g_DT g_bg T Φ_fam hΦode hfield_regularity
  constructor
  · intro x₀ i j
    rw [contMDiffOn_infty]
    intro n p₀ hp₀
    obtain ⟨ht₀, hb₀⟩ := hp₀
    set t₀ : ℝ := p₀.1
    set b₀ : M := p₀.2
    set α : M := (Φ_fam t₀ : M → M) b₀ with hα
    set e := trivializationAt E (TangentSpace I) α with he
    set S : Set (ℝ × M) := Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet
      with hS
    have hp₀eq : p₀ = (t₀, b₀) := rfl
    have hS_sub : S ⊆ Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set M) := by
      rw [hS]; exact Set.prod_mono_right (Set.subset_univ _)
    have ht₀b₀ : (t₀, b₀) ∈ S := ⟨ht₀, hb₀⟩
    have hbase0 : α ∈ e.baseSet := by
      rw [he, hα]; exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
    have hαbase' : (Φ_fam t₀ : M → M) b₀ ∈ e.baseSet := by rw [← hα]; exact hbase0
    have hsummand : ∀ p q : Fin (Module.finrank ℝ E),
        ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n : ℕ)
          (fun r : ℝ × M =>
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (e.continuousLinearMapAt ℝ ((Φ_fam r.1 : M → M) r.2)
                (mfderiv I I (Φ_fam r.1 : M → M) r.2
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i r.2)))) p *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (e.continuousLinearMapAt ℝ ((Φ_fam r.1 : M → M) r.2)
                (mfderiv I I (Φ_fam r.1 : M → M) r.2
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j r.2)))) q *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT r.1) α ((Φ_fam r.1 : M → M) r.2) p q)
          S (t₀, b₀) := by
      intro p q
      have hVi := flow_pushforward_chartCoord_cmwa (I := I) (Set.Ioo (0 : ℝ) T) Φ_fam hjoint
        x₀ i n t₀ ht₀ b₀ hb₀
      have hVj := flow_pushforward_chartCoord_cmwa (I := I) (Set.Ioo (0 : ℝ) T) Φ_fam hjoint
        x₀ j n t₀ ht₀ b₀ hb₀
      have hri := chartModelBasis_repr_cmwa (n := n) (S := S) (p₀ := (t₀, b₀)) hVi p
      have hrj := chartModelBasis_repr_cmwa (n := n) (S := S) (p₀ := (t₀, b₀)) hVj q
      have hG := flow_chartGramMatrix_alpha_cmwa (I := I) g_DT (Set.Ioo (0 : ℝ) T)
        (Set.Ioo (0 : ℝ) T) (subset_refl _) Φ_fam hjoint hgram_DT
        α p q n t₀ ht₀ b₀ x₀ hb₀ hαbase'
      exact (hri.mul hrj).mul hG
    have hsum : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n : ℕ)
        (fun r : ℝ × M => ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (e.continuousLinearMapAt ℝ ((Φ_fam r.1 : M → M) r.2)
              (mfderiv I I (Φ_fam r.1 : M → M) r.2
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i r.2)))) p *
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (e.continuousLinearMapAt ℝ ((Φ_fam r.1 : M → M) r.2)
              (mfderiv I I (Φ_fam r.1 : M → M) r.2
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j r.2)))) q *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT r.1) α ((Φ_fam r.1 : M → M) r.2) p q)
        S (t₀, b₀) :=
      ContMDiffWithinAt.sum (fun p _ => ContMDiffWithinAt.sum (fun q _ => hsummand p q))
    have horbit_cwa : ContinuousWithinAt (fun r : ℝ × M => (Φ_fam r.1 : M → M) r.2) S (t₀, b₀) :=
      ((hjoint.continuousOn).mono hS_sub).continuousWithinAt ht₀b₀
    have hsrc0 : α ∈ (extChartAt I α).source := mem_extChartAt_source (I := I) α
    have hpre : (fun r : ℝ × M => (Φ_fam r.1 : M → M) r.2) ⁻¹'
        (e.baseSet ∩ (extChartAt I α).source) ∈ nhdsWithin (t₀, b₀) S := by
      refine horbit_cwa.preimage_mem_nhdsWithin ((IsOpen.inter e.open_baseSet
        (isOpen_extChartAt_source (I := I) α)).mem_nhds ?_)
      exact ⟨hαbase', by rw [← hα]; exact hsrc0⟩
    refine hsum.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hpre] with r hr
      obtain ⟨hbE, hsr⟩ := hr
      rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, pullbackMetric_inner_eq_inner_mfderiv]
      have hexpand := g_inner_eq_chart_sum (I := I) (g_DT r.1) α hbE hsr
        (mfderiv I I (Φ_fam r.1 : M → M) r.2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i r.2))
        (mfderiv I I (Φ_fam r.1 : M → M) r.2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j r.2))
      rw [hexpand]
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
      have hgramEq : DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT r.1) α p q
            (extChartAt I α ((Φ_fam r.1 : M → M) r.2))
          = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT r.1) α ((Φ_fam r.1 : M → M) r.2) p
            q := by
        unfold DifferentialGeometry.Geometry.Operator.chartGramOnE
        rw [(extChartAt I α).left_inv hsr]
      rw [hgramEq]
    · obtain ⟨hbE0, hsr0⟩ : (Φ_fam t₀ : M → M) b₀ ∈ e.baseSet ∧
          (Φ_fam t₀ : M → M) b₀ ∈ (extChartAt I α).source := ⟨hαbase', by rw [← hα]; exact hsrc0⟩
      rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, pullbackMetric_inner_eq_inner_mfderiv]
      have hexpand := g_inner_eq_chart_sum (I := I) (g_DT t₀) α hbE0 hsr0
        (mfderiv I I (Φ_fam t₀ : M → M) b₀ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i b₀))
        (mfderiv I I (Φ_fam t₀ : M → M) b₀ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j b₀))
      rw [hexpand]
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
      have hgramEq : DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT t₀) α p q
            (extChartAt I α ((Φ_fam t₀ : M → M) b₀))
          = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT t₀) α ((Φ_fam t₀ : M → M) b₀) p q := by
        unfold DifferentialGeometry.Geometry.Operator.chartGramOnE
        rw [(extChartAt I α).left_inv hsr0]
      rw [hgramEq]
  · intro x₀ i j p₀ hp₀
    obtain ⟨ht₀, hb₀⟩ := hp₀
    set t₀ : ℝ := p₀.1
    set b₀ : M := p₀.2
    set α : M := (Φ_fam t₀ : M → M) b₀ with hα
    set e := trivializationAt E (TangentSpace I) α with he
    set S : Set (ℝ × M) := Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet
      with hS
    have hS_sub : S ⊆ Set.Ico (0 : ℝ) T ×ˢ (Set.univ : Set M) := by
      rw [hS]; exact Set.prod_mono_right (Set.subset_univ _)
    have ht₀b₀ : (t₀, b₀) ∈ S := ⟨ht₀, hb₀⟩
    have hbase0 : α ∈ e.baseSet := by
      rw [he, hα]; exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
    have hαbase' : (Φ_fam t₀ : M → M) b₀ ∈ e.baseSet := by rw [← hα]; exact hbase0
    have hsummand : ∀ p q : Fin (Module.finrank ℝ E),
        ContinuousWithinAt
          (fun r : ℝ × M =>
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (e.continuousLinearMapAt ℝ ((Φ_fam r.1 : M → M) r.2)
                (mfderiv I I (Φ_fam r.1 : M → M) r.2
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i r.2)))) p *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (e.continuousLinearMapAt ℝ ((Φ_fam r.1 : M → M) r.2)
                (mfderiv I I (Φ_fam r.1 : M → M) r.2
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j r.2)))) q *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT r.1) α ((Φ_fam r.1 : M → M) r.2) p q)
          S (t₀, b₀) := by
      intro p q
      have hVi := flow_pushforward_chartCoord_continuousWithinAt (I := I) T Φ_fam x₀ i
        (hΦsection_joint x₀ i) hΦorbit_joint α t₀ ht₀ b₀ hb₀ hαbase'
      have hVj := flow_pushforward_chartCoord_continuousWithinAt (I := I) T Φ_fam x₀ j
        (hΦsection_joint x₀ j) hΦorbit_joint α t₀ ht₀ b₀ hb₀ hαbase'
      have hri := chartModelBasis_repr_continuousWithinAt (S := S) (p₀ := (t₀, b₀)) hVi p
      have hrj := chartModelBasis_repr_continuousWithinAt (S := S) (p₀ := (t₀, b₀)) hVj q
      have hG := flow_chartGramMatrix_alpha_continuousWithinAt (I := I) g_DT T Φ_fam
        hΦorbit_joint hgram0_DT α p q t₀ ht₀ b₀ x₀ hb₀ hαbase'
      exact (hri.mul hrj).mul hG
    have hsum : ContinuousWithinAt
        (fun r : ℝ × M => ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (e.continuousLinearMapAt ℝ ((Φ_fam r.1 : M → M) r.2)
              (mfderiv I I (Φ_fam r.1 : M → M) r.2
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i r.2)))) p *
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (e.continuousLinearMapAt ℝ ((Φ_fam r.1 : M → M) r.2)
              (mfderiv I I (Φ_fam r.1 : M → M) r.2
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j r.2)))) q *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT r.1) α ((Φ_fam r.1 : M → M) r.2) p q)
        S (t₀, b₀) := by
      refine cwa_finset_sum _ (fun p _ => ?_)
      exact cwa_finset_sum _ (fun q _ => hsummand p q)
    have horbit_cwa : ContinuousWithinAt (fun r : ℝ × M => (Φ_fam r.1 : M → M) r.2) S (t₀, b₀) :=
      (hΦorbit_joint.mono hS_sub).continuousWithinAt ht₀b₀
    have hsrc0 : α ∈ (extChartAt I α).source := mem_extChartAt_source (I := I) α
    have hpre : (fun r : ℝ × M => (Φ_fam r.1 : M → M) r.2) ⁻¹'
        (e.baseSet ∩ (extChartAt I α).source) ∈ nhdsWithin (t₀, b₀) S := by
      refine horbit_cwa.preimage_mem_nhdsWithin ((IsOpen.inter e.open_baseSet
        (isOpen_extChartAt_source (I := I) α)).mem_nhds ?_)
      exact ⟨hαbase', by rw [← hα]; exact hsrc0⟩
    refine hsum.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hpre] with r hr
      obtain ⟨hbE, hsr⟩ := hr
      rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, pullbackMetric_inner_eq_inner_mfderiv]
      have hexpand := g_inner_eq_chart_sum (I := I) (g_DT r.1) α hbE hsr
        (mfderiv I I (Φ_fam r.1 : M → M) r.2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i r.2))
        (mfderiv I I (Φ_fam r.1 : M → M) r.2
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j r.2))
      rw [hexpand]
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
      have hgramEq : DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT r.1) α p q
            (extChartAt I α ((Φ_fam r.1 : M → M) r.2))
          = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT r.1) α ((Φ_fam r.1 : M → M) r.2) p
            q := by
        unfold DifferentialGeometry.Geometry.Operator.chartGramOnE
        rw [(extChartAt I α).left_inv hsr]
      rw [hgramEq]
    · obtain ⟨hbE0, hsr0⟩ : (Φ_fam t₀ : M → M) b₀ ∈ e.baseSet ∧
          (Φ_fam t₀ : M → M) b₀ ∈ (extChartAt I α).source := ⟨hαbase', by rw [← hα]; exact hsrc0⟩
      rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, pullbackMetric_inner_eq_inner_mfderiv]
      have hexpand := g_inner_eq_chart_sum (I := I) (g_DT t₀) α hbE0 hsr0
        (mfderiv I I (Φ_fam t₀ : M → M) b₀ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i b₀))
        (mfderiv I I (Φ_fam t₀ : M → M) b₀ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j b₀))
      rw [hexpand]
      refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
      have hgramEq : DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT t₀) α p q
            (extChartAt I α ((Φ_fam t₀ : M → M) b₀))
          = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT t₀) α ((Φ_fam t₀ : M → M) b₀) p q := by
        unfold DifferentialGeometry.Geometry.Operator.chartGramOnE
        rw [(extChartAt I α).left_inv hsr0]
      rw [hgramEq]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem conjugating_flow_pullback_jointGram_onesided
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2) (Set.Ico (0 : ℝ) T ×ˢ Set.univ))
    (hgram_DT : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
        (Set.Icc (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
            (Diffeomorph.pullbackMetric (g_DT p.1) (Φ_fam p.1)) x₀ p.2 i j)
        (Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  classical
  intro x₀ i j
  rw [contMDiffOn_infty]
  intro n p₀ hp₀
  obtain ⟨ht₀, hb₀⟩ := hp₀
  set t₀ : ℝ := p₀.1
  set b₀ : M := p₀.2
  set α : M := (Φ_fam t₀ : M → M) b₀ with hα
  set e := trivializationAt E (TangentSpace I) α with he
  set S : Set (ℝ × M) := Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet
    with hS
  have hS_sub : S ⊆ Set.Ico (0 : ℝ) T ×ˢ (Set.univ : Set M) := by
    rw [hS]; exact Set.prod_mono_right (Set.subset_univ _)
  have ht₀b₀ : (t₀, b₀) ∈ S := ⟨ht₀, hb₀⟩
  have hbase0 : α ∈ e.baseSet := by
    rw [he, hα]; exact FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) α
  have hαbase' : (Φ_fam t₀ : M → M) b₀ ∈ e.baseSet := by rw [← hα]; exact hbase0
  have hsummand : ∀ p q : Fin (Module.finrank ℝ E),
      ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n : ℕ)
        (fun r : ℝ × M =>
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (e.continuousLinearMapAt ℝ ((Φ_fam r.1 : M → M) r.2)
              (mfderiv I I (Φ_fam r.1 : M → M) r.2
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i r.2)))) p *
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (e.continuousLinearMapAt ℝ ((Φ_fam r.1 : M → M) r.2)
              (mfderiv I I (Φ_fam r.1 : M → M) r.2
                (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j r.2)))) q *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT r.1) α ((Φ_fam r.1 : M → M) r.2) p q)
        S (t₀, b₀) := by
    intro p q
    have hVi := flow_pushforward_chartCoord_cmwa (I := I) (Set.Ico (0 : ℝ) T) Φ_fam hjoint
      x₀ i n t₀ ht₀ b₀ hb₀
    have hVj := flow_pushforward_chartCoord_cmwa (I := I) (Set.Ico (0 : ℝ) T) Φ_fam hjoint
      x₀ j n t₀ ht₀ b₀ hb₀
    have hri := chartModelBasis_repr_cmwa (n := n) (S := S) (p₀ := (t₀, b₀)) hVi p
    have hrj := chartModelBasis_repr_cmwa (n := n) (S := S) (p₀ := (t₀, b₀)) hVj q
    have hG := flow_chartGramMatrix_alpha_cmwa (I := I) g_DT (Set.Ico (0 : ℝ) T)
      (Set.Icc (0 : ℝ) T) Set.Ico_subset_Icc_self Φ_fam hjoint hgram_DT
      α p q n t₀ ht₀ b₀ x₀ hb₀ hαbase'
    exact (hri.mul hrj).mul hG
  have hsum : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (n : ℕ)
      (fun r : ℝ × M => ∑ p : Fin (Module.finrank ℝ E), ∑ q : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam r.1 : M → M) r.2)
            (mfderiv I I (Φ_fam r.1 : M → M) r.2
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i r.2)))) p *
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (e.continuousLinearMapAt ℝ ((Φ_fam r.1 : M → M) r.2)
            (mfderiv I I (Φ_fam r.1 : M → M) r.2
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j r.2)))) q *
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT r.1) α ((Φ_fam r.1 : M → M) r.2) p q)
      S (t₀, b₀) :=
    ContMDiffWithinAt.sum (fun p _ => ContMDiffWithinAt.sum (fun q _ => hsummand p q))
  have horbit_cwa : ContinuousWithinAt (fun r : ℝ × M => (Φ_fam r.1 : M → M) r.2) S (t₀, b₀) :=
    ((hjoint.continuousOn).mono hS_sub).continuousWithinAt ht₀b₀
  have hsrc0 : α ∈ (extChartAt I α).source := mem_extChartAt_source (I := I) α
  have hpre : (fun r : ℝ × M => (Φ_fam r.1 : M → M) r.2) ⁻¹'
      (e.baseSet ∩ (extChartAt I α).source) ∈ nhdsWithin (t₀, b₀) S := by
    refine horbit_cwa.preimage_mem_nhdsWithin ((IsOpen.inter e.open_baseSet
      (isOpen_extChartAt_source (I := I) α)).mem_nhds ?_)
    exact ⟨hαbase', by rw [← hα]; exact hsrc0⟩
  refine hsum.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hpre] with r hr
    obtain ⟨hbE, hsr⟩ := hr
    rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, pullbackMetric_inner_eq_inner_mfderiv]
    have hexpand := g_inner_eq_chart_sum (I := I) (g_DT r.1) α hbE hsr
      (mfderiv I I (Φ_fam r.1 : M → M) r.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i r.2))
      (mfderiv I I (Φ_fam r.1 : M → M) r.2 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j r.2))
    rw [hexpand]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    have hgramEq : DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT r.1) α p q
          (extChartAt I α ((Φ_fam r.1 : M → M) r.2))
        = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT r.1) α ((Φ_fam r.1 : M → M) r.2) p q := by
      unfold DifferentialGeometry.Geometry.Operator.chartGramOnE
      rw [(extChartAt I α).left_inv hsr]
    rw [hgramEq]
  · obtain ⟨hbE0, hsr0⟩ : (Φ_fam t₀ : M → M) b₀ ∈ e.baseSet ∧
        (Φ_fam t₀ : M → M) b₀ ∈ (extChartAt I α).source := ⟨hαbase', by rw [← hα]; exact hsrc0⟩
    rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, pullbackMetric_inner_eq_inner_mfderiv]
    have hexpand := g_inner_eq_chart_sum (I := I) (g_DT t₀) α hbE0 hsr0
      (mfderiv I I (Φ_fam t₀ : M → M) b₀ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i b₀))
      (mfderiv I I (Φ_fam t₀ : M → M) b₀ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ j b₀))
    rw [hexpand]
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    have hgramEq : DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT t₀) α p q
          (extChartAt I α ((Φ_fam t₀ : M → M) b₀))
        = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT t₀) α ((Φ_fam t₀ : M → M) b₀) p q := by
      unfold DifferentialGeometry.Geometry.Operator.chartGramOnE
      rw [(extChartAt I α).left_inv hsr0]
    rw [hgramEq]

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/ConjugatingFlow/Properties.lean ======
