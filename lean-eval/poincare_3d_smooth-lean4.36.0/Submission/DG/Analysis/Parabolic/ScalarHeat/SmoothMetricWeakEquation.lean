-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Distribution/WeakEquation.lean, DifferentialGeometry/Analysis/Parabolic/ScalarHeat/ChartBalance.lean, DifferentialGeometry/Geometry/Metric/Family/ChartHeatRegularity.lean, DifferentialGeometry/Analysis/Parabolic/ScalarHeat/WeakChartEquation.lean, DifferentialGeometry/Analysis/Parabolic/ScalarHeat/SmoothMetricWeakEquation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Ring
import Submission.DG.Analysis.Calculus.ContDiff.Support
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Submission.DG.Geometry.Operator.Laplacian.VossWeylFormula
import Submission.DG.Geometry.Operator.Laplacian.LeviCivitaIdentification
import Submission.DG.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn
import Submission.DG.Geometry.Operator.TimeLaplacian

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Distribution/WeakEquation.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis.Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_mul_test
    {S : Set E} (hS : IsOpen S) {f φ : E → ℝ}
    (hf : ContinuousOn f S) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ S) :
    Integrable (fun x => f x * φ x) μ :=
  ((hf.mul hφ.continuousOn).continuous_of_tsupport_subset hS
    (tsupport_mul_subset_right.trans hφs)).integrable_of_hasCompactSupport hφc.mul_left

private theorem integral_mul_fderiv_eq_neg_of_contDiffOn
    {S : Set E} (hS : IsOpen S) {f φ : E → ℝ}
    (hf : ContDiffOn ℝ 1 f S) (v : E)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ S) :
    (∫ x in S, f x * fderiv ℝ φ x v ∂μ) =
      -∫ x in S, fderiv ℝ f x v * φ x ∂μ := by
  have hdφs : tsupport (fun x => fderiv ℝ φ x v) ⊆ S :=
    (tsupport_fderiv_apply_subset ℝ v).trans hφs
  have hdφc : HasCompactSupport (fun x => fderiv ℝ φ x v) :=
    hφc.fderiv_apply (𝕜 := ℝ) v
  have hdc : ContinuousOn (fun x => fderiv ℝ f x v) S :=
    (hf.continuousOn_fderiv_of_isOpen hS le_rfl).clm_apply continuousOn_const
  have hdφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint₁ := integrable_mul_test hS hdc hφ.continuous hφc hφs (μ := μ)
  have hint₂ := integrable_mul_test hS hf.continuousOn hdφ hdφc hdφs (μ := μ)
  have hint₃ := integrable_mul_test hS hf.continuousOn hφ.continuous hφc hφs (μ := μ)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hint₁ hint₂ hint₃
      (fun x hx => ((hf x (hφs hx)).contDiffAt (hS.mem_nhds (hφs hx))).differentiableAt
        one_ne_zero)
      (fun x _ => (hφ.differentiable (by simp)) x)
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h)), mul_zero]
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hdφs h)), mul_zero]

theorem fderiv_eq_sum_of_weak_equation
    {ι : Type*} (s : Finset ι) {S : Set E} (hS : IsOpen S)
    {f : E → ℝ} {F : ι → E → ℝ} (v : E) (w : ι → E)
    (hf : ContDiffOn ℝ 1 f S) (hF : ∀ i ∈ s, ContDiffOn ℝ 1 (F i) S)
    (hweak : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ S →
      (∫ x in S, f x * fderiv ℝ φ x v ∂μ) =
        ∑ i ∈ s, ∫ x in S, F i x * fderiv ℝ φ x (w i) ∂μ) :
    ∀ x ∈ S, fderiv ℝ f x v = ∑ i ∈ s, fderiv ℝ (F i) x (w i) := by
  classical
  let A : E → ℝ := fun x => fderiv ℝ f x v
  let B : E → ℝ := fun x => ∑ i ∈ s, fderiv ℝ (F i) x (w i)
  have hA : ContinuousOn A S :=
    (hf.continuousOn_fderiv_of_isOpen hS le_rfl).clm_apply continuousOn_const
  have hBi (i) (hi : i ∈ s) : ContinuousOn (fun x => fderiv ℝ (F i) x (w i)) S :=
    ((hF i hi).continuousOn_fderiv_of_isOpen hS le_rfl).clm_apply continuousOn_const
  have hB : ContinuousOn B S := continuousOn_finsetSum s hBi
  have hae : ∀ᵐ x ∂μ, x ∈ S → A x - B x = 0 := by
    apply hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hA.sub hB).locallyIntegrableOn hS.measurableSet)
    intro φ hφ hφc hφs
    have hAi := integrable_mul_test hS hA hφ.continuous hφc hφs (μ := μ)
    have hFi (i) (hi : i ∈ s) :
        Integrable (fun x => fderiv ℝ (F i) x (w i) * φ x) μ :=
      integrable_mul_test hS (hBi i hi) hφ.continuous hφc hφs
    have hsum : (∫ x in S, B x * φ x ∂μ) =
        ∑ i ∈ s, ∫ x in S, fderiv ℝ (F i) x (w i) * φ x ∂μ := by
      simp only [B, Finset.sum_mul]
      exact integral_finsetSum s (fun i hi => (hFi i hi).integrableOn)
    have heq := hweak φ hφ hφc hφs
    rw [integral_mul_fderiv_eq_neg_of_contDiffOn hS hf v hφ hφc hφs] at heq
    have hright : (∑ i ∈ s, ∫ x in S, F i x * fderiv ℝ φ x (w i) ∂μ) =
        -(∑ i ∈ s, ∫ x in S, fderiv ℝ (F i) x (w i) * φ x ∂μ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      exact integral_mul_fderiv_eq_neg_of_contDiffOn hS (hF i hi) (w i) hφ hφc hφs
    rw [hright, ← hsum] at heq
    have heq' : (∫ x in S, A x * φ x ∂μ) = ∫ x in S, B x * φ x ∂μ :=
      neg_injective heq
    have hBi' := integrable_mul_test hS hB hφ.continuous hφc hφs (μ := μ)
    have hout : ∀ x ∉ S, φ x • (A x - B x) = 0 := by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h)), zero_smul]
    change (∫ x, φ x • (A x - B x) ∂μ) = 0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    simp only [smul_eq_mul]
    have hproduct : (fun x => φ x * (A x - B x)) =
        fun x => A x * φ x - B x * φ x := by
      funext x
      ring
    rw [hproduct, integral_sub hAi.integrableOn hBi'.integrableOn, heq', sub_self]
  have hae' : A =ᵐ[μ.restrict S] B := by
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hS.measurableSet] with x hx hxS
    exact sub_eq_zero.mp (hx hxS)
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae' hS hA hB


theorem fderiv_eq_sum_of_weak_equation_on_superset
    {ι : Type*} (s : Finset ι) {S T : Set E} (hS : IsOpen S) (hST : S ⊆ T)
    {f : E → ℝ} {F : ι → E → ℝ} (v : E) (w : ι → E)
    (hf : ContDiffOn ℝ 1 f S) (hF : ∀ i ∈ s, ContDiffOn ℝ 1 (F i) S)
    (hweak : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ T →
      (∫ x in T, f x * fderiv ℝ φ x v ∂μ) =
        ∑ i ∈ s, ∫ x in T, F i x * fderiv ℝ φ x (w i) ∂μ) :
    ∀ x ∈ S, fderiv ℝ f x v = ∑ i ∈ s, fderiv ℝ (F i) x (w i) := by
  apply fderiv_eq_sum_of_weak_equation (μ := μ) s hS v w hf hF
  intro φ hφ hφc hφs
  have hintegral (a : E → ℝ) (z : E) :
      (∫ x in S, a x * fderiv ℝ φ x z ∂μ) =
        ∫ x in T, a x * fderiv ℝ φ x z ∂μ := by
    have hdφs : tsupport (fun x => fderiv ℝ φ x z) ⊆ S :=
      (tsupport_fderiv_apply_subset ℝ z).trans hφs
    have hzero (x : E) (hx : x ∉ S) : a x * fderiv ℝ φ x z = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hdφs h)), mul_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hzero x (fun h => hx (hST h)))]
  rw [hintegral f v]
  have hsum : (∑ i ∈ s, ∫ x in S, F i x * fderiv ℝ φ x (w i) ∂μ) =
      ∑ i ∈ s, ∫ x in T, F i x * fderiv ℝ φ x (w i) ∂μ := by
    apply Finset.sum_congr rfl
    intro i _
    exact hintegral (F i) (w i)
  rw [hsum]
  exact hweak φ hφ hφc (hφs.trans hST)

end DifferentialGeometry.Analysis.Distribution
end
end
-- ====== end DifferentialGeometry/Analysis/Distribution/WeakEquation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/ScalarHeat/ChartBalance.lean ======
section


noncomputable section

open Bundle Manifold
open scoped BigOperators ContDiff Manifold

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]

theorem hasDerivAt_of_chart_weighted_heat_balance
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    (α : M) {t r : ℝ} {x : M} (hx : x ∈ (chartAt H α).source)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hρ : HasDerivAt (fun s => chartDensity (I := I) (g s) α x)
      (r * chartDensity (I := I) (g t) α x) t)
    (hbalance : HasDerivAt
      (fun s => chartDensity (I := I) (g s) α x * u s x)
      (∑ i : Fin (Module.finrank ℝ E),
        partialDeriv i (chartVossWeylIntegrand (I := I) (g t) α (u t) i)
          (extChartAt I α x)) t) :
    HasDerivAt (fun s => u s x)
      (laplacian (I := I) (LeviCivita (I := I) (g t)) (g t) (u t) x -
        r * u t x) t := by
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  have hρne (s : ℝ) : chartDensity (I := I) (g s) α x ≠ 0 :=
    ne_of_gt (chartDensity_pos (I := I) (g s) α hxbase)
  have hquot := hbalance.fun_div hρ (hρne t)
  have heq : (fun s =>
      (chartDensity (I := I) (g s) α x * u s x) /
        chartDensity (I := I) (g s) α x) = (fun s => u s x) := by
    funext s
    field_simp [hρne s]
  rw [heq] at hquot
  apply hquot.congr_deriv
  rw [laplacian_levi_eq (I := I) (g t) hu x,
    voss_weyl_laplacian_formula_pointwise (I := I) (g t) α hu hx,
    chartVossWeylLaplacian_def]
  field_simp [hρne t]

theorem hasDerivAt_of_chart_spacetime_heat_balance
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    (α : M) {t r : ℝ} {x : M} (hx : x ∈ (chartAt H α).source)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hρ : HasDerivAt
      (fun s => chartDensityOnE (I := I) (g s) α (extChartAt I α x))
      (r * chartDensityOnE (I := I) (g t) α (extChartAt I α x)) t)
    (hweighted : DifferentiableAt ℝ
      (fun p : ℝ × E => chartDensityOnE (I := I) (g p.1) α p.2 *
        u p.1 ((extChartAt I α).symm p.2)) (t, extChartAt I α x))
    (hflux : ∀ i : Fin (Module.finrank ℝ E), DifferentiableAt ℝ
      (fun p : ℝ × E => chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i p.2)
      (t, extChartAt I α x))
    (hbalance :
      fderiv ℝ
        (fun p : ℝ × E => chartDensityOnE (I := I) (g p.1) α p.2 *
          u p.1 ((extChartAt I α).symm p.2)) (t, extChartAt I α x) (1, 0) =
      ∑ i : Fin (Module.finrank ℝ E),
        fderiv ℝ
          (fun p : ℝ × E =>
            chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i p.2)
          (t, extChartAt I α x) (0, chartModelBasis E i)) :
    HasDerivAt (fun s => u s x)
      (laplacian (I := I) (LeviCivita (I := I) (g t)) (g t) (u t) x -
        r * u t x) t := by
  have hxext : x ∈ (extChartAt I α).source := by
    rwa [extChartAt_source_eq_chartAt_source (I := I)]
  have hleft : (extChartAt I α).symm (extChartAt I α x) = x :=
    (extChartAt I α).left_inv hxext
  have hρ' : HasDerivAt (fun s => chartDensity (I := I) (g s) α x)
      (r * chartDensity (I := I) (g t) α x) t := by
    simpa only [chartDensityOnE, hleft] using hρ
  apply hasDerivAt_of_chart_weighted_heat_balance g u α hx hu hρ'
  have htime := hweighted.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (extChartAt I α x)))
  have hslice (i : Fin (Module.finrank ℝ E)) :
      partialDeriv i (chartVossWeylIntegrand (I := I) (g t) α (u t) i)
          (extChartAt I α x) =
        fderiv ℝ
          (fun p : ℝ × E =>
            chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i p.2)
          (t, extChartAt I α x) (0, chartModelBasis E i) := by
    have hcomp := (hflux i).hasFDerivAt.comp (extChartAt I α x)
      (hasFDerivAt_prodMk_right t (extChartAt I α x))
    unfold partialDeriv
    have heq := congrArg (fun L : E →L[ℝ] ℝ => L (chartModelBasis E i)) hcomp.fderiv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply] using heq
  have hsum :
      (∑ i : Fin (Module.finrank ℝ E),
        fderiv ℝ
          (fun p : ℝ × E =>
            chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i p.2)
          (t, extChartAt I α x) (0, chartModelBasis E i)) =
        ∑ i : Fin (Module.finrank ℝ E),
          partialDeriv i (chartVossWeylIntegrand (I := I) (g t) α (u t) i)
            (extChartAt I α x) := by
    exact Finset.sum_congr rfl (fun i _ => (hslice i).symm)
  have htime' := htime.congr_deriv (hbalance.trans hsum)
  simpa only [Function.comp_def, id_eq, chartDensityOnE, hleft] using htime'

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/ScalarHeat/ChartBalance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Family/ChartHeatRegularity.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped BigOperators ContDiff Manifold

namespace DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn

open DifferentialGeometry.Geometry.Operator (chartGramOnE)
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartDensityOnE_contDiffOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {J : Set ℝ} (hJ : J ⊆ D.regular) (α : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => chartDensityOnE (I := I) (g p.1) α p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  classical
  let A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun p => Matrix.of fun i j => chartGramOnE (I := I) (g p.1) α i j p.2
  have hA (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun p : ℝ × E => A p i j) (J ×ˢ interior (extChartAt I α).target) :=
    hg.chartGramOnE_contDiffOn hJ α i j
  have hdet : ContDiffOn ℝ ∞ (fun p => (A p).det)
      (J ×ˢ interior (extChartAt I α).target) := by
    simp_rw [Matrix.det_apply']
    refine ContDiffOn.sum fun σ _ => ?_
    exact contDiffOn_const.mul (contDiffOn_prod fun i _ => hA (σ i) i)
  have hne (p : ℝ × E) (hp : p ∈ J ×ˢ interior (extChartAt I α).target) :
      (A p).det ≠ 0 := by
    have hbase := extChartAt_symm_mem_trivializationAt_baseSet (I := I) α
      (interior_subset hp.2)
    have heq : A p = chartGramMatrix (I := I) (g p.1) α ((extChartAt I α).symm p.2) := by
      ext i j
      rfl
    rw [heq]
    exact ne_of_gt (chartGramMatrix_det_pos (I := I) (g p.1) α hbase)
  have hsqrt := hdet.sqrt hne
  exact hsqrt.congr (fun p _ => rfl)

end DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartDensity_mul_scalar_contDiffOn_of_metricFamilySmoothOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {J : Set ℝ} (hJreg : J ⊆ D.regular)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ)) (α : M) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartDensityOnE (I := I) (g p.1) α p.2 *
        u p.1 ((extChartAt I α).symm p.2))
      (J ×ˢ interior (extChartAt I α).target) := by
  have hscalar := (scalarOnE_contDiffOn_prod α hu).mono
    (Set.prod_mono Subset.rfl interior_subset)
  exact (hg.chartDensityOnE_contDiffOn hJreg α).mul hscalar

theorem chartVossWeylIntegrand_contDiffOn_of_metricFamilySmoothOn
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {J : Set ℝ} (hJreg : J ⊆ D.regular)
    (hJ : UniqueDiffOn ℝ J) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ))
    (α : M) (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  classical
  have hscalar := (scalarOnE_contDiffOn_prod α hu).mono
    (Set.prod_mono Subset.rfl interior_subset)
  have hdf := DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
    (G := fun t y => scalarOnE (I := I) α (u t) y)
    hJ isOpen_interior hscalar
  have hpd (j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun p : ℝ × E => partialDeriv j (scalarOnE (I := I) α (u p.1)) p.2)
      (J ×ˢ interior (extChartAt I α).target) :=
    (hdf.clm_apply (contDiffOn_const (c := chartModelBasis E j))).congr (fun _ _ => rfl)
  have hgrad : ContDiffOn ℝ ∞
      (fun p : ℝ × E => gradChartCoeffOnE (I := I) (g p.1) α (u p.1) i p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
    exact ContDiffOn.sum fun j _ => (hg.chartInvGramOnE_contDiffOn hJreg α i j).mul (hpd j)
  exact hgrad.mul (hg.chartDensityOnE_contDiffOn hJreg α)

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Family/ChartHeatRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/ScalarHeat/WeakChartEquation.lean ======
section


noncomputable section

open Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Distribution
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]

theorem hasDerivAt_of_chart_weighted_weak_equation
    {μ : Measure (ℝ × E)} [Measure.IsAddHaarMeasure μ]
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    (α : M) {t r : ℝ} {x : M} (hx : x ∈ (chartAt H α).source)
    {S T : Set (ℝ × E)} (hS : IsOpen S) (hST : S ⊆ T)
    (hpoint : (t, extChartAt I α x) ∈ S)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hρ : HasDerivAt
      (fun s => chartDensityOnE (I := I) (g s) α (extChartAt I α x))
      (r * chartDensityOnE (I := I) (g t) α (extChartAt I α x)) t)
    (hweighted : ContDiffOn ℝ 1
      (fun p : ℝ × E => chartDensityOnE (I := I) (g p.1) α p.2 *
        u p.1 ((extChartAt I α).symm p.2)) S)
    (hflux : ∀ i : Fin (Module.finrank ℝ E), ContDiffOn ℝ 1
      (fun p : ℝ × E => chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i p.2) S)
    (hweak : ∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ T →
      (∫ p in T, (chartDensityOnE (I := I) (g p.1) α p.2 *
        u p.1 ((extChartAt I α).symm p.2)) * fderiv ℝ φ p (1, 0) ∂μ) =
      ∑ i : Fin (Module.finrank ℝ E), ∫ p in T,
        chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i p.2 *
          fderiv ℝ φ p (0, chartModelBasis E i) ∂μ) :
    HasDerivAt (fun s => u s x)
      (laplacian (I := I) (LeviCivita (I := I) (g t)) (g t) (u t) x -
        r * u t x) t := by
  apply hasDerivAt_of_chart_spacetime_heat_balance g u α hx hu hρ
  · exact (hweighted.differentiableOn one_ne_zero _ hpoint).differentiableAt
      (hS.mem_nhds hpoint)
  · intro i
    exact ((hflux i).differentiableOn one_ne_zero _ hpoint).differentiableAt
      (hS.mem_nhds hpoint)
  · exact fderiv_eq_sum_of_weak_equation_on_superset Finset.univ hS hST
      (1, 0) (fun i => (0, chartModelBasis E i)) hweighted (fun i _ => hflux i)
      hweak _ hpoint

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/ScalarHeat/WeakChartEquation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/ScalarHeat/SmoothMetricWeakEquation.lean ======
section


noncomputable section

open Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]

theorem hasDerivAt_of_metricFamilySmoothOn_chart_weak_equation
    {μ : Measure (ℝ × E)} [Measure.IsAddHaarMeasure μ]
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {J : Set ℝ} (hJ : IsOpen J)
    (hJreg : J ⊆ D.regular) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (J ×ˢ univ))
    (α : M) {t r : ℝ} (ht : t ∈ J) {x : M}
    (hx : x ∈ (chartAt H α).source) {T : Set (ℝ × E)}
    (hT : J ×ˢ interior (extChartAt I α).target ⊆ T)
    (hρ : HasDerivAt
      (fun s => chartDensityOnE (I := I) (g s) α (extChartAt I α x))
      (r * chartDensityOnE (I := I) (g t) α (extChartAt I α x)) t)
    (hweak : ∀ φ : ℝ × E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ T →
      (∫ p in T, (chartDensityOnE (I := I) (g p.1) α p.2 *
        u p.1 ((extChartAt I α).symm p.2)) * fderiv ℝ φ p (1, 0) ∂μ) =
      ∑ i : Fin (Module.finrank ℝ E), ∫ p in T,
        chartVossWeylIntegrand (I := I) (g p.1) α (u p.1) i p.2 *
          fderiv ℝ φ p (0, chartModelBasis E i) ∂μ) :
    HasDerivAt (fun s => u s x)
      (laplacian (I := I) (LeviCivita (I := I) (g t)) (g t) (u t) x -
        r * u t x) t := by
  have hxext : x ∈ (extChartAt I α).source := by
    rwa [extChartAt_source_eq_chartAt_source (I := I)]
  have hxtarget : extChartAt I α x ∈ interior (extChartAt I α).target := by
    rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
    exact (extChartAt I α).map_source hxext
  have huslice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun y => ⟨ht, mem_univ y⟩)
  apply hasDerivAt_of_chart_weighted_weak_equation (μ := μ) g u α hx
    (hJ.prod isOpen_interior) hT ⟨ht, hxtarget⟩ huslice hρ
  · exact (chartDensity_mul_scalar_contDiffOn_of_metricFamilySmoothOn hg hJreg hu α).of_le
      (by simp)
  · intro i
    exact (chartVossWeylIntegrand_contDiffOn_of_metricFamilySmoothOn hg hJreg
      hJ.uniqueDiffOn hu α i).of_le (by simp)
  · exact hweak

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/ScalarHeat/SmoothMetricWeakEquation.lean ======
