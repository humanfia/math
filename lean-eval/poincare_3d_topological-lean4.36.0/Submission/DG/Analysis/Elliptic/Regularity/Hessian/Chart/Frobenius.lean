-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/SmoothCase/PairingIdentification.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/SmoothCase/TensorChartSmooth.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Chart/Invariance.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Chart/Matrix.lean, DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Chart/Frobenius.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.Regularity.Hessian.Pairing.LaplacianDomain
import Submission.DG.Analysis.Elliptic.Regularity.Iterated.Defs
import Submission.DG.Geometry.Curvature.Bochner.Scalar.CoordinateFormula
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Hessian

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/SmoothCase/PairingIdentification.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace HessianBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.HessianLpClass
open DifferentialGeometry.Analysis.Laplacian.HessianPairingChart
open DifferentialGeometry.Analysis.Laplacian.HessianPairingLapDom
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
private lemma h1ComplToLp_smoothToH1Compl_coeFn_aeEq_smooth
    (g : SmoothRiemannianMetric I M) (v : SmoothScalar g) :
    ((H1ComplToLp (I := I) (M := M) g
        (smoothToH1Compl (I := I) (M := M) g v) :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
    v.toFun := by
  classical
  rw [H1ComplToLp_smoothToH1Compl (I := I) (M := M) g v]
  change ((v.memLp_two.toLp v.toFun :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g] v.toFun
  exact MemLp.coeFn_toLp v.memLp_two

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma h1ComplToLp_smoothToH1Compl_measurable
    (g : SmoothRiemannianMetric I M) (v : SmoothScalar g) :
    Measurable
      ((H1ComplToLp (I := I) (M := M) g
        (smoothToH1Compl (I := I) (M := M) g v) :
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) :=
  (Lp.stronglyMeasurable _).measurable

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma smoothScalar_toFun_measurable
    {g : SmoothRiemannianMetric I M} (v : SmoothScalar g) :
    Measurable (v.toFun : M → ℝ) :=
  v.smooth.continuous.measurable

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushed_smoothToH1Compl_coeFn_aeEq_chartPushed_v
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g
          (smoothToH1Compl (I := I) (M := M) g v) :
        Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ) =ᵐ[
      (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
    chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun := by
  classical
  have h_meas_u := h1ComplToLp_smoothToH1Compl_measurable
    (I := I) (M := M) g v
  have h_meas_v := smoothScalar_toFun_measurable (I := I) (M := M) (g := g) v
  have h_ae := h1ComplToLp_smoothToH1Compl_coeFn_aeEq_smooth
    (I := I) (M := M) g v
  change ((H1ComplToLp (I := I) (M := M) g
      (smoothToH1Compl (I := I) (M := M) g v) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : M → ℝ)
      =ᵐ[riemannianMeasure (I := I) g (chartAtlasPOU I M)]
    v.toFun at h_ae
  exact chartPushed_aeEq_of_ae_eq_riemannianMeasure
    (I := I) (M := M) g α h_meas_u h_meas_v h_ae

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianDomainHessianChart_smooth_aeEq
    (g : SmoothRiemannianMetric I M) (α : M)
    (v : SmoothScalar g) (i j : Fin (Module.finrank ℝ E)) :
    laplacianDomainHessianChart (I := I) (M := M) g α
        (u_h := smoothToH1Compl (I := I) (M := M) g v) i j
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 j
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 i
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun)
          (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  exact laplacianDomainHessianChart_smooth_case
    (I := I) (M := M) g α v i j
    (chartPushed_smoothToH1Compl_coeFn_aeEq_chartPushed_v
      (I := I) (M := M) g α v)

noncomputable def chartPushedEuclidHessian
    {g : SmoothRiemannianMetric I M} (α : M) (v : SmoothScalar g)
    (i j : Fin (Module.finrank ℝ E)) (y : EuclN) : ℝ :=
  DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
      (d := Module.finrank ℝ E) 2 j
    (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 i
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun)
      (chartTargetEuclid (I := I) (M := M) α))
    (chartTargetEuclid (I := I) (M := M) α) y

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma chartPushedEuclidHessian_def
    {g : SmoothRiemannianMetric I M} (α : M) (v : SmoothScalar g)
    (i j : Fin (Module.finrank ℝ E)) (y : EuclN) :
    chartPushedEuclidHessian (I := I) (M := M) (g := g) α v i j y =
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 j
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 i
          (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun)
          (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) y := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem laplacianDomainHessianChart_eq_chartPushedEuclidHessian_aeEq
    (g : SmoothRiemannianMetric I M) (α : M)
    (v : SmoothScalar g) (i j : Fin (Module.finrank ℝ E)) :
    laplacianDomainHessianChart (I := I) (M := M) g α
        (u_h := smoothToH1Compl (I := I) (M := M) g v) i j
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      chartPushedEuclidHessian (I := I) (M := M) (g := g) α v i j :=
  laplacianDomainHessianChart_smooth_aeEq (I := I) (M := M) g α v i j

noncomputable def smoothEuclidHessianPairingChart
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          invGramOnEuclid (I := I) g α i k y *
            invGramOnEuclid (I := I) g α j l y *
            chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y *
            chartPushedEuclidHessian (I := I) (M := M) (g := g) α v k l y

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma smoothEuclidHessianPairingChart_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) :
    smoothEuclidHessianPairingChart (I := I) (M := M) g α φ v y =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              invGramOnEuclid (I := I) g α i k y *
                invGramOnEuclid (I := I) g α j l y *
                chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y *
                chartPushedEuclidHessian (I := I) (M := M) (g := g) α v k l y := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem hessPairingChartLocal_smoothCase_aeEq_smoothEuclidPairing
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    hessPairingChartLocal (I := I) (M := M) g α φ
        (u_h := smoothToH1Compl (I := I) (M := M) g v)
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      smoothEuclidHessianPairingChart (I := I) (M := M) g α φ v := by
  classical
  set n := Module.finrank ℝ E
  have h_per_kl : ∀ (k l : Fin n),
      ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
        laplacianDomainHessianChart (I := I) (M := M) g α
            (u_h := smoothToH1Compl (I := I) (M := M) g v) k l y =
          chartPushedEuclidHessian (I := I) (M := M) (g := g) α v k l y := by
    intro k l
    exact laplacianDomainHessianChart_eq_chartPushedEuclidHessian_aeEq
      (I := I) (M := M) g α v k l
  have h_pair_all : ∀ (p : Fin n × Fin n),
      ∀ᵐ y ∂((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)),
        laplacianDomainHessianChart (I := I) (M := M) g α
            (u_h := smoothToH1Compl (I := I) (M := M) g v) p.1 p.2 y =
          chartPushedEuclidHessian (I := I) (M := M) (g := g) α v p.1 p.2 y := by
    intro ⟨k, l⟩
    exact h_per_kl k l
  have h_all : ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α)),
        ∀ (p : Fin n × Fin n),
          laplacianDomainHessianChart (I := I) (M := M) g α
              (u_h := smoothToH1Compl (I := I) (M := M) g v) p.1 p.2 y =
            chartPushedEuclidHessian (I := I) (M := M) (g := g) α v p.1 p.2 y :=
    ae_all_iff.mpr h_pair_all
  filter_upwards [h_all] with y hy
  rw [hessPairingChartLocal_def (I := I) (M := M) g α φ
    (u_h := smoothToH1Compl (I := I) (M := M) g v) y,
    smoothEuclidHessianPairingChart_def
    (I := I) (M := M) g α φ v y]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [hy (k, l)]

noncomputable def hessPairingSmoothOnEuclid
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) : ℝ :=
  hessPairingChart (I := I) g φ
    (smoothScalarToContMDiffMap (I := I) (g := g) v)
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma hessPairingSmoothOnEuclid_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) :
    hessPairingSmoothOnEuclid (I := I) (M := M) g α φ v y =
      hessPairingChart (I := I) g φ
        (smoothScalarToContMDiffMap (I := I) (g := g) v)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem hessPairingChartLocal_smoothCase_aeEq_smoothOnEuclid_of_pointwise
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_chart_pointwise :
      smoothEuclidHessianPairingChart (I := I) (M := M) g α φ v
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
        hessPairingSmoothOnEuclid (I := I) (M := M) g α φ v) :
    hessPairingChartLocal (I := I) (M := M) g α φ
        (u_h := smoothToH1Compl (I := I) (M := M) g v)
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      hessPairingSmoothOnEuclid (I := I) (M := M) g α φ v :=
  (hessPairingChartLocal_smoothCase_aeEq_smoothEuclidPairing
    (I := I) (M := M) g α φ v).trans h_chart_pointwise

theorem hessPairingLpOnLapDom_eq_hessPairingSmoothLp_of_globalHypothesis
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_global :
      hessPairingMOnLapDom (I := I) (M := M) g φ
        (u_h := smoothToH1Compl (I := I) (M := M) g v)
        =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
        hessPairingChart (I := I) g φ
          (smoothScalarToContMDiffMap (I := I) (g := g) v)) :
    hessPairingLpOnLapDom (I := I) (M := M) g φ
        (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v) =
      hessPairingSmoothLp (I := I) (M := M) g φ v := by
  classical
  apply MeasureTheory.Lp.ext
  have h_LHS_coeFn := hessPairingLpOnLapDom_coeFn
    (I := I) (M := M) g φ
    (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v)
  have h_RHS_coeFn := hessPairingSmoothLp_coeFn
    (I := I) (M := M) g φ v
  exact h_LHS_coeFn.trans (h_global.trans h_RHS_coeFn.symm)

theorem hessPairingLpOnLapDom_eq_hessPairingSmoothLp_of_chart_global
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_chart_global :
      hessPairingMOnLapDom (I := I) (M := M) g φ
        (u_h := smoothToH1Compl (I := I) (M := M) g v)
        =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
        hessPairingChart (I := I) g φ
          (smoothScalarToContMDiffMap (I := I) (g := g) v)) :
    hessPairingLpOnLapDom (I := I) (M := M) g φ
        (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v) =
      hessPairingSmoothLp (I := I) (M := M) g φ v :=
  hessPairingLpOnLapDom_eq_hessPairingSmoothLp_of_globalHypothesis
    (I := I) (M := M) g φ v h_chart_global

omit [NeZero (Module.finrank ℝ E)] in
theorem hessPairingMOnLapDom_eq_hessPairingChart_of_per_chart
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_per_chart : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M), ∀ x : M,
      hessPairingMChartContribution (I := I) (M := M) g φ α
        (u_h := smoothToH1Compl (I := I) (M := M) g v) x =
        (chartAtlasPOU I M α : M → ℝ) x *
          hessPairingChart (I := I) g φ
            (smoothScalarToContMDiffMap (I := I) (g := g) v) x)
    (x : M) :
    hessPairingMOnLapDom (I := I) (M := M) g φ
        (u_h := smoothToH1Compl (I := I) (M := M) g v) x =
      hessPairingChart (I := I) g φ
        (smoothScalarToContMDiffMap (I := I) (g := g) v) x := by
  classical
  rw [hessPairingMOnLapDom_def
    (I := I) (M := M) g φ
    (u_h := smoothToH1Compl (I := I) (M := M) g v) x]
  have h_sum_eq :
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        hessPairingMChartContribution (I := I) (M := M) g φ α
        (u_h := smoothToH1Compl (I := I) (M := M) g v) x =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        (chartAtlasPOU I M α : M → ℝ) x *
          hessPairingChart (I := I) g φ
            (smoothScalarToContMDiffMap (I := I) (g := g) v) x := by
    apply Finset.sum_congr rfl
    intro α hα
    exact h_per_chart α hα x
  rw [h_sum_eq]
  rw [← Finset.sum_mul]
  rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartAtlasPOU_finset_sum_eq_one
    (I := I) (M := M) x]
  rw [one_mul]

theorem hessPairingLpOnLapDom_eq_hessPairingSmoothLp_of_per_chart_pointwise
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_per_chart : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M), ∀ x : M,
      hessPairingMChartContribution (I := I) (M := M) g φ α
        (u_h := smoothToH1Compl (I := I) (M := M) g v) x =
        (chartAtlasPOU I M α : M → ℝ) x *
          hessPairingChart (I := I) g φ
            (smoothScalarToContMDiffMap (I := I) (g := g) v) x) :
    hessPairingLpOnLapDom (I := I) (M := M) g φ
        (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v) =
      hessPairingSmoothLp (I := I) (M := M) g φ v := by
  classical
  refine hessPairingLpOnLapDom_eq_hessPairingSmoothLp_of_globalHypothesis
    (I := I) (M := M) g φ v ?_
  refine Filter.Eventually.of_forall ?_
  intro x
  exact hessPairingMOnLapDom_eq_hessPairingChart_of_per_chart
    (I := I) (M := M) g φ v h_per_chart x

omit [NeZero (Module.finrank ℝ E)] in
private lemma hessPairingMOnLapDom_eq_pointwise_at
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (x : M)
    (h_per_chart_at_x : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      hessPairingMChartContribution (I := I) (M := M) g φ α
        (u_h := smoothToH1Compl (I := I) (M := M) g v) x =
        (chartAtlasPOU I M α : M → ℝ) x *
          hessPairingChart (I := I) g φ
            (smoothScalarToContMDiffMap (I := I) (g := g) v) x) :
    hessPairingMOnLapDom (I := I) (M := M) g φ
        (u_h := smoothToH1Compl (I := I) (M := M) g v) x =
      hessPairingChart (I := I) g φ
        (smoothScalarToContMDiffMap (I := I) (g := g) v) x := by
  classical
  rw [hessPairingMOnLapDom_def
    (I := I) (M := M) g φ
    (u_h := smoothToH1Compl (I := I) (M := M) g v) x]
  have h_sum_eq :
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        hessPairingMChartContribution (I := I) (M := M) g φ α
        (u_h := smoothToH1Compl (I := I) (M := M) g v) x =
      ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        (chartAtlasPOU I M α : M → ℝ) x *
          hessPairingChart (I := I) g φ
            (smoothScalarToContMDiffMap (I := I) (g := g) v) x := by
    apply Finset.sum_congr rfl
    intro α hα
    exact h_per_chart_at_x α hα
  rw [h_sum_eq]
  rw [← Finset.sum_mul]
  rw [DifferentialGeometry.Analysis.Sobolev.Chart.chartAtlasPOU_finset_sum_eq_one
    (I := I) (M := M) x]
  rw [one_mul]

theorem hessPairingLpOnLapDom_eq_hessPairingSmoothLp_of_per_chart_ae
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_per_chart_ae : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      hessPairingMChartContribution (I := I) (M := M) g φ α
        (u_h := smoothToH1Compl (I := I) (M := M) g v)
        =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
        (fun x : M => (chartAtlasPOU I M α : M → ℝ) x *
          hessPairingChart (I := I) g φ
            (smoothScalarToContMDiffMap (I := I) (g := g) v) x)) :
    hessPairingLpOnLapDom (I := I) (M := M) g φ
        (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v) =
      hessPairingSmoothLp (I := I) (M := M) g φ v := by
  classical
  refine hessPairingLpOnLapDom_eq_hessPairingSmoothLp_of_globalHypothesis
    (I := I) (M := M) g φ v ?_
  have h_union_null :
      (riemannianVolumeMeasure (I := I) (M := M) g)
        (⋃ α ∈ chartAtlasPOUFinset (I := I) (M := M),
          {x : M |
            hessPairingMChartContribution (I := I) (M := M) g φ α
        (u_h := smoothToH1Compl (I := I) (M := M) g v) x ≠
              (chartAtlasPOU I M α : M → ℝ) x *
                hessPairingChart (I := I) g φ
                  (smoothScalarToContMDiffMap (I := I) (g := g) v) x}) = 0 := by
    have h_count : (chartAtlasPOUFinset (I := I) (M := M) : Set M).Countable :=
      (chartAtlasPOUFinset (I := I) (M := M)).countable_toSet
    refine (MeasureTheory.measure_biUnion_null_iff h_count).mpr ?_
    intro α hα
    have h_ae := h_per_chart_ae α hα
    rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at h_ae
    exact h_ae
  have h_all_ae : ∀ᵐ x ∂(riemannianVolumeMeasure (I := I) (M := M) g),
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        hessPairingMChartContribution (I := I) (M := M) g φ α
        (u_h := smoothToH1Compl (I := I) (M := M) g v) x =
          (chartAtlasPOU I M α : M → ℝ) x *
            hessPairingChart (I := I) g φ
              (smoothScalarToContMDiffMap (I := I) (g := g) v) x := by
    rw [MeasureTheory.ae_iff]
    refine MeasureTheory.measure_mono_null ?_ h_union_null
    intro x hx
    simp only [Set.mem_ofPred_eq, not_forall] at hx
    obtain ⟨α, hα_in_finset, hα_ne⟩ := hx
    simp only [Set.mem_iUnion]
    exact ⟨α, hα_in_finset, hα_ne⟩
  filter_upwards [h_all_ae] with x h_x_per_chart
  exact hessPairingMOnLapDom_eq_pointwise_at
    (I := I) (M := M) g φ v x h_x_per_chart

theorem hessPairingLpOnLapDom_eq_hessPairingSmoothLp_connector
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_global :
      hessPairingMOnLapDom (I := I) (M := M) g φ
        (u_h := smoothToH1Compl (I := I) (M := M) g v)
        =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
        hessPairingChart (I := I) g φ
          (smoothScalarToContMDiffMap (I := I) (g := g) v)) :
    hessPairingLpOnLapDom (I := I) (M := M) g φ
        (DifferentialGeometry.Analysis.Laplacian.laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1
          (Analysis.Laplacian.GradInnerLpIdentity.smoothToH1Compl_mem_laplacianDomainPow_two
            (I := I) (M := M) g v)) =
      hessPairingSmoothLp (I := I) (M := M) g φ v :=
  hessPairingLpOnLapDom_eq_hessPairingSmoothLp_of_globalHypothesis
    (I := I) (M := M) g φ v h_global

theorem hessPairingLpOnLapDom_eq_hessPairingSmoothLp_connector_perChart_ae
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_per_chart_ae : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      hessPairingMChartContribution (I := I) (M := M) g φ α
        (u_h := smoothToH1Compl (I := I) (M := M) g v)
        =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
        (fun x : M => (chartAtlasPOU I M α : M → ℝ) x *
          hessPairingChart (I := I) g φ
            (smoothScalarToContMDiffMap (I := I) (g := g) v) x)) :
    hessPairingLpOnLapDom (I := I) (M := M) g φ
        (DifferentialGeometry.Analysis.Laplacian.laplacianDomainPow_succ_subset_laplacianDomain
          (I := I) (M := M) g 1
          (Analysis.Laplacian.GradInnerLpIdentity.smoothToH1Compl_mem_laplacianDomainPow_two
            (I := I) (M := M) g v)) =
      hessPairingSmoothLp (I := I) (M := M) g φ v :=
  hessPairingLpOnLapDom_eq_hessPairingSmoothLp_of_per_chart_ae
    (I := I) (M := M) g φ v h_per_chart_ae

end HessianBridge
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/SmoothCase/PairingIdentification.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/SmoothCase/TensorChartSmooth.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace HessianTensorChartSmooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.HessianLpClass
open DifferentialGeometry.Analysis.Laplacian.HessianPairingChart
open DifferentialGeometry.Analysis.Laplacian.HessianPairingLapDom
open DifferentialGeometry.Analysis.Laplacian.HessianBridge
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def chartHessianVOnEuclid
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) : ℝ :=
  chartHessianTensor (I := I) g α v.toFun k l
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma chartHessianVOnEuclid_def
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) :
    chartHessianVOnEuclid (I := I) (M := M) g α v k l y =
      chartHessianTensor (I := I) g α v.toFun k l
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := rfl

noncomputable def chartPushedChristoffelCorrection
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) : ℝ :=
  ∑ m : Fin (Module.finrank ℝ E),
    chartChristoffel (I := I) g α k l m ((toEuclidean (E := E)).symm y) *
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (scalarOnE (I := I) α v.toFun)
        ((toEuclidean (E := E)).symm y)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma chartPushedChristoffelCorrection_def
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) :
    chartPushedChristoffelCorrection (I := I) (M := M) g α v k l y =
      ∑ m : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g α k l m ((toEuclidean (E := E)).symm y) *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (scalarOnE (I := I) α v.toFun)
            ((toEuclidean (E := E)).symm y) := rfl

omit [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartHessianVOnEuclid_eq_plain_minus_chris_on_chart_target
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    chartHessianVOnEuclid (I := I) (M := M) g α v k l y =
      chartIteratedPartialDeriv (I := I) α v.toFun k l ((toEuclidean (E := E)).symm y) -
        chartPushedChristoffelCorrection (I := I) (M := M) g α v k l y := by
  classical
  rw [chartHessianVOnEuclid_def, chartHessianTensor_def,
    chartPushedChristoffelCorrection_def]
  have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
    toEuclidean_symm_mem_target (I := I) hy
  have h_inv : extChartAt I α
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      (toEuclidean (E := E)).symm y :=
    (extChartAt I α).right_inv hy_target
  rw [h_inv]

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedChristoffelCorrection_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) :
    ContinuousOn (chartPushedChristoffelCorrection (I := I) (M := M) g α v k l)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold chartPushedChristoffelCorrection
  refine continuousOn_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun m _ => ?_)
  have h_toE_cont : Continuous (fun y : EuclN => (toEuclidean (E := E)).symm y) :=
    (toEuclidean (E := E)).symm.continuous
  have h_int_eq_target : interior (extChartAt I α).target = (extChartAt I α).target :=
    (isOpen_extChartAt_target (I := I) α).interior_eq
  have h_chris_cont : ContinuousOn (chartChristoffel (I := I) g α k l m)
      (extChartAt I α).target := by
    rw [← h_int_eq_target]
    exact (chartChristoffel_contDiffOn_interior (I := I) g α k l m).continuousOn
  have h_smooth_target : ContDiffOn ℝ ∞ (scalarOnE (I := I) α v.toFun)
      (extChartAt I α).target :=
    scalarOnE_contDiffOn (I := I) α v.smooth
  have h_pd_cont : ContinuousOn
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (scalarOnE (I := I) α v.toFun))
      (extChartAt I α).target := by
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    rw [← h_int_eq_target]
    have h_smooth_int : ContDiffOn ℝ ∞ (scalarOnE (I := I) α v.toFun)
        (interior (extChartAt I α).target) := h_smooth_target.mono interior_subset
    have h_fder : ContDiffOn ℝ ∞
        (fderiv ℝ (scalarOnE (I := I) α v.toFun))
        (interior (extChartAt I α).target) :=
      h_smooth_int.fderiv_of_isOpen isOpen_interior
        (by rw [ENat.coe_top_add_one])
    exact (h_fder.clm_apply contDiffOn_const).continuousOn
  have h_maps : MapsTo (fun y : EuclN => (toEuclidean (E := E)).symm y)
      (chartTargetEuclid (I := I) (M := M) α) (extChartAt I α).target := fun y hy =>
    toEuclidean_symm_mem_target (I := I) hy
  have h_chris_comp : ContinuousOn
      (fun y : EuclN => chartChristoffel (I := I) g α k l m
        ((toEuclidean (E := E)).symm y))
      (chartTargetEuclid (I := I) (M := M) α) :=
    h_chris_cont.comp h_toE_cont.continuousOn h_maps
  have h_pd_comp : ContinuousOn
      (fun y : EuclN => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (scalarOnE (I := I) α v.toFun)
        ((toEuclidean (E := E)).symm y))
      (chartTargetEuclid (I := I) (M := M) α) :=
    h_pd_cont.comp h_toE_cont.continuousOn h_maps
  exact h_chris_comp.mul h_pd_comp

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartHessianVOnEuclid_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) :
    ContinuousOn (chartHessianVOnEuclid (I := I) (M := M) g α v k l)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hrewrite : ∀ y ∈ chartTargetEuclid (I := I) (M := M) α,
      chartHessianVOnEuclid (I := I) (M := M) g α v k l y =
        chartIteratedPartialDeriv (I := I) α v.toFun k l
          ((toEuclidean (E := E)).symm y) -
        chartPushedChristoffelCorrection (I := I) (M := M) g α v k l y :=
    fun y hy =>
      chartHessianVOnEuclid_eq_plain_minus_chris_on_chart_target
        (I := I) (M := M) g α v k l hy
  refine ContinuousOn.congr ?_ hrewrite
  refine ContinuousOn.fun_sub ?_ ?_
  · have h_toE_cont : Continuous (fun y : EuclN => (toEuclidean (E := E)).symm y) :=
      (toEuclidean (E := E)).symm.continuous
    have h_smooth_target : ContDiffOn ℝ ∞ (scalarOnE (I := I) α v.toFun)
        (extChartAt I α).target :=
      scalarOnE_contDiffOn (I := I) α v.smooth
    have h_smooth_iter : ContDiffOn ℝ ∞
        (chartIteratedPartialDeriv (I := I) α v.toFun k l)
        (extChartAt I α).target := by
      unfold chartIteratedPartialDeriv DifferentialGeometry.Tensor.Coordinates.partialDeriv
      have h_fder1 : ContDiffOn ℝ ∞
          (fderiv ℝ (scalarOnE (I := I) α v.toFun))
          (extChartAt I α).target :=
        h_smooth_target.fderiv_of_isOpen (isOpen_extChartAt_target (I := I) α)
          (by rw [ENat.coe_top_add_one])
      have h_pd_j : ContDiffOn ℝ ∞
          (fun z : E => fderiv ℝ (scalarOnE (I := I) α v.toFun) z
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l))
          (extChartAt I α).target :=
        h_fder1.clm_apply contDiffOn_const
      have h_fder2 : ContDiffOn ℝ ∞
          (fderiv ℝ (fun z : E => fderiv ℝ (scalarOnE (I := I) α v.toFun) z
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l)))
          (extChartAt I α).target :=
        h_pd_j.fderiv_of_isOpen (isOpen_extChartAt_target (I := I) α)
          (by rw [ENat.coe_top_add_one])
      exact h_fder2.clm_apply contDiffOn_const
    have h_maps : MapsTo (fun y : EuclN => (toEuclidean (E := E)).symm y)
        (chartTargetEuclid (I := I) (M := M) α) (extChartAt I α).target := fun y hy =>
      toEuclidean_symm_mem_target (I := I) hy
    exact h_smooth_iter.continuousOn.comp h_toE_cont.continuousOn h_maps
  · exact chartPushedChristoffelCorrection_continuousOn (I := I) (M := M) g α v k l

noncomputable def smoothTensorPairingChart
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          invGramOnEuclid (I := I) g α i k y *
            invGramOnEuclid (I := I) g α j l y *
            chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y *
            chartHessianVOnEuclid (I := I) (M := M) g α v k l y

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma smoothTensorPairingChart_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) :
    smoothTensorPairingChart (I := I) (M := M) g α φ v y =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              invGramOnEuclid (I := I) g α i k y *
                invGramOnEuclid (I := I) g α j l y *
                chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y *
                chartHessianVOnEuclid (I := I) (M := M) g α v k l y := rfl

omit [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma invGramOnEuclid_continuousOn_chartTargetEuclid
    (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (invGramOnEuclid (I := I) g α i j)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold invGramOnEuclid
  have h_toE_cont : Continuous (fun y : EuclN => (toEuclidean (E := E)).symm y) :=
    (toEuclidean (E := E)).symm.continuous
  have h_invGram_smooth : ContDiffOn ℝ ∞ (chartInvGramOnE (I := I) g α i j)
      (extChartAt I α).target :=
    chartInvGramOnE_contDiffOn (I := I) g α i j
  have h_invGram_cont : ContinuousOn (chartInvGramOnE (I := I) g α i j)
      (extChartAt I α).target := h_invGram_smooth.continuousOn
  have h_maps : MapsTo (fun y : EuclN => (toEuclidean (E := E)).symm y)
      (chartTargetEuclid (I := I) (M := M) α) (extChartAt I α).target := fun y hy =>
    toEuclidean_symm_mem_target (I := I) hy
  have hcomp : ContinuousOn (fun y : EuclN => chartInvGramOnE (I := I) g α i j
      ((toEuclidean (E := E)).symm y))
      (chartTargetEuclid (I := I) (M := M) α) :=
    h_invGram_cont.comp h_toE_cont.continuousOn h_maps
  refine hcomp.congr ?_
  intro y _hy
  rfl

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothTensorPairingChart_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    ContinuousOn (smoothTensorPairingChart (I := I) (M := M) g α φ v)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold smoothTensorPairingChart
  refine continuousOn_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun i _ => ?_)
  refine continuousOn_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun j _ => ?_)
  refine continuousOn_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun k _ => ?_)
  refine continuousOn_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun l _ => ?_)
  have h_G_ik : ContinuousOn (invGramOnEuclid (I := I) g α i k)
      (chartTargetEuclid (I := I) (M := M) α) :=
    invGramOnEuclid_continuousOn_chartTargetEuclid (I := I) (M := M) g α i k
  have h_G_jl : ContinuousOn (invGramOnEuclid (I := I) g α j l)
      (chartTargetEuclid (I := I) (M := M) α) :=
    invGramOnEuclid_continuousOn_chartTargetEuclid (I := I) (M := M) g α j l
  have h_Hphi : ContinuousOn (chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j)
      (chartTargetEuclid (I := I) (M := M) α) :=
    chartHessianPhiOnEuclid_continuousOn (I := I) (M := M) g α φ i j
  have h_Hv : ContinuousOn (chartHessianVOnEuclid (I := I) (M := M) g α v k l)
      (chartTargetEuclid (I := I) (M := M) α) :=
    chartHessianVOnEuclid_continuousOn (I := I) (M := M) g α v k l
  exact (((h_G_ik.mul h_G_jl).mul h_Hphi).mul h_Hv)

noncomputable def cutoffHessianV
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) : ℝ :=
  chartCutoffα (I := I) (M := M) α y *
    chartHessianVOnEuclid (I := I) (M := M) g α v k l y

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma cutoffHessianV_def
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) (y : EuclN) :
    cutoffHessianV (I := I) (M := M) g α v k l y =
      chartCutoffα (I := I) (M := M) α y *
        chartHessianVOnEuclid (I := I) (M := M) g α v k l y := rfl

noncomputable def cutoffHessianPhiPub
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E)) (y : EuclN) : ℝ :=
  chartCutoffα (I := I) (M := M) α y *
    chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma cutoffHessianPhiPub_def
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E)) (y : EuclN) :
    cutoffHessianPhiPub (I := I) (M := M) g α φ i j y =
      chartCutoffα (I := I) (M := M) α y *
        chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffHessianV_continuous
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) :
    Continuous (cutoffHessianV (I := I) (M := M) g α v k l) := by
  classical
  set η := chartCutoffα (I := I) (M := M) α with hη_def
  set Ω := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set Kη : Set EuclN := tsupport η with hKη_def
  have hη_cont : Continuous η :=
    (chartCutoffα_smooth (I := I) (M := M) α).continuous
  have hKη_compact : IsCompact Kη :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  have hKη_sub_Ω : Kη ⊆ Ω := chartCutoffα_tsupport (I := I) (M := M) α
  have hΩ_open : IsOpen Ω :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_zero_off : ∀ y : EuclN, y ∉ Kη →
      cutoffHessianV (I := I) (M := M) g α v k l y = 0 := by
    intro y hy
    have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
      image_eq_zero_of_notMem_tsupport hy
    unfold cutoffHessianV
    rw [hη_zero, zero_mul]
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hyKη : y ∈ Kη
  · have hyΩ : y ∈ Ω := hKη_sub_Ω hyKη
    have hH_cont_at : ContinuousAt (chartHessianVOnEuclid (I := I) (M := M) g α v k l) y :=
      (chartHessianVOnEuclid_continuousOn (I := I) (M := M) g α v k l).continuousAt
        (hΩ_open.mem_nhds hyΩ)
    have hη_cont_at : ContinuousAt η y := hη_cont.continuousAt
    exact hη_cont_at.mul hH_cont_at
  · have h_nbd : (Kη)ᶜ ∈ 𝓝 y :=
      (isClosed_tsupport η).isOpen_compl.mem_nhds hyKη
    have h_eventually_zero :
        cutoffHessianV (I := I) (M := M) g α v k l =ᶠ[𝓝 y]
          (fun _ => (0 : ℝ)) := by
      filter_upwards [h_nbd] with z hz
      exact h_zero_off z hz
    exact (continuousAt_const (y := (0 : ℝ))).congr h_eventually_zero.symm

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffHessianPhiPub_continuous
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E)) :
    Continuous (cutoffHessianPhiPub (I := I) (M := M) g α φ i j) := by
  classical
  set η := chartCutoffα (I := I) (M := M) α with hη_def
  set Ω := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  set Kη : Set EuclN := tsupport η with hKη_def
  have hη_cont : Continuous η :=
    (chartCutoffα_smooth (I := I) (M := M) α).continuous
  have hKη_compact : IsCompact Kη :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  have hKη_sub_Ω : Kη ⊆ Ω := chartCutoffα_tsupport (I := I) (M := M) α
  have hΩ_open : IsOpen Ω :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_zero_off : ∀ y : EuclN, y ∉ Kη →
      cutoffHessianPhiPub (I := I) (M := M) g α φ i j y = 0 := by
    intro y hy
    have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
      image_eq_zero_of_notMem_tsupport hy
    unfold cutoffHessianPhiPub
    rw [hη_zero, zero_mul]
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hyKη : y ∈ Kη
  · have hyΩ : y ∈ Ω := hKη_sub_Ω hyKη
    have hH_cont_at : ContinuousAt (chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j) y :=
      (chartHessianPhiOnEuclid_continuousOn (I := I) (M := M) g α φ i j).continuousAt
        (hΩ_open.mem_nhds hyΩ)
    have hη_cont_at : ContinuousAt η y := hη_cont.continuousAt
    exact hη_cont_at.mul hH_cont_at
  · have h_nbd : (Kη)ᶜ ∈ 𝓝 y :=
      (isClosed_tsupport η).isOpen_compl.mem_nhds hyKη
    have h_eventually_zero :
        cutoffHessianPhiPub (I := I) (M := M) g α φ i j =ᶠ[𝓝 y]
          (fun _ => (0 : ℝ)) := by
      filter_upwards [h_nbd] with z hz
      exact h_zero_off z hz
    exact (continuousAt_const (y := (0 : ℝ))).congr h_eventually_zero.symm

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffHessianV_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) :
    HasCompactSupport (cutoffHessianV (I := I) (M := M) g α v k l) := by
  classical
  have hKη_compact : IsCompact (tsupport (chartCutoffα (I := I) (M := M) α)) :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  refine HasCompactSupport.of_support_subset_isCompact hKη_compact ?_
  intro y hy
  simp only [Function.mem_support] at hy
  by_contra h_not_in
  apply hy
  have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
    image_eq_zero_of_notMem_tsupport h_not_in
  unfold cutoffHessianV
  rw [hη_zero, zero_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffHessianPhiPub_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E)) :
    HasCompactSupport (cutoffHessianPhiPub (I := I) (M := M) g α φ i j) := by
  classical
  have hKη_compact : IsCompact (tsupport (chartCutoffα (I := I) (M := M) α)) :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  refine HasCompactSupport.of_support_subset_isCompact hKη_compact ?_
  intro y hy
  simp only [Function.mem_support] at hy
  by_contra h_not_in
  apply hy
  have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
    image_eq_zero_of_notMem_tsupport h_not_in
  unfold cutoffHessianPhiPub
  rw [hη_zero, zero_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffHessianV_bounded
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : EuclN,
      |cutoffHessianV (I := I) (M := M) g α v k l y| ≤ C := by
  classical
  set η := chartCutoffα (I := I) (M := M) α with hη_def
  set Kη : Set EuclN := tsupport η with hKη_def
  have hKη_compact : IsCompact Kη :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  have h_cont : Continuous (cutoffHessianV (I := I) (M := M) g α v k l) :=
    cutoffHessianV_continuous (I := I) (M := M) g α v k l
  have h_zero_off : ∀ y : EuclN, y ∉ Kη →
      cutoffHessianV (I := I) (M := M) g α v k l y = 0 := by
    intro y hy
    have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
      image_eq_zero_of_notMem_tsupport hy
    unfold cutoffHessianV
    rw [hη_zero, zero_mul]
  by_cases hKη_ne : Kη.Nonempty
  · have h_norm_cont : ContinuousOn
        (fun y : EuclN => ‖cutoffHessianV (I := I) (M := M) g α v k l y‖) Kη :=
      h_cont.continuousOn.norm
    obtain ⟨y₀, _hy₀_K, hy₀_max⟩ :=
      hKη_compact.exists_isMaxOn hKη_ne h_norm_cont
    set C := ‖cutoffHessianV (I := I) (M := M) g α v k l y₀‖ with hC_def
    have hC_nn : 0 ≤ C := norm_nonneg _
    refine ⟨C, hC_nn, ?_⟩
    intro y
    by_cases hyK : y ∈ Kη
    · have h := hy₀_max hyK
      have h_eq : |cutoffHessianV (I := I) (M := M) g α v k l y| =
          ‖cutoffHessianV (I := I) (M := M) g α v k l y‖ := rfl
      rw [h_eq]; exact h
    · rw [h_zero_off y hyK, abs_zero]; exact hC_nn
  · refine ⟨0, le_refl 0, ?_⟩
    intro y
    have hy_notK : y ∉ Kη := fun hyK => hKη_ne ⟨y, hyK⟩
    rw [h_zero_off y hy_notK, abs_zero]

noncomputable def cutoffSmoothTensorPairingChart
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          cutoffInvGram (I := I) (M := M) g α i k y *
            cutoffInvGram (I := I) (M := M) g α j l y *
            cutoffHessianPhiPub (I := I) (M := M) g α φ i j y *
            cutoffHessianV (I := I) (M := M) g α v k l y

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma cutoffSmoothTensorPairingChart_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) :
    cutoffSmoothTensorPairingChart (I := I) (M := M) g α φ v y =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              cutoffInvGram (I := I) (M := M) g α i k y *
                cutoffInvGram (I := I) (M := M) g α j l y *
                cutoffHessianPhiPub (I := I) (M := M) g α φ i j y *
                cutoffHessianV (I := I) (M := M) g α v k l y := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffSmoothTensorPairingChart_continuous
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    Continuous (cutoffSmoothTensorPairingChart (I := I) (M := M) g α φ v) := by
  classical
  unfold cutoffSmoothTensorPairingChart
  refine continuous_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun i _ => ?_)
  refine continuous_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun j _ => ?_)
  refine continuous_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun k _ => ?_)
  refine continuous_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
    (fun l _ => ?_)
  have h_G_ik : Continuous (cutoffInvGram (I := I) (M := M) g α i k) :=
    cutoffInvGram_continuous (I := I) (M := M) g α i k
  have h_G_jl : Continuous (cutoffInvGram (I := I) (M := M) g α j l) :=
    cutoffInvGram_continuous (I := I) (M := M) g α j l
  have h_Hphi : Continuous (cutoffHessianPhiPub (I := I) (M := M) g α φ i j) :=
    cutoffHessianPhiPub_continuous (I := I) (M := M) g α φ i j
  have h_Hv : Continuous (cutoffHessianV (I := I) (M := M) g α v k l) :=
    cutoffHessianV_continuous (I := I) (M := M) g α v k l
  exact (((h_G_ik.mul h_G_jl).mul h_Hphi).mul h_Hv)

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffSmoothTensorPairingChart_hasCompactSupport
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    HasCompactSupport (cutoffSmoothTensorPairingChart (I := I) (M := M) g α φ v) := by
  classical
  have hKη_compact : IsCompact (tsupport (chartCutoffα (I := I) (M := M) α)) :=
    chartCutoffα_compactSupport (I := I) (M := M) α
  refine HasCompactSupport.of_support_subset_isCompact hKη_compact ?_
  intro y hy
  simp only [Function.mem_support] at hy
  by_contra h_not_in
  apply hy
  have hη_zero : chartCutoffα (I := I) (M := M) α y = 0 :=
    image_eq_zero_of_notMem_tsupport h_not_in
  unfold cutoffSmoothTensorPairingChart
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro l _
  have h_Hv_zero : cutoffHessianV (I := I) (M := M) g α v k l y = 0 := by
    unfold cutoffHessianV
    rw [hη_zero, zero_mul]
  rw [h_Hv_zero, mul_zero]

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffSmoothTensorPairingChart_memLp_two
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    MemLp (cutoffSmoothTensorPairingChart (I := I) (M := M) g α φ v) 2
      ((volume : Measure EuclN).restrict (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_cont : Continuous (cutoffSmoothTensorPairingChart (I := I) (M := M) g α φ v) :=
    cutoffSmoothTensorPairingChart_continuous (I := I) (M := M) g α φ v
  have h_support : HasCompactSupport (cutoffSmoothTensorPairingChart (I := I) (M := M) g α φ v) :=
    cutoffSmoothTensorPairingChart_hasCompactSupport (I := I) (M := M) g α φ v
  exact h_cont.memLp_of_hasCompactSupport h_support

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffHessianV_eq_chartHessianVOnEuclid_on_kernel
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g)
    (k l : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartImagePOUTsupport (I := I) (M := M) α) :
    cutoffHessianV (I := I) (M := M) g α v k l y =
      chartHessianVOnEuclid (I := I) (M := M) g α v k l y := by
  classical
  have hη_one : chartCutoffα (I := I) (M := M) α y = 1 :=
    chartCutoffα_eq_one_on_K (I := I) (M := M) α y hy
  unfold cutoffHessianV
  rw [hη_one, one_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffHessianPhiPub_eq_chartHessianPhiOnEuclid_on_kernel
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯)
    (i j : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartImagePOUTsupport (I := I) (M := M) α) :
    cutoffHessianPhiPub (I := I) (M := M) g α φ i j y =
      chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y := by
  classical
  have hη_one : chartCutoffα (I := I) (M := M) α y = 1 :=
    chartCutoffα_eq_one_on_K (I := I) (M := M) α y hy
  unfold cutoffHessianPhiPub
  rw [hη_one, one_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem cutoffSmoothTensorPairingChart_eq_on_kernel
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    {y : EuclN} (hy : y ∈ chartImagePOUTsupport (I := I) (M := M) α) :
    cutoffSmoothTensorPairingChart (I := I) (M := M) g α φ v y =
      smoothTensorPairingChart (I := I) (M := M) g α φ v y := by
  classical
  have hη_one : chartCutoffα (I := I) (M := M) α y = 1 :=
    chartCutoffα_eq_one_on_K (I := I) (M := M) α y hy
  rw [cutoffSmoothTensorPairingChart_def, smoothTensorPairingChart_def]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  unfold cutoffInvGram cutoffHessianPhiPub cutoffHessianV
  rw [hη_one]
  ring

noncomputable def smoothPairingChristoffelDiff
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) : ℝ :=
  smoothEuclidHessianPairingChart (I := I) (M := M) g α φ v y -
    smoothTensorPairingChart (I := I) (M := M) g α φ v y

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma smoothPairingChristoffelDiff_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) :
    smoothPairingChristoffelDiff (I := I) (M := M) g α φ v y =
      smoothEuclidHessianPairingChart (I := I) (M := M) g α φ v y -
        smoothTensorPairingChart (I := I) (M := M) g α φ v y := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem smoothEuclidHessianPairingChart_eq_tensor_plus_diff
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (y : EuclN) :
    smoothEuclidHessianPairingChart (I := I) (M := M) g α φ v y =
      smoothTensorPairingChart (I := I) (M := M) g α φ v y +
        smoothPairingChristoffelDiff (I := I) (M := M) g α φ v y := by
  rw [smoothPairingChristoffelDiff_def]
  ring

end HessianTensorChartSmooth
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/SmoothCase/TensorChartSmooth.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Chart/Invariance.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace HessianChartInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.HessianLpClass
open DifferentialGeometry.Analysis.Laplacian.HessianPairingChart
open DifferentialGeometry.Analysis.Laplacian.HessianPairingLapDom
open DifferentialGeometry.Analysis.Laplacian.HessianBridge
open DifferentialGeometry.Analysis.Laplacian.HessianTensorChartSmooth
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

noncomputable def hessPairingByChartα
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (x : M) : ℝ :=
  smoothTensorPairingChart (I := I) (M := M) g α φ v
    ((toEuclidean (E := E)) (extChartAt I α x))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma hessPairingByChartα_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) (x : M) :
    hessPairingByChartα (I := I) (M := M) g α φ v x =
      smoothTensorPairingChart (I := I) (M := M) g α φ v
        ((toEuclidean (E := E)) (extChartAt I α x)) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem smoothTensorPairingChart_eq_hessPairingByChartα_pullback
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    smoothTensorPairingChart (I := I) (M := M) g α φ v y =
      hessPairingByChartα (I := I) (M := M) g α φ v
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  unfold hessPairingByChartα
  have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
    toEuclidean_symm_mem_target (I := I) hy
  have h_chart_inv : extChartAt I α
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      (toEuclidean (E := E)).symm y :=
    (extChartAt I α).right_inv hy_target
  have h_toE_inv : (toEuclidean (E := E)) ((toEuclidean (E := E)).symm y) = y :=
    (toEuclidean (E := E)).apply_symm_apply y
  rw [h_chart_inv, h_toE_inv]

noncomputable def chartHessFrobeniusSqOnChartAlpha
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g α x i k *
            chartInvGramMatrix (I := I) g α x j l *
            chartHessianTensor (I := I) g α f i j x *
            chartHessianTensor (I := I) g α f k l x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma chartHessFrobeniusSqOnChartAlpha_def
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) :
    chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α f x =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g α x i k *
                chartInvGramMatrix (I := I) g α x j l *
                chartHessianTensor (I := I) g α f i j x *
                chartHessianTensor (I := I) g α f k l x := rfl

noncomputable def chartHessFrobeniusPairOnChartAlpha
    (g : SmoothRiemannianMetric I M) (α : M) (f f' : M → ℝ) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g α x i k *
            chartInvGramMatrix (I := I) g α x j l *
            chartHessianTensor (I := I) g α f i j x *
            chartHessianTensor (I := I) g α f' k l x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma chartHessFrobeniusPairOnChartAlpha_def
    (g : SmoothRiemannianMetric I M) (α : M) (f f' : M → ℝ) (x : M) :
    chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α f f' x =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g α x i k *
                chartInvGramMatrix (I := I) g α x j l *
                chartHessianTensor (I := I) g α f i j x *
                chartHessianTensor (I := I) g α f' k l x := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma chartHessFrobeniusPairOnChartAlpha_self
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) :
    chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α f f x =
      chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α f x := rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma scalarOnE_add_pointwise (α : M) (f f' : M → ℝ) :
    scalarOnE (I := I) α (fun y : M => f y + f' y) =
      (fun y : E => scalarOnE (I := I) α f y + scalarOnE (I := I) α f' y) := by
  funext y
  unfold scalarOnE
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma scalarOnE_neg_pointwise (α : M) (f : M → ℝ) :
    scalarOnE (I := I) α (fun y : M => -f y) =
      (fun y : E => -scalarOnE (I := I) α f y) := by
  funext y
  unfold scalarOnE
  rfl

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartHessianTensor_add_of_smooth
    (g : SmoothRiemannianMetric I M) (α : M) {f f' : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf' : ContMDiff I 𝓘(ℝ) ∞ f')
    (i j : Fin (Module.finrank ℝ E)) {x : M} (hx : x ∈ (chartAt H α).source) :
    chartHessianTensor (I := I) g α (fun y : M => f y + f' y) i j x =
      chartHessianTensor (I := I) g α f i j x +
        chartHessianTensor (I := I) g α f' i j x := by
  classical
  have hf_smooth_target : ContDiffOn ℝ ∞ (scalarOnE (I := I) α f)
      (extChartAt I α).target :=
    scalarOnE_contDiffOn (I := I) α hf
  have hf'_smooth_target : ContDiffOn ℝ ∞ (scalarOnE (I := I) α f')
      (extChartAt I α).target :=
    scalarOnE_contDiffOn (I := I) α hf'
  have hx_source_ext : x ∈ (extChartAt I α).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hx_target : extChartAt I α x ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hx_source_ext
  have hx_int : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E) :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α hx_target
  have hopen_int : IsOpen (interior ((extChartAt I α).target : Set E)) := isOpen_interior
  have hf_int_diff : ∀ y ∈ interior ((extChartAt I α).target : Set E),
      DifferentiableAt ℝ (scalarOnE (I := I) α f) y := by
    intro y hy
    have hf_int : ContDiffOn ℝ ∞ (scalarOnE (I := I) α f)
        (interior ((extChartAt I α).target : Set E)) :=
      hf_smooth_target.mono interior_subset
    have hf_at : ContDiffAt ℝ ∞ (scalarOnE (I := I) α f) y :=
      hf_int.contDiffAt (hopen_int.mem_nhds hy)
    exact hf_at.differentiableAt (by simp)
  have hf'_int_diff : ∀ y ∈ interior ((extChartAt I α).target : Set E),
      DifferentiableAt ℝ (scalarOnE (I := I) α f') y := by
    intro y hy
    have hf'_int : ContDiffOn ℝ ∞ (scalarOnE (I := I) α f')
        (interior ((extChartAt I α).target : Set E)) :=
      hf'_smooth_target.mono interior_subset
    have hf'_at : ContDiffAt ℝ ∞ (scalarOnE (I := I) α f') y :=
      hf'_int.contDiffAt (hopen_int.mem_nhds hy)
    exact hf'_at.differentiableAt (by simp)
  set u : E → ℝ := scalarOnE (I := I) α f with hu_def
  set u' : E → ℝ := scalarOnE (I := I) α f' with hu'_def
  set z : E := extChartAt I α x with hz_def
  rw [chartHessianTensor_def, chartHessianTensor_def, chartHessianTensor_def]
  have h_iter_add : chartIteratedPartialDeriv (I := I) α
      (fun y : M => f y + f' y) i j z =
      chartIteratedPartialDeriv (I := I) α f i j z +
        chartIteratedPartialDeriv (I := I) α f' i j z := by
    unfold chartIteratedPartialDeriv DifferentialGeometry.Tensor.Coordinates.partialDeriv
    rw [scalarOnE_add_pointwise (I := I) α f f']
    have h_inner_pointwise : ∀ y ∈ interior ((extChartAt I α).target : Set E),
        fderiv ℝ (fun w : E => u w + u' w) y =
          fderiv ℝ u y + fderiv ℝ u' y := by
      intro y hy
      exact fderiv_fun_add (hf_int_diff y hy) (hf'_int_diff y hy)
    have h_eq_eventually : (fun y : E => fderiv ℝ (fun w : E => u w + u' w) y
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) =ᶠ[𝓝 z]
        (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) +
          fderiv ℝ u' y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) := by
      have h_nbd : interior ((extChartAt I α).target : Set E) ∈ 𝓝 z :=
        hopen_int.mem_nhds hx_int
      filter_upwards [h_nbd] with y hy
      rw [h_inner_pointwise y hy]
      rfl
    have h_LHS_fderiv : fderiv ℝ (fun y : E => fderiv ℝ
        (fun w : E => u w + u' w) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) z =
        fderiv ℝ (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) +
          fderiv ℝ u' y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) z :=
      Filter.EventuallyEq.fderiv_eq h_eq_eventually
    rw [h_LHS_fderiv]
    have h_a_diff_at_z : DifferentiableAt ℝ
        (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) z := by
      have hf_fder_int : ContDiffOn ℝ ∞ (fderiv ℝ u)
          (interior ((extChartAt I α).target : Set E)) := by
        have hf_int : ContDiffOn ℝ ∞ u
            (interior ((extChartAt I α).target : Set E)) :=
          hf_smooth_target.mono interior_subset
        exact hf_int.fderiv_of_isOpen hopen_int (by rw [ENat.coe_top_add_one])
      have hf_pd : ContDiffOn ℝ ∞
          (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))
          (interior ((extChartAt I α).target : Set E)) :=
        hf_fder_int.clm_apply contDiffOn_const
      have hf_pd_at : ContDiffAt ℝ ∞
          (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) z :=
        hf_pd.contDiffAt (hopen_int.mem_nhds hx_int)
      exact hf_pd_at.differentiableAt (by simp)
    have h_b_diff_at_z : DifferentiableAt ℝ
        (fun y : E => fderiv ℝ u' y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) z := by
      have hf'_fder_int : ContDiffOn ℝ ∞ (fderiv ℝ u')
          (interior ((extChartAt I α).target : Set E)) := by
        have hf'_int : ContDiffOn ℝ ∞ u'
            (interior ((extChartAt I α).target : Set E)) :=
          hf'_smooth_target.mono interior_subset
        exact hf'_int.fderiv_of_isOpen hopen_int (by rw [ENat.coe_top_add_one])
      have hf'_pd : ContDiffOn ℝ ∞
          (fun y : E => fderiv ℝ u' y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))
          (interior ((extChartAt I α).target : Set E)) :=
        hf'_fder_int.clm_apply contDiffOn_const
      have hf'_pd_at : ContDiffAt ℝ ∞
          (fun y : E => fderiv ℝ u' y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) z :=
        hf'_pd.contDiffAt (hopen_int.mem_nhds hx_int)
      exact hf'_pd_at.differentiableAt (by simp)
    have h_outer_add : fderiv ℝ
        (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) +
          fderiv ℝ u' y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) z =
        fderiv ℝ (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) z +
          fderiv ℝ (fun y : E => fderiv ℝ u' y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) z := by
      exact fderiv_fun_add h_a_diff_at_z h_b_diff_at_z
    rw [h_outer_add]
    rfl
  have h_chris_add : ∀ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
          (scalarOnE (I := I) α (fun y : M => f y + f' y)) z =
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α f) z +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α f') z := by
    intro k
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    rw [scalarOnE_add_pointwise (I := I) α f f']
    have hu_diff : DifferentiableAt ℝ u z := hf_int_diff z hx_int
    have hu'_diff : DifferentiableAt ℝ u' z := hf'_int_diff z hx_int
    have h_fderiv_add : fderiv ℝ (fun y : E => u y + u' y) z =
        fderiv ℝ u z + fderiv ℝ u' z := by
      change fderiv ℝ (u + u') z = fderiv ℝ u z + fderiv ℝ u' z
      exact fderiv_fun_add hu_diff hu'_diff
    rw [h_fderiv_add]
    rfl
  have h_chris_sum :
      ∑ k : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g α i j k z *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
            (scalarOnE (I := I) α (fun y : M => f y + f' y)) z =
      ∑ k : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g α i j k z *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α f) z +
      ∑ k : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g α i j k z *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α f') z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [h_chris_add k]
    ring
  rw [h_iter_add, h_chris_sum]
  ring

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartHessianTensor_neg_of_smooth
    (g : SmoothRiemannianMetric I M) (α : M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (i j : Fin (Module.finrank ℝ E)) {x : M} (hx : x ∈ (chartAt H α).source) :
    chartHessianTensor (I := I) g α (fun y : M => -f y) i j x =
      -chartHessianTensor (I := I) g α f i j x := by
  classical
  have hf_smooth_target : ContDiffOn ℝ ∞ (scalarOnE (I := I) α f)
      (extChartAt I α).target :=
    scalarOnE_contDiffOn (I := I) α hf
  have hx_source_ext : x ∈ (extChartAt I α).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hx_target : extChartAt I α x ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hx_source_ext
  have hx_int : extChartAt I α x ∈ interior ((extChartAt I α).target : Set E) :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α hx_target
  have hopen_int : IsOpen (interior ((extChartAt I α).target : Set E)) := isOpen_interior
  set u : E → ℝ := scalarOnE (I := I) α f with hu_def
  set z : E := extChartAt I α x with hz_def
  rw [chartHessianTensor_def, chartHessianTensor_def]
  have h_iter_neg : chartIteratedPartialDeriv (I := I) α
      (fun y : M => -f y) i j z = -chartIteratedPartialDeriv (I := I) α f i j z := by
    unfold chartIteratedPartialDeriv DifferentialGeometry.Tensor.Coordinates.partialDeriv
    rw [scalarOnE_neg_pointwise (I := I) α f]
    have h_fderiv_neg_fn : (fun y : E => fderiv ℝ (fun w : E => -u w) y
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) =
        fun y : E => -fderiv ℝ u y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j) := by
      funext y
      have h1 : fderiv ℝ (fun w : E => -u w) y = -fderiv ℝ u y := by
        change fderiv ℝ (-u) y = -fderiv ℝ u y
        rw [fderiv_neg]
      rw [h1]
      rfl
    rw [h_fderiv_neg_fn]
    have h_outer_neg : fderiv ℝ (fun y : E => -(fderiv ℝ u y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))) z =
        -fderiv ℝ (fun y : E => fderiv ℝ u y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j)) z := by
      change fderiv ℝ (-(fun y : E => fderiv ℝ u y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) j))) z = _
      rw [fderiv_neg]
    rw [h_outer_neg]
    rfl
  have h_chris_neg : ∀ k : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α (fun y : M => -f y)) z =
        -DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α f) z := by
    intro k
    unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
    rw [scalarOnE_neg_pointwise (I := I) α f]
    have h_fderiv_neg : fderiv ℝ (fun y : E => -u y) z = -fderiv ℝ u z := by
      change fderiv ℝ (-u) z = -fderiv ℝ u z
      rw [fderiv_neg]
    rw [h_fderiv_neg]
    rfl
  have h_chris_sum :
      ∑ k : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g α i j k z *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α (fun y : M => -f y)) z =
      -∑ k : Fin (Module.finrank ℝ E),
        chartChristoffel (I := I) g α i j k z *
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k (scalarOnE (I := I) α f) z := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [h_chris_neg k]
    ring
  rw [h_iter_neg, h_chris_sum]
  ring

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartHessianTensor_sub_of_smooth
    (g : SmoothRiemannianMetric I M) (α : M) {f f' : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf' : ContMDiff I 𝓘(ℝ) ∞ f')
    (i j : Fin (Module.finrank ℝ E)) {x : M} (hx : x ∈ (chartAt H α).source) :
    chartHessianTensor (I := I) g α (fun y : M => f y - f' y) i j x =
      chartHessianTensor (I := I) g α f i j x -
        chartHessianTensor (I := I) g α f' i j x := by
  classical
  have heq : (fun y : M => f y - f' y) = (fun y : M => f y + (-f' y)) := by
    funext y; ring
  have hf'_neg : ContMDiff I 𝓘(ℝ) ∞ (fun y : M => -f' y) := hf'.neg
  rw [heq]
  rw [chartHessianTensor_add_of_smooth (I := I) g α hf hf'_neg i j hx]
  rw [chartHessianTensor_neg_of_smooth (I := I) g α hf' i j hx]
  ring

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartHessFrobeniusPairOnChartAlpha_eq_polarization_of_smooth
    (g : SmoothRiemannianMetric I M) (α : M) {f f' : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf' : ContMDiff I 𝓘(ℝ) ∞ f')
    {x : M} (hx : x ∈ (chartAt H α).source)
    (h_swap_aux :
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α x i k *
          chartInvGramMatrix (I := I) g α x j l *
          chartHessianTensor (I := I) g α f' i j x *
          chartHessianTensor (I := I) g α f k l x) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α x i k *
          chartInvGramMatrix (I := I) g α x j l *
          chartHessianTensor (I := I) g α f i j x *
          chartHessianTensor (I := I) g α f' k l x)) :
    4 * chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α f f' x =
      chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α (fun y : M => f y + f' y) x -
        chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α (fun y : M => f y - f' y) x := by
  classical
  set G : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i k => chartInvGramMatrix (I := I) g α x i k with hG_def
  set Hf : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => chartHessianTensor (I := I) g α f i j x with hHf_def
  set Hf' : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => chartHessianTensor (I := I) g α f' i j x with hHf'_def
  have h_Hadd : ∀ (i j : Fin (Module.finrank ℝ E)),
      chartHessianTensor (I := I) g α (fun y : M => f y + f' y) i j x = Hf i j + Hf' i j := by
    intro i j
    rw [chartHessianTensor_add_of_smooth (I := I) g α hf hf' i j hx]
  have h_Hsub : ∀ (i j : Fin (Module.finrank ℝ E)),
      chartHessianTensor (I := I) g α (fun y : M => f y - f' y) i j x = Hf i j - Hf' i j := by
    intro i j
    rw [chartHessianTensor_sub_of_smooth (I := I) g α hf hf' i j hx]
  have h_Gsymm : ∀ i k : Fin (Module.finrank ℝ E), G i k = G k i := by
    intro i k
    change chartInvGramMatrix (I := I) g α x i k = chartInvGramMatrix (I := I) g α x k i
    have hHerm : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x).IsHermitian :=
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_isHermitian (I := I) g α x
    have hHermInv : (chartInvGramMatrix (I := I) g α x).IsHermitian := by
      unfold chartInvGramMatrix
      exact hHerm.inv
    have h_apply := hHermInv.apply i k
    rw [star_trivial] at h_apply
    exact h_apply.symm
  rw [chartHessFrobeniusPairOnChartAlpha_def, chartHessFrobeniusSqOnChartAlpha_def,
    chartHessFrobeniusSqOnChartAlpha_def]
  simp only [← hG_def]
  have h_rhs_eq :
      (∑ i, ∑ j, ∑ k, ∑ l,
        G i k * G j l * chartHessianTensor (I := I) g α (fun y : M => f y + f' y) i j x *
          chartHessianTensor (I := I) g α (fun y : M => f y + f' y) k l x) -
      (∑ i, ∑ j, ∑ k, ∑ l,
        G i k * G j l * chartHessianTensor (I := I) g α (fun y : M => f y - f' y) i j x *
          chartHessianTensor (I := I) g α (fun y : M => f y - f' y) k l x) =
      (∑ i, ∑ j, ∑ k, ∑ l,
        G i k * G j l * (Hf i j + Hf' i j) * (Hf k l + Hf' k l)) -
      (∑ i, ∑ j, ∑ k, ∑ l,
        G i k * G j l * (Hf i j - Hf' i j) * (Hf k l - Hf' k l)) := by
    refine congrArg₂ (fun a b : ℝ => a - b) ?_ ?_
    · refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      refine Finset.sum_congr rfl ?_
      intro k _
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [h_Hadd i j, h_Hadd k l]
    · refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      refine Finset.sum_congr rfl ?_
      intro k _
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [h_Hsub i j, h_Hsub k l]
  rw [h_rhs_eq]
  have h_per_term_eq : ∀ (i j k l : Fin (Module.finrank ℝ E)),
      G i k * G j l * (Hf i j + Hf' i j) * (Hf k l + Hf' k l) -
        G i k * G j l * (Hf i j - Hf' i j) * (Hf k l - Hf' k l) =
      2 * (G i k * G j l * Hf i j * Hf' k l) +
        2 * (G i k * G j l * Hf' i j * Hf k l) := by
    intro i j k l
    ring
  have h_combine :
      (∑ i, ∑ j, ∑ k, ∑ l,
        G i k * G j l * (Hf i j + Hf' i j) * (Hf k l + Hf' k l)) -
      (∑ i, ∑ j, ∑ k, ∑ l,
        G i k * G j l * (Hf i j - Hf' i j) * (Hf k l - Hf' k l)) =
      ∑ i, ∑ j, ∑ k, ∑ l,
        (G i k * G j l * (Hf i j + Hf' i j) * (Hf k l + Hf' k l) -
          G i k * G j l * (Hf i j - Hf' i j) * (Hf k l - Hf' k l)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [← Finset.sum_sub_distrib]
  rw [h_combine]
  have h_per_apply :
      ∑ i, ∑ j, ∑ k, ∑ l,
        (G i k * G j l * (Hf i j + Hf' i j) * (Hf k l + Hf' k l) -
          G i k * G j l * (Hf i j - Hf' i j) * (Hf k l - Hf' k l)) =
      ∑ i, ∑ j, ∑ k, ∑ l,
        (2 * (G i k * G j l * Hf i j * Hf' k l) +
          2 * (G i k * G j l * Hf' i j * Hf k l)) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro l _
    exact h_per_term_eq i j k l
  rw [h_per_apply]
  have h_split :
      ∑ i, ∑ j, ∑ k, ∑ l,
        (2 * (G i k * G j l * Hf i j * Hf' k l) +
          2 * (G i k * G j l * Hf' i j * Hf k l)) =
      (∑ i, ∑ j, ∑ k, ∑ l, 2 * (G i k * G j l * Hf i j * Hf' k l)) +
      (∑ i, ∑ j, ∑ k, ∑ l, 2 * (G i k * G j l * Hf' i j * Hf k l)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [← Finset.sum_add_distrib]
  rw [h_split]
  have h_swap :
      ∑ i, ∑ j, ∑ k, ∑ l, 2 * (G i k * G j l * Hf' i j * Hf k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, 2 * (G i k * G j l * Hf i j * Hf' k l) := h_swap_aux
  rw [h_swap]
  have h_double :
      (∑ i, ∑ j, ∑ k, ∑ l, 2 * (G i k * G j l * Hf i j * Hf' k l)) =
      2 * (∑ i, ∑ j, ∑ k, ∑ l, (G i k * G j l * Hf i j * Hf' k l)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.mul_sum]
  rw [h_double]
  ring

def chartAlphaMatrixIdentity
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) : Prop :=
  ∀ i j : Fin (Module.finrank ℝ E),
    abstractHessian (I := I) g f x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) =
      chartHessianTensor (I := I) g α f i j x

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma chartAlphaMatrixIdentity_def
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) :
    chartAlphaMatrixIdentity (I := I) (M := M) g α f x ↔
      ∀ i j : Fin (Module.finrank ℝ E),
        abstractHessian (I := I) g f x
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) =
          chartHessianTensor (I := I) g α f i j x := Iff.rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartBasisVecFiber_baseSet
    (α : M) (i : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    (trivializationAt E (TangentSpace I) α
        ⟨x, DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x⟩).2 =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i :=
  DifferentialGeometry.Tensor.Coordinates.trivializationAt_chartBasisVec_snd (I := I) α i hx

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem chartHessFrobeniusSqOnChartAlpha_eq_abstractHessian
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M)
    (hM : chartAlphaMatrixIdentity (I := I) (M := M) g α f x) :
    chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α f x =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g α x i k *
                chartInvGramMatrix (I := I) g α x j l *
                abstractHessian (I := I) g f x
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) *
                abstractHessian (I := I) g f x
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x) := by
  classical
  rw [chartHessFrobeniusSqOnChartAlpha_def]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [hM i j, hM k l]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem chartHessFrobeniusPairOnChartAlpha_eq_abstractHessian
    (g : SmoothRiemannianMetric I M) (α : M) (f f' : M → ℝ) (x : M)
    (hMf : chartAlphaMatrixIdentity (I := I) (M := M) g α f x)
    (hMf' : chartAlphaMatrixIdentity (I := I) (M := M) g α f' x) :
    chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α f f' x =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              chartInvGramMatrix (I := I) g α x i k *
                chartInvGramMatrix (I := I) g α x j l *
                abstractHessian (I := I) g f x
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) *
                abstractHessian (I := I) g f' x
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k x)
                  (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α l x) := by
  classical
  rw [chartHessFrobeniusPairOnChartAlpha_def]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [hMf i j, hMf' k l]

def chartFrobeniusInvariance
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) : Prop :=
  chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α f x =
    chartHessFrobeniusSq (I := I) g f x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma chartFrobeniusInvariance_def
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) :
    chartFrobeniusInvariance (I := I) (M := M) g α f x ↔
      chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α f x =
        chartHessFrobeniusSq (I := I) g f x := Iff.rfl

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartHessFrobeniusPairOnChartAlpha_eq_hessPairingChart_of_invariance
    (g : SmoothRiemannianMetric I M) (α : M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    {x : M} (hx : x ∈ (chartAt H α).source)
    (h_inv_add : chartFrobeniusInvariance (I := I) (M := M) g α
      (fun y : M => (φ : M → ℝ) y + v.toFun y) x)
    (h_inv_sub : chartFrobeniusInvariance (I := I) (M := M) g α
      (fun y : M => (φ : M → ℝ) y - v.toFun y) x)
    (h_swap_aux :
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α x i k *
          chartInvGramMatrix (I := I) g α x j l *
          chartHessianTensor (I := I) g α v.toFun i j x *
          chartHessianTensor (I := I) g α (φ : M → ℝ) k l x) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α x i k *
          chartInvGramMatrix (I := I) g α x j l *
          chartHessianTensor (I := I) g α (φ : M → ℝ) i j x *
          chartHessianTensor (I := I) g α v.toFun k l x)) :
    chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α
        (φ : M → ℝ) v.toFun x =
      hessPairingChart (I := I) g φ
        (smoothScalarToContMDiffMap (I := I) (g := g) v) x := by
  classical
  have h_pol_left : 4 * chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α
      (φ : M → ℝ) v.toFun x =
      chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α
          (fun y : M => (φ : M → ℝ) y + v.toFun y) x -
        chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α
          (fun y : M => (φ : M → ℝ) y - v.toFun y) x :=
    chartHessFrobeniusPairOnChartAlpha_eq_polarization_of_smooth (I := I) (M := M) g α
      φ.contMDiff v.smooth hx h_swap_aux
  rw [chartFrobeniusInvariance_def] at h_inv_add h_inv_sub
  have h_subst : chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α
      (fun y : M => (φ : M → ℝ) y + v.toFun y) x -
        chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α
          (fun y : M => (φ : M → ℝ) y - v.toFun y) x =
      chartHessFrobeniusSq (I := I) g
          (fun y : M => (φ : M → ℝ) y + v.toFun y) x -
        chartHessFrobeniusSq (I := I) g
          (fun y : M => (φ : M → ℝ) y - v.toFun y) x := by
    rw [h_inv_add, h_inv_sub]
  have h_v_bundle_eq : ∀ y : M,
      (smoothScalarToContMDiffMap (I := I) (g := g) v : M → ℝ) y = v.toFun y := by
    intro y
    rfl
  have h_pol_right : 4 * hessPairingChart (I := I) g φ
      (smoothScalarToContMDiffMap (I := I) (g := g) v) x =
      chartHessFrobeniusSq (I := I) g
          (fun y : M => (φ : M → ℝ) y + v.toFun y) x -
        chartHessFrobeniusSq (I := I) g
          (fun y : M => (φ : M → ℝ) y - v.toFun y) x := by
    rw [hessPairingChart_def]
    have h_add_eq : (fun x : M => (φ : M → ℝ) x +
          (smoothScalarToContMDiffMap (I := I) (g := g) v : M → ℝ) x) =
        (fun y : M => (φ : M → ℝ) y + v.toFun y) := by
      funext y
      rw [h_v_bundle_eq y]
    have h_sub_eq : (fun x : M => (φ : M → ℝ) x -
          (smoothScalarToContMDiffMap (I := I) (g := g) v : M → ℝ) x) =
        (fun y : M => (φ : M → ℝ) y - v.toFun y) := by
      funext y
      rw [h_v_bundle_eq y]
    have h_phi_eq : ∀ x : M, (φ : C^∞⟮I, M; ℝ⟯) x = (φ : M → ℝ) x := by
      intro x; rfl
    rw [show (fun x : M => (φ : C^∞⟮I, M; ℝ⟯) x +
          (smoothScalarToContMDiffMap (I := I) (g := g) v : C^∞⟮I, M; ℝ⟯) x) =
        (fun y : M => (φ : M → ℝ) y + v.toFun y) from by
      funext y
      rw [h_v_bundle_eq y]]
    rw [show (fun x : M => (φ : C^∞⟮I, M; ℝ⟯) x -
          (smoothScalarToContMDiffMap (I := I) (g := g) v : C^∞⟮I, M; ℝ⟯) x) =
        (fun y : M => (φ : M → ℝ) y - v.toFun y) from by
      funext y
      rw [h_v_bundle_eq y]]
    ring
  have h_4eq : 4 * chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α
      (φ : M → ℝ) v.toFun x =
      4 * hessPairingChart (I := I) g φ
        (smoothScalarToContMDiffMap (I := I) (g := g) v) x := by
    rw [h_pol_left, h_subst, ← h_pol_right]
  have h4ne : (4 : ℝ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ h4ne h_4eq

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem smoothTensorPairingChart_eq_hessPairingChart_of_invariance
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α)
    (h_inv_add : chartFrobeniusInvariance (I := I) (M := M) g α
      (fun z : M => (φ : M → ℝ) z + v.toFun z)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
    (h_inv_sub : chartFrobeniusInvariance (I := I) (M := M) g α
      (fun z : M => (φ : M → ℝ) z - v.toFun z)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
    (h_swap_aux :
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) i k *
          chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) j l *
          chartHessianTensor (I := I) g α v.toFun i j
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          chartHessianTensor (I := I) g α (φ : M → ℝ) k l
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) i k *
          chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) j l *
          chartHessianTensor (I := I) g α (φ : M → ℝ) i j
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          chartHessianTensor (I := I) g α v.toFun k l
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) :
    smoothTensorPairingChart (I := I) (M := M) g α φ v y =
      hessPairingChart (I := I) g φ
        (smoothScalarToContMDiffMap (I := I) (g := g) v)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  set x_y : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hx_y_def
  have h_step1 : smoothTensorPairingChart (I := I) (M := M) g α φ v y =
      hessPairingByChartα (I := I) (M := M) g α φ v x_y :=
    smoothTensorPairingChart_eq_hessPairingByChartα_pullback (I := I) (M := M) g α φ v hy
  rw [h_step1]
  have h_step2 : hessPairingByChartα (I := I) (M := M) g α φ v x_y =
      chartHessFrobeniusPairOnChartAlpha (I := I) (M := M) g α
        (φ : M → ℝ) v.toFun x_y := by
    unfold hessPairingByChartα
    rw [smoothTensorPairingChart_def, chartHessFrobeniusPairOnChartAlpha_def]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro l _
    set y' : EuclN := (toEuclidean (E := E)) (extChartAt I α x_y) with hy'_def
    have h_toE_inv : (toEuclidean (E := E)).symm y' = extChartAt I α x_y :=
      (toEuclidean (E := E)).symm_apply_apply (extChartAt I α x_y)
    have hx_y_chart : x_y ∈ (chartAt H α).source := by
      have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
        toEuclidean_symm_mem_target (I := I) hy
      have hx_y_source_ext : x_y ∈ (extChartAt I α).source := by
        rw [hx_y_def]
        exact (extChartAt I α).map_target hy_target
      rwa [extChartAt_source_eq_chartAt_source] at hx_y_source_ext
    have h_chart_inv : (extChartAt I α).symm (extChartAt I α x_y) = x_y := by
      rw [(extChartAt I α).left_inv]
      rwa [extChartAt_source_eq_chartAt_source]
    have h_invGram : invGramOnEuclid (I := I) g α i k y' =
        chartInvGramMatrix (I := I) g α x_y i k := by
      unfold invGramOnEuclid
      rw [h_toE_inv, h_chart_inv]
    have h_invGram_jl : invGramOnEuclid (I := I) g α j l y' =
        chartInvGramMatrix (I := I) g α x_y j l := by
      unfold invGramOnEuclid
      rw [h_toE_inv, h_chart_inv]
    have h_HphiOnEuclid : chartHessianPhiOnEuclid (I := I) (M := M) g α φ i j y' =
        chartHessianTensor (I := I) g α (φ : M → ℝ) i j x_y := by
      rw [HessianPairingLapDom.chartHessianPhiOnEuclid_def]
      rw [h_toE_inv, h_chart_inv]
    have h_HvOnEuclid : chartHessianVOnEuclid (I := I) (M := M) g α v k l y' =
        chartHessianTensor (I := I) g α v.toFun k l x_y := by
      rw [chartHessianVOnEuclid_def]
      rw [h_toE_inv, h_chart_inv]
    rw [h_invGram, h_invGram_jl, h_HphiOnEuclid, h_HvOnEuclid]
  rw [h_step2]
  have hx_y_chart : x_y ∈ (chartAt H α).source := by
    have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
      toEuclidean_symm_mem_target (I := I) hy
    have hx_y_source_ext : x_y ∈ (extChartAt I α).source := by
      rw [hx_y_def]
      exact (extChartAt I α).map_target hy_target
    rwa [extChartAt_source_eq_chartAt_source] at hx_y_source_ext
  exact chartHessFrobeniusPairOnChartAlpha_eq_hessPairingChart_of_invariance
    (I := I) (M := M) g α φ v hx_y_chart h_inv_add h_inv_sub h_swap_aux

def chartFrobeniusSqGradVectorBridge
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) : Prop :=
  chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α f x =
    frobeniusSqGradVector (I := I) g
      (fun b : M => gradFun (I := I) g f b) x

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma chartFrobeniusSqHSBridge_def
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M) :
    chartFrobeniusSqGradVectorBridge (I := I) (M := M) g α f x ↔
      chartHessFrobeniusSqOnChartAlpha (I := I) (M := M) g α f x =
        frobeniusSqGradVector (I := I) g
          (fun b : M => gradFun (I := I) g f b) x := Iff.rfl

omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem chartFrobeniusInvariance_of_gradVectorBridge
    (g : SmoothRiemannianMetric I M) (α : M) (f : M → ℝ) (x : M)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (h_HS : chartFrobeniusSqGradVectorBridge (I := I) (M := M) g α f x) :
    chartFrobeniusInvariance (I := I) (M := M) g α f x := by
  classical
  rw [chartFrobeniusInvariance_def]
  rw [chartFrobeniusSqHSBridge_def] at h_HS
  rw [h_HS]
  exact frobeniusSq_grad_vector_eq_chartHessFrobeniusSq (I := I) g hf x

omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem smoothTensorPairingChart_eq_hessPairingChart_of_HSBridge
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α)
    (h_HS_add : chartFrobeniusSqGradVectorBridge (I := I) (M := M) g α
      (fun z : M => (φ : M → ℝ) z + v.toFun z)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
    (h_HS_sub : chartFrobeniusSqGradVectorBridge (I := I) (M := M) g α
      (fun z : M => (φ : M → ℝ) z - v.toFun z)
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
    (h_swap_aux :
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) i k *
          chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) j l *
          chartHessianTensor (I := I) g α v.toFun i j
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          chartHessianTensor (I := I) g α (φ : M → ℝ) k l
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) i k *
          chartInvGramMatrix (I := I) g α
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) j l *
          chartHessianTensor (I := I) g α (φ : M → ℝ) i j
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          chartHessianTensor (I := I) g α v.toFun k l
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) :
    smoothTensorPairingChart (I := I) (M := M) g α φ v y =
      hessPairingChart (I := I) g φ
        (smoothScalarToContMDiffMap (I := I) (g := g) v)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  have hf_add : ContMDiff I 𝓘(ℝ) ∞ (fun z : M => (φ : M → ℝ) z + v.toFun z) :=
    φ.contMDiff.add v.smooth
  have hf_sub : ContMDiff I 𝓘(ℝ) ∞ (fun z : M => (φ : M → ℝ) z - v.toFun z) :=
    φ.contMDiff.sub v.smooth
  have h_inv_add := chartFrobeniusInvariance_of_gradVectorBridge (I := I) (M := M) g α
    (fun z : M => (φ : M → ℝ) z + v.toFun z)
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) hf_add h_HS_add
  have h_inv_sub := chartFrobeniusInvariance_of_gradVectorBridge (I := I) (M := M) g α
    (fun z : M => (φ : M → ℝ) z - v.toFun z)
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) hf_sub h_HS_sub
  exact smoothTensorPairingChart_eq_hessPairingChart_of_invariance
    (I := I) (M := M) g α φ v hy h_inv_add h_inv_sub h_swap_aux

end HessianChartInvariance
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Chart/Invariance.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Chart/Matrix.lean ======
section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function FiberBundle
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace HessianChartAlphaMatrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.HessianChartInvariance

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartAlphaMatrixIdentity_holds_chartSource
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    chartAlphaMatrixIdentity (I := I) (M := M) g α f x := by
  classical
  intro i j
  exact chartAlphaMatrixIdentity_holds (I := I) g α hf hx i j

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chartHessian_contraction_comm
    (g : SmoothRiemannianMetric I M) (α : M)
    (f f' : M → ℝ) (x : M) :
    ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
      2 * (chartInvGramMatrix (I := I) g α x i k *
        chartInvGramMatrix (I := I) g α x j l *
        chartHessianTensor (I := I) g α f' i j x *
        chartHessianTensor (I := I) g α f k l x) =
    ∑ i : Fin (Module.finrank ℝ E), ∑ j, ∑ k, ∑ l,
      2 * (chartInvGramMatrix (I := I) g α x i k *
        chartInvGramMatrix (I := I) g α x j l *
        chartHessianTensor (I := I) g α f i j x *
        chartHessianTensor (I := I) g α f' k l x) := by
  classical
  set n := Module.finrank ℝ E
  set G : Fin n → Fin n → ℝ :=
    fun i k => chartInvGramMatrix (I := I) g α x i k with hG_def
  set Hf : Fin n → Fin n → ℝ :=
    fun i j => chartHessianTensor (I := I) g α f i j x with hHf_def
  set Hf' : Fin n → Fin n → ℝ :=
    fun i j => chartHessianTensor (I := I) g α f' i j x with hHf'_def
  have h_Gsymm : ∀ i k : Fin n, G i k = G k i := by
    intro i k
    change chartInvGramMatrix (I := I) g α x i k = chartInvGramMatrix (I := I) g α x k i
    have hHerm : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x).IsHermitian :=
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_isHermitian (I := I) g α x
    have hHermInv : (chartInvGramMatrix (I := I) g α x).IsHermitian := by
      unfold chartInvGramMatrix
      exact hHerm.inv
    have h_apply := hHermInv.apply i k
    rw [star_trivial] at h_apply
    exact h_apply.symm
  have h_LHS_abbr :
      (∑ i : Fin n, ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α x i k *
          chartInvGramMatrix (I := I) g α x j l *
          chartHessianTensor (I := I) g α f' i j x *
          chartHessianTensor (I := I) g α f k l x)) =
      ∑ i : Fin n, ∑ j, ∑ k, ∑ l,
        2 * (G i k * G j l * Hf' i j * Hf k l) := rfl
  have h_RHS_abbr :
      (∑ i : Fin n, ∑ j, ∑ k, ∑ l,
        2 * (chartInvGramMatrix (I := I) g α x i k *
          chartInvGramMatrix (I := I) g α x j l *
          chartHessianTensor (I := I) g α f i j x *
          chartHessianTensor (I := I) g α f' k l x)) =
      ∑ i : Fin n, ∑ j, ∑ k, ∑ l,
        2 * (G i k * G j l * Hf i j * Hf' k l) := rfl
  rw [h_LHS_abbr, h_RHS_abbr]
  have h_LHS_reorder1 :
      (∑ i : Fin n, ∑ j, ∑ k, ∑ l,
        2 * (G i k * G j l * Hf' i j * Hf k l)) =
      (∑ i : Fin n, ∑ j, ∑ l, ∑ k,
        2 * (G i k * G j l * Hf' i j * Hf k l)) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.sum_comm]
  have h_LHS_reorder2 :
      (∑ i : Fin n, ∑ j, ∑ l, ∑ k,
        2 * (G i k * G j l * Hf' i j * Hf k l)) =
      (∑ i : Fin n, ∑ l, ∑ j, ∑ k,
        2 * (G i k * G j l * Hf' i j * Hf k l)) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_comm]
  have h_LHS_reorder3 :
      (∑ i : Fin n, ∑ l, ∑ j, ∑ k,
        2 * (G i k * G j l * Hf' i j * Hf k l)) =
      (∑ l : Fin n, ∑ i, ∑ j, ∑ k,
        2 * (G i k * G j l * Hf' i j * Hf k l)) := by
    rw [Finset.sum_comm]
  have h_LHS_reorder4 :
      (∑ l : Fin n, ∑ i, ∑ j, ∑ k,
        2 * (G i k * G j l * Hf' i j * Hf k l)) =
      (∑ l : Fin n, ∑ i, ∑ k, ∑ j,
        2 * (G i k * G j l * Hf' i j * Hf k l)) := by
    refine Finset.sum_congr rfl ?_
    intro l _
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_comm]
  have h_LHS_reorder5 :
      (∑ l : Fin n, ∑ i, ∑ k, ∑ j,
        2 * (G i k * G j l * Hf' i j * Hf k l)) =
      (∑ l : Fin n, ∑ k, ∑ i, ∑ j,
        2 * (G i k * G j l * Hf' i j * Hf k l)) := by
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [Finset.sum_comm]
  have h_LHS_reorder6 :
      (∑ l : Fin n, ∑ k, ∑ i, ∑ j,
        2 * (G i k * G j l * Hf' i j * Hf k l)) =
      (∑ k : Fin n, ∑ l, ∑ i, ∑ j,
        2 * (G i k * G j l * Hf' i j * Hf k l)) := by
    rw [Finset.sum_comm]
  rw [h_LHS_reorder1, h_LHS_reorder2, h_LHS_reorder3, h_LHS_reorder4, h_LHS_reorder5,
    h_LHS_reorder6]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [h_Gsymm k i, h_Gsymm l j]
  ring

end HessianChartAlphaMatrix
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Chart/Matrix.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Chart/Frobenius.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function FiberBundle
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace HessianChartAlphaFrobenius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.HessianLpClass
open DifferentialGeometry.Analysis.Laplacian.HessianPairingChart
open DifferentialGeometry.Analysis.Laplacian.HessianPairingLapDom
open DifferentialGeometry.Analysis.Laplacian.HessianBridge
open DifferentialGeometry.Analysis.Laplacian.HessianTensorChartSmooth
open DifferentialGeometry.Analysis.Laplacian.HessianChartInvariance
open DifferentialGeometry.Analysis.Laplacian.HessianChartAlphaMatrix
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private noncomputable def chartAlphaCoBchange
    (α : M) (x : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i k =>
    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
      ((DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x : TangentSpace I x)) k

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] private lemma chartAlphaCoBchange_apply
    (α : M) (x : M) (i k : Fin (Module.finrank ℝ E)) :
    chartAlphaCoBchange (I := I) α x i k =
      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
        ((DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x : TangentSpace I x)) k := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartBasisVecFiber_decompose_in_modelBasis
    (α : M) (x : M) (i : Fin (Module.finrank ℝ E)) :
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x : TangentSpace I x) =
      ∑ k : Fin (Module.finrank ℝ E),
        chartAlphaCoBchange (I := I) α x i k •
          DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k := by
  classical
  have h := (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).sum_repr
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x : TangentSpace I x)
  exact h.symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma clm_bilinear_expand_two_sums
    {x : M} (Hb : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (n : ℕ)
    (c : Fin n → ℝ) (d : Fin n → ℝ)
    (u w : Fin n → TangentSpace I x) :
    Hb (∑ i : Fin n, c i • u i) (∑ j : Fin n, d j • w j) =
      ∑ i : Fin n, ∑ j : Fin n,
        c i * d j * Hb (u i) (w j) := by
  classical
  have h_outer : Hb (∑ i : Fin n, c i • u i) =
      ∑ i : Fin n, c i • Hb (u i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Hb.map_smul]
  rw [h_outer]
  rw [sum_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [smul_apply, smul_eq_mul]
  have h_inner : Hb (u i) (∑ j : Fin n, d j • w j) =
      ∑ j : Fin n, d j * Hb (u i) (w j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [(Hb (u i)).map_smul]
    rw [smul_eq_mul]
  rw [h_inner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma g_inner_bilinear_expand_two_sums
    (g : SmoothRiemannianMetric I M) (x : M)
    (n : ℕ)
    (c : Fin n → ℝ) (d : Fin n → ℝ)
    (u w : Fin n → TangentSpace I x) :
    g.inner x (∑ i : Fin n, c i • u i) (∑ j : Fin n, d j • w j) =
      ∑ i : Fin n, ∑ j : Fin n,
        c i * d j * g.inner x (u i) (w j) :=
  clm_bilinear_expand_two_sums (I := I) (g.inner x) n c d u w

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartGramMatrix_alpha_eq_PGPt
    (g : SmoothRiemannianMetric I M) (α : M) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x i j =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        chartAlphaCoBchange (I := I) α x i k *
          chartAlphaCoBchange (I := I) α x j l *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k l := by
  classical
  have hi := chartBasisVecFiber_decompose_in_modelBasis (I := I) α x i
  have hj := chartBasisVecFiber_decompose_in_modelBasis (I := I) α x j
  have h_expand :
      g.inner x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        chartAlphaCoBchange (I := I) α x i k *
          chartAlphaCoBchange (I := I) α x j l *
          g.inner x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x l) := by
    conv_lhs => rw [hi, hj]
    exact clm_bilinear_expand_two_sums (I := I) (g.inner x) (Module.finrank ℝ E)
      (fun k => chartAlphaCoBchange (I := I) α x i k)
      (fun l => chartAlphaCoBchange (I := I) α x j l)
      (fun k => DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)
      (fun l => DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x l)
  rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
  rw [h_expand]
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro l _
  have h_inner : g.inner x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)
      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x l) =
      DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x k l := by
    rw [DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply]
    rw [chartBasisVecFiber_self (I := I) x k]
    rw [chartBasisVecFiber_self (I := I) x l]
  rw [h_inner]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartGramMatrix_alpha_eq_PGPt_matrix
    (g : SmoothRiemannianMetric I M) (α : M) (x : M) :
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x =
      chartAlphaCoBchange (I := I) α x *
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x *
        (chartAlphaCoBchange (I := I) α x).transpose := by
  classical
  ext i j
  rw [chartGramMatrix_alpha_eq_PGPt (I := I) g α x i j]
  rw [Matrix.mul_apply]
  have h_inner : ∀ k : Fin (Module.finrank ℝ E),
      (chartAlphaCoBchange (I := I) α x *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x) i k *
        (chartAlphaCoBchange (I := I) α x).transpose k j =
      ∑ l : Fin (Module.finrank ℝ E),
        chartAlphaCoBchange (I := I) α x i l *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x l k *
          chartAlphaCoBchange (I := I) α x j k := by
    intro k
    rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [show (∑ k, (chartAlphaCoBchange (I := I) α x *
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x) i k *
        (chartAlphaCoBchange (I := I) α x).transpose k j) =
      ∑ k, ∑ l,
        chartAlphaCoBchange (I := I) α x i l *
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x l k *
          chartAlphaCoBchange (I := I) α x j k from
    Finset.sum_congr rfl (fun k _ => h_inner k)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro l _
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartGramMatrix_alpha_isUnit
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    IsUnit (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x).det := by
  have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact hx
  have hpos := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_posDef (I := I) g α hbase
  exact isUnit_iff_ne_zero.mpr (ne_of_gt hpos.det_pos)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartGramMatrix_x_isUnit
    (g : SmoothRiemannianMetric I M) (x : M) :
    IsUnit (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x).det := by
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x
  have hpos := DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_posDef (I := I) g x hbase
  exact isUnit_iff_ne_zero.mpr (ne_of_gt hpos.det_pos)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartAlphaCoBchange_isUnit
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    IsUnit (chartAlphaCoBchange (I := I) α x).det := by
  classical
  have h_mat := chartGramMatrix_alpha_eq_PGPt_matrix (I := I) g α x
  have h_det : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x).det =
      (chartAlphaCoBchange (I := I) α x).det *
        (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x).det *
        (chartAlphaCoBchange (I := I) α x).transpose.det := by
    rw [h_mat]
    rw [Matrix.det_mul, Matrix.det_mul]
  have h_det' : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x).det =
      (chartAlphaCoBchange (I := I) α x).det^2 *
        (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x).det := by
    rw [h_det, Matrix.det_transpose]; ring
  have h_alpha := chartGramMatrix_alpha_isUnit (I := I) g α hx
  have h_x := chartGramMatrix_x_isUnit (I := I) g x
  have h_alpha_ne : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x).det ≠ 0 :=
    h_alpha.ne_zero
  have h_x_ne : (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x).det ≠ 0 :=
    h_x.ne_zero
  rw [h_det'] at h_alpha_ne
  have hAne : (chartAlphaCoBchange (I := I) α x).det ≠ 0 := by
    intro hA0
    apply h_alpha_ne
    rw [hA0]
    ring
  exact isUnit_iff_ne_zero.mpr hAne

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma PT_chartInvGram_alpha_P_eq_chartInvGram_x
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    (chartAlphaCoBchange (I := I) α x).transpose *
        chartInvGramMatrix (I := I) g α x *
        chartAlphaCoBchange (I := I) α x =
      chartInvGramMatrix (I := I) g x x := by
  classical
  set P : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    chartAlphaCoBchange (I := I) α x with hP_def
  set Gα : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α x with hGα_def
  set Gx : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g x x with hGx_def
  have h_GalphaPGP : Gα = P * Gx * P.transpose :=
    chartGramMatrix_alpha_eq_PGPt_matrix (I := I) g α x
  have h_Galpha_det : IsUnit Gα.det := chartGramMatrix_alpha_isUnit (I := I) g α hx
  have h_Gx_det : IsUnit Gx.det := chartGramMatrix_x_isUnit (I := I) g x
  have h_P_det : IsUnit P.det := chartAlphaCoBchange_isUnit (I := I) g α hx
  have h_PT_det : IsUnit P.transpose.det := by
    rw [Matrix.det_transpose]; exact h_P_det
  have h_Galpha_inv : chartInvGramMatrix (I := I) g α x * Gα = 1 := by
    have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source]
      exact hx
    exact chartInvGramMatrix_mul_chartGramMatrix (I := I) g α hbase
  have h_Gx_inv : chartInvGramMatrix (I := I) g x x * Gx = 1 := by
    have hbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt' x
    exact chartInvGramMatrix_mul_chartGramMatrix (I := I) g x hbase
  have h_target : (P.transpose * chartInvGramMatrix (I := I) g α x * P) * Gx = 1 := by
    have h_PGx_eq : P * Gx = Gα * P.transpose⁻¹ := by
      have h := h_GalphaPGP
      have h_PT_inv_right :
          Gα * P.transpose⁻¹ = P * Gx * P.transpose * P.transpose⁻¹ := by
        rw [h]
      rw [Matrix.mul_assoc] at h_PT_inv_right
      have h_PT_inv : P.transpose * P.transpose⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ h_PT_det
      rw [h_PT_inv] at h_PT_inv_right
      rw [Matrix.mul_one] at h_PT_inv_right
      exact h_PT_inv_right.symm
    rw [Matrix.mul_assoc P.transpose (chartInvGramMatrix (I := I) g α x) P]
    rw [Matrix.mul_assoc P.transpose (chartInvGramMatrix (I := I) g α x * P) Gx]
    rw [Matrix.mul_assoc (chartInvGramMatrix (I := I) g α x) P Gx]
    rw [h_PGx_eq]
    rw [show chartInvGramMatrix (I := I) g α x * (Gα * P.transpose⁻¹) =
        (chartInvGramMatrix (I := I) g α x * Gα) * P.transpose⁻¹ from
      (Matrix.mul_assoc _ _ _).symm]
    rw [h_Galpha_inv]
    rw [Matrix.one_mul]
    exact Matrix.mul_nonsing_inv P.transpose h_PT_det
  have h_target' : Gx * (P.transpose * chartInvGramMatrix (I := I) g α x * P) = 1 :=
    (mul_eq_one_comm).mp h_target
  have h_inv : (P.transpose * chartInvGramMatrix (I := I) g α x * P) = Gx⁻¹ :=
    (Matrix.inv_eq_right_inv h_target').symm
  rw [h_inv]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma sum_chartAlphaCoBchange_chartInvGramMatrix_alpha
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (a c : Fin (Module.finrank ℝ E)) :
    ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
        chartAlphaCoBchange (I := I) α x i a *
          chartInvGramMatrix (I := I) g α x i k *
          chartAlphaCoBchange (I := I) α x k c =
      chartInvGramMatrix (I := I) g x x a c := by
  classical
  have h := PT_chartInvGram_alpha_P_eq_chartInvGram_x (I := I) g α hx
  have h_apply : (chartAlphaCoBchange (I := I) α x).transpose *
      chartInvGramMatrix (I := I) g α x *
      chartAlphaCoBchange (I := I) α x =
        chartInvGramMatrix (I := I) g x x := h
  have h_entry : ((chartAlphaCoBchange (I := I) α x).transpose *
      chartInvGramMatrix (I := I) g α x *
      chartAlphaCoBchange (I := I) α x) a c =
        chartInvGramMatrix (I := I) g x x a c := by
    rw [h_apply]
  rw [Matrix.mul_apply] at h_entry
  have h_expand : ∀ k : Fin (Module.finrank ℝ E),
      ((chartAlphaCoBchange (I := I) α x).transpose *
          chartInvGramMatrix (I := I) g α x) a k *
        chartAlphaCoBchange (I := I) α x k c =
      ∑ i : Fin (Module.finrank ℝ E),
        chartAlphaCoBchange (I := I) α x i a *
          chartInvGramMatrix (I := I) g α x i k *
          chartAlphaCoBchange (I := I) α x k c := by
    intro k
    rw [Matrix.mul_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Matrix.transpose_apply]
  rw [show (∑ k : Fin (Module.finrank ℝ E),
        ((chartAlphaCoBchange (I := I) α x).transpose *
          chartInvGramMatrix (I := I) g α x) a k *
        chartAlphaCoBchange (I := I) α x k c) =
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ i : Fin (Module.finrank ℝ E),
          chartAlphaCoBchange (I := I) α x i a *
            chartInvGramMatrix (I := I) g α x i k *
            chartAlphaCoBchange (I := I) α x k c from
    Finset.sum_congr rfl (fun k _ => h_expand k)] at h_entry
  rw [Finset.sum_comm] at h_entry
  exact h_entry

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma chartHessianTensor_alpha_eq_P_chartHessianTensor_x
    (g : SmoothRiemannianMetric I M) (α : M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {x : M} (hx : x ∈ (chartAt H α).source)
    (i j : Fin (Module.finrank ℝ E)) :
    chartHessianTensor (I := I) g α f i j x =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        chartAlphaCoBchange (I := I) α x i a *
          chartAlphaCoBchange (I := I) α x j b *
          chartHessianTensor (I := I) g x f a b x := by
  classical
  have hM_alpha : chartAlphaMatrixIdentity (I := I) (M := M) g α f x :=
    chartAlphaMatrixIdentity_holds_chartSource (I := I) g α hf hx
  rw [← hM_alpha i j]
  have hi := chartBasisVecFiber_decompose_in_modelBasis (I := I) α x i
  have hj := chartBasisVecFiber_decompose_in_modelBasis (I := I) α x j
  have hM_x : chartHessianMatrixIdentity (I := I) g f x :=
    chartHessianMatrixIdentity_holds (I := I) g hf x
  have h_expand :
      abstractHessian (I := I) g f x
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j x) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartAlphaCoBchange (I := I) α x i a *
          chartAlphaCoBchange (I := I) α x j b *
          abstractHessian (I := I) g f x
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x a)
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x b) := by
    conv_lhs => rw [hi, hj]
    exact clm_bilinear_expand_two_sums (I := I)
      (abstractHessian (I := I) g f x)
      (Module.finrank ℝ E)
      (fun a => chartAlphaCoBchange (I := I) α x i a)
      (fun b => chartAlphaCoBchange (I := I) α x j b)
      (fun a => DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x a)
      (fun b => DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x b)
  rw [h_expand]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [hM_x a b]

private lemma nested_sum_perm
    {n : ℕ} (f : Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d) =
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
          f i j k l a b c d) := by
  classical
  rw [show (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin n, ∑ l : Fin n,
        ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d from by
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.sum_comm]]
  rw [show (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin n, ∑ l : Fin n,
        ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d from by
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.sum_comm]]
  rw [show (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d) =
      ∑ i : Fin n, ∑ a : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d from by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_comm]]
  rw [show (∑ i : Fin n, ∑ a : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d) =
      ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d from by
    rw [Finset.sum_comm]]
  rw [show (∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d) =
      ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ b : Fin n, ∑ l : Fin n,
        ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d from by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.sum_comm]]
  rw [show (∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ b : Fin n, ∑ l : Fin n,
        ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d) =
      ∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d from by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.sum_comm]]
  rw [show (∑ a : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ b : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d) =
      ∑ a : Fin n, ∑ i : Fin n, ∑ b : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d from by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_comm]]
  rw [show (∑ a : Fin n, ∑ i : Fin n, ∑ b : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d from by
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [Finset.sum_comm]]
  rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ c : Fin n, ∑ d : Fin n,
          f i j k l a b c d) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ c : Fin n,
        ∑ l : Fin n, ∑ d : Fin n,
          f i j k l a b c d from by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.sum_comm]]
  rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ c : Fin n,
        ∑ l : Fin n, ∑ d : Fin n,
          f i j k l a b c d) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ c : Fin n, ∑ k : Fin n,
        ∑ l : Fin n, ∑ d : Fin n,
          f i j k l a b c d from by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.sum_comm]]
  rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ c : Fin n, ∑ k : Fin n,
        ∑ l : Fin n, ∑ d : Fin n,
          f i j k l a b c d) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ c : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        ∑ l : Fin n, ∑ d : Fin n,
          f i j k l a b c d from by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_comm]]
  rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ i : Fin n, ∑ c : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        ∑ l : Fin n, ∑ d : Fin n,
          f i j k l a b c d) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        ∑ l : Fin n, ∑ d : Fin n,
          f i j k l a b c d from by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [Finset.sum_comm]]
  rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        ∑ l : Fin n, ∑ d : Fin n,
          f i j k l a b c d) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        ∑ d : Fin n, ∑ l : Fin n,
          f i j k l a b c d from by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    refine Finset.sum_congr rfl ?_
    intro c _
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.sum_comm]]
  rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        ∑ d : Fin n, ∑ l : Fin n,
          f i j k l a b c d) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ d : Fin n,
        ∑ k : Fin n, ∑ l : Fin n,
          f i j k l a b c d from by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    refine Finset.sum_congr rfl ?_
    intro c _
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.sum_comm]]
  rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ i : Fin n, ∑ j : Fin n, ∑ d : Fin n,
        ∑ k : Fin n, ∑ l : Fin n,
          f i j k l a b c d) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ i : Fin n, ∑ d : Fin n, ∑ j : Fin n,
        ∑ k : Fin n, ∑ l : Fin n,
          f i j k l a b c d from by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    refine Finset.sum_congr rfl ?_
    intro c _
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_comm]]
  rw [show (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ i : Fin n, ∑ d : Fin n, ∑ j : Fin n,
        ∑ k : Fin n, ∑ l : Fin n,
          f i j k l a b c d) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        ∑ k : Fin n, ∑ l : Fin n,
          f i j k l a b c d from by
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro b _
    refine Finset.sum_congr rfl ?_
    intro c _
    rw [Finset.sum_comm]]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  refine Finset.sum_congr rfl ?_
  intro c _
  refine Finset.sum_congr rfl ?_
  intro d _
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_comm]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartFrobeniusInvariance_holds
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    chartFrobeniusInvariance (I := I) (M := M) g α f x := by
  classical
  set n := Module.finrank ℝ E with hn_def
  set Gα : Fin n → Fin n → ℝ :=
    fun i k => chartInvGramMatrix (I := I) g α x i k with hGα_def
  set Gx : Fin n → Fin n → ℝ :=
    fun a c => chartInvGramMatrix (I := I) g x x a c with hGx_def
  set Hα : Fin n → Fin n → ℝ :=
    fun i j => chartHessianTensor (I := I) g α f i j x with hHα_def
  set Hx : Fin n → Fin n → ℝ :=
    fun a b => chartHessianTensor (I := I) g x f a b x with hHx_def
  set P : Fin n → Fin n → ℝ :=
    fun i a => chartAlphaCoBchange (I := I) α x i a with hP_def
  have h_inverse : ∀ a c : Fin n,
      ∑ i : Fin n, ∑ k : Fin n, P i a * Gα i k * P k c = Gx a c :=
    fun a c => sum_chartAlphaCoBchange_chartInvGramMatrix_alpha (I := I) g α hx a c
  have h_H : ∀ i j : Fin n,
      Hα i j = ∑ a : Fin n, ∑ b : Fin n, P i a * P j b * Hx a b :=
    fun i j => chartHessianTensor_alpha_eq_P_chartHessianTensor_x (I := I) g α hf hx i j
  rw [chartFrobeniusInvariance_def]
  rw [chartHessFrobeniusSqOnChartAlpha_def, chartHessFrobeniusSq_def]
  change (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            Gα i k * Gα j l * Hα i j * Hα k l) =
         (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            Gx a c * Gx b d * Hx a b * Hx c d)
  have h_LHS_eq : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        Gα i k * Gα j l * Hα i j * Hα k l) =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (P i a * Gα i k * P k c) * (P j b * Gα j l * P l d) *
            Hx a b * Hx c d) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro k _
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [h_H i j, h_H k l]
    have h_step1 : Gα i k * Gα j l * (∑ a : Fin n, ∑ b : Fin n, P i a * P j b * Hx a b) *
            (∑ c : Fin n, ∑ d : Fin n, P k c * P l d * Hx c d) =
        ∑ a : Fin n,
          Gα i k * Gα j l * (∑ b : Fin n, P i a * P j b * Hx a b) *
            (∑ c : Fin n, ∑ d : Fin n, P k c * P l d * Hx c d) := by
      conv_lhs =>
        rw [show (Gα i k * Gα j l * (∑ a : Fin n, ∑ b : Fin n, P i a * P j b * Hx a b)) =
              ∑ a : Fin n, Gα i k * Gα j l * (∑ b : Fin n, P i a * P j b * Hx a b) from by
          rw [Finset.mul_sum]]
      rw [Finset.sum_mul]
    rw [h_step1]
    refine Finset.sum_congr rfl ?_
    intro a _
    have h_step2 : Gα i k * Gα j l * (∑ b : Fin n, P i a * P j b * Hx a b) *
            (∑ c : Fin n, ∑ d : Fin n, P k c * P l d * Hx c d) =
        ∑ b : Fin n,
          Gα i k * Gα j l * (P i a * P j b * Hx a b) *
            (∑ c : Fin n, ∑ d : Fin n, P k c * P l d * Hx c d) := by
      conv_lhs =>
        rw [show (Gα i k * Gα j l * (∑ b : Fin n, P i a * P j b * Hx a b)) =
              ∑ b : Fin n, Gα i k * Gα j l * (P i a * P j b * Hx a b) from by
          rw [Finset.mul_sum]]
      rw [Finset.sum_mul]
    rw [h_step2]
    refine Finset.sum_congr rfl ?_
    intro b _
    have h_step3 : Gα i k * Gα j l * (P i a * P j b * Hx a b) *
            (∑ c : Fin n, ∑ d : Fin n, P k c * P l d * Hx c d) =
        ∑ c : Fin n,
          Gα i k * Gα j l * (P i a * P j b * Hx a b) *
            (∑ d : Fin n, P k c * P l d * Hx c d) := by
      rw [Finset.mul_sum]
    rw [h_step3]
    refine Finset.sum_congr rfl ?_
    intro c _
    have h_step4 : Gα i k * Gα j l * (P i a * P j b * Hx a b) *
            (∑ d : Fin n, P k c * P l d * Hx c d) =
        ∑ d : Fin n,
          Gα i k * Gα j l * (P i a * P j b * Hx a b) * (P k c * P l d * Hx c d) := by
      rw [Finset.mul_sum]
    rw [h_step4]
    refine Finset.sum_congr rfl ?_
    intro d _
    ring
  rw [h_LHS_eq]
  rw [nested_sum_perm (fun i j k l a b c d =>
    (P i a * Gα i k * P k c) * (P j b * Gα j l * P l d) * Hx a b * Hx c d)]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  refine Finset.sum_congr rfl ?_
  intro c _
  refine Finset.sum_congr rfl ?_
  intro d _
  have h_factor : (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        (P i a * Gα i k * P k c) * (P j b * Gα j l * P l d) *
          Hx a b * Hx c d) =
      (∑ i : Fin n, ∑ k : Fin n, P i a * Gα i k * P k c) *
        (∑ j : Fin n, ∑ l : Fin n, P j b * Gα j l * P l d) *
        Hx a b * Hx c d := by
    have h1 : (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
          (P i a * Gα i k * P k c) * (P j b * Gα j l * P l d) *
            Hx a b * Hx c d) =
        (∑ i : Fin n, ∑ k : Fin n,
          (P i a * Gα i k * P k c) *
            (∑ j : Fin n, ∑ l : Fin n, P j b * Gα j l * P l d) *
            Hx a b * Hx c d) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [show (∑ j : Fin n, ∑ l : Fin n,
              (P i a * Gα i k * P k c) * (P j b * Gα j l * P l d) *
                Hx a b * Hx c d) =
            (P i a * Gα i k * P k c) *
              (∑ j : Fin n, ∑ l : Fin n, P j b * Gα j l * P l d) *
              Hx a b * Hx c d from by
        rw [show (P i a * Gα i k * P k c) *
                (∑ j : Fin n, ∑ l : Fin n, P j b * Gα j l * P l d) =
              ∑ j : Fin n, ∑ l : Fin n,
                (P i a * Gα i k * P k c) * (P j b * Gα j l * P l d) from by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [Finset.mul_sum]]
        rw [show ((∑ j : Fin n, ∑ l : Fin n,
                (P i a * Gα i k * P k c) * (P j b * Gα j l * P l d)) * Hx a b * Hx c d) =
              ∑ j : Fin n, ∑ l : Fin n,
                (P i a * Gα i k * P k c) * (P j b * Gα j l * P l d) * Hx a b * Hx c d from by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [Finset.sum_mul, Finset.sum_mul]]]
    rw [h1]
    rw [show (∑ i : Fin n, ∑ k : Fin n,
            (P i a * Gα i k * P k c) *
              (∑ j : Fin n, ∑ l : Fin n, P j b * Gα j l * P l d) *
              Hx a b * Hx c d) =
          (∑ i : Fin n, ∑ k : Fin n, P i a * Gα i k * P k c) *
            (∑ j : Fin n, ∑ l : Fin n, P j b * Gα j l * P l d) *
            Hx a b * Hx c d from by
      rw [show (∑ i : Fin n, ∑ k : Fin n, P i a * Gα i k * P k c) *
              (∑ j : Fin n, ∑ l : Fin n, P j b * Gα j l * P l d) =
            ∑ i : Fin n, ∑ k : Fin n, (P i a * Gα i k * P k c) *
              (∑ j : Fin n, ∑ l : Fin n, P j b * Gα j l * P l d) from by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.sum_mul]]
      rw [show ((∑ i : Fin n, ∑ k : Fin n, (P i a * Gα i k * P k c) *
                (∑ j : Fin n, ∑ l : Fin n, P j b * Gα j l * P l d)) * Hx a b * Hx c d) =
            ∑ i : Fin n, ∑ k : Fin n, (P i a * Gα i k * P k c) *
              (∑ j : Fin n, ∑ l : Fin n, P j b * Gα j l * P l d) *
              Hx a b * Hx c d from by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.sum_mul, Finset.sum_mul]]]
  rw [h_factor]
  rw [h_inverse a c, h_inverse b d]

omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem chartFrobeniusSqHSBridge_holds
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    chartFrobeniusSqGradVectorBridge (I := I) (M := M) g α f x := by
  classical
  rw [chartFrobeniusSqHSBridge_def]
  have h_inv := chartFrobeniusInvariance_holds (I := I) g α hf hx
  rw [chartFrobeniusInvariance_def] at h_inv
  rw [h_inv]
  exact (frobeniusSq_grad_vector_eq_chartHessFrobeniusSq (I := I) g hf x).symm

omit [CompactSpace M] in
omit [SigmaCompactSpace M] in
theorem smoothTensorPairingChart_eq_hessPairingChart_pullback
    (g : SmoothRiemannianMetric I M) (α : M)
    (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    smoothTensorPairingChart (I := I) (M := M) g α φ v y =
      hessPairingChart (I := I) g φ
        (smoothScalarToContMDiffMap (I := I) (g := g) v)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  classical
  set x_y : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hx_y_def
  have hx_y_chart : x_y ∈ (chartAt H α).source := by
    have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
      toEuclidean_symm_mem_target (I := I) hy
    have hx_y_source_ext : x_y ∈ (extChartAt I α).source := by
      rw [hx_y_def]
      exact (extChartAt I α).map_target hy_target
    rwa [extChartAt_source_eq_chartAt_source] at hx_y_source_ext
  have h_HS_add : chartFrobeniusSqGradVectorBridge (I := I) (M := M) g α
      (fun z : M => (φ : M → ℝ) z + v.toFun z) x_y := by
    have hf_add : ContMDiff I 𝓘(ℝ) ∞ (fun z : M => (φ : M → ℝ) z + v.toFun z) :=
      φ.contMDiff.add v.smooth
    exact chartFrobeniusSqHSBridge_holds (I := I) g α hf_add hx_y_chart
  have h_HS_sub : chartFrobeniusSqGradVectorBridge (I := I) (M := M) g α
      (fun z : M => (φ : M → ℝ) z - v.toFun z) x_y := by
    have hf_sub : ContMDiff I 𝓘(ℝ) ∞ (fun z : M => (φ : M → ℝ) z - v.toFun z) :=
      φ.contMDiff.sub v.smooth
    exact chartFrobeniusSqHSBridge_holds (I := I) g α hf_sub hx_y_chart
  have h_swap_aux := chartHessian_contraction_comm (I := I) g α (φ : M → ℝ) v.toFun x_y
  exact smoothTensorPairingChart_eq_hessPairingChart_of_HSBridge
    (I := I) (M := M) g α φ v hy h_HS_add h_HS_sub h_swap_aux

end HessianChartAlphaFrobenius
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Regularity/Hessian/Chart/Frobenius.lean ======
