-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/AncientScalarTimeControl.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientVolumeComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/Comparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/Comparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientCostBaseTime.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.MeanValue
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.CompleteGlobal
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.ScalarLaplacian
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Regularity
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientTerminalBounds
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import Submission.DG.Analysis.Integration.Measure.Riemannian.MetricComparison
import Submission.DG.Geometry.Curvature.Bounds.RicciUpper
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Approximation
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.BaseTimeSemicontinuity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientMetricMonotonicity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TensorNormFinrankNeZero
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientScalarMonotonicity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/AncientScalarTimeControl.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

private local instance scalarTimeControlC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance scalarTimeControlC2 : IsManifold I 2 M :=
  IsManifold.of_le (n := ∞) (by decide)

theorem exists_scalar_derivative_bound_of_complete_ancient_bounded_curvature
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b K : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (hK : 0 < K)
    (hcomplete : ∀ t ≤ b, RiemannianMetricComplete (I := I) (S.base.metric t))
    (hcurv : ∀ t ≤ b, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t < b, ∀ x : M,
      |deriv (fun s : ℝ => S.scalar s x) t| ≤ C := by
  let d : ℝ := Module.finrank ℝ E
  let B : ℝ := shiCompleteGlobalBound (Module.finrank ℝ E) 2 * K * (1 + Real.sqrt K) ^ 2
  have hB : 0 ≤ B := by
    exact mul_nonneg (mul_nonneg (shiCompleteGlobalBound_nonneg _ _) hK.le) (sq_nonneg _)
  refine ⟨d ^ 6 * B + 2 * d ^ 4 * K ^ 2, by positivity, ?_⟩
  intro t ht x
  let W := RealTimeInterval.closedOpen (t - 2) b (by linarith : t - 2 < b)
  let S' := S.timeRestrict W
  have hS' : IsSolutionOn S' := isSolutionOn_timeRestrict hS
    (by intro s hs; rw [hcarrier]; exact hs.2.le)
    (by intro s hs; rw [hregular]; exact hs.2)
  have hcurv' : ∀ s ∈ Icc (t - 1) t, ∀ y : M,
      nablaKRm04NormSqIntrinsic S' 0 s y ≤ K ^ 2 := by
    intro s hs y
    simpa only [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero, Nat.add_zero,
      S', SolutionOn.timeRestrict] using
      hcurv s (hs.2.trans ht.le) y
  have hsecond : Real.sqrt (nablaKRm04NormSqIntrinsic S 2 t x) ≤ B := by
    have h := shi_positive_slab_of_solution S' hS' (a₀ := t - 1) (a := t) (b := t)
      (by linarith) (by linarith) ht hK (hcomplete (t - 1) (by linarith)) hcurv'
      2 t ⟨le_rfl, le_rfl⟩ x
    have hdifference : t - (t - 1) = 1 := by ring
    have hrestrict : nablaKRm04NormSqIntrinsic S' 2 t x =
        nablaKRm04NormSqIntrinsic S 2 t x := rfl
    rw [hrestrict, hdifference, Real.sqrt_one, div_one] at h
    exact h
  have hlap := Perelman.CanonicalNeighborhood.abs_laplacian_scalar_le_second_curvature S t x
  have hlap' : |laplacianAt (flowG S) t (S.scalar t) x| ≤ d ^ 6 * B :=
    hlap.trans (mul_le_mul_of_nonneg_left hsecond (by positivity))
  have hric := ricTower_normSq_le (I := I) S t 0 x
  have hzero : nablaKRm04NormSqIntrinsic S 0 t x ≤ K ^ 2 := by
    simpa only [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero, Nat.add_zero] using
      hcurv t ht.le x
  have hric' : normSq0S (I := I) (S.family.metric t) x 2 (S.ricci t x) ≤ d ^ 4 * K ^ 2 :=
    hric.trans (mul_le_mul_of_nonneg_left hzero (by positivity))
  have hric0 : 0 ≤ normSq0S (I := I) (S.family.metric t) x 2 (S.ricci t x) :=
    normSq0S_nonneg _ _ _ _
  have htreg : t ∈ D.regular := by rwa [hregular]
  have hevol := scalar_curvature_evolution S hS ⟨t, htreg⟩ x
  rw [(hevol.hasDerivAt (D.regular_mem_nhds htreg)).deriv]
  calc
    |laplacianAt (flowG S) t (S.scalar t) x +
        2 * normSq0S (I := I) (S.family.metric t) x 2 (S.ricci t x)|
        ≤ |laplacianAt (flowG S) t (S.scalar t) x| +
          |2 * normSq0S (I := I) (S.family.metric t) x 2 (S.ricci t x)| := abs_add_le _ _
    _ ≤ d ^ 6 * B + 2 * d ^ 4 * K ^ 2 := by
      rw [abs_of_nonneg (by linarith :
        0 ≤ 2 * normSq0S (I := I) (S.family.metric t) x 2 (S.ricci t x))]
      linarith

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem scalar_sub_le_of_derivative_bound
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b C s t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (hbound : ∀ r < b, ∀ x : M, |deriv (fun u : ℝ => S.scalar u x) r| ≤ C)
    (hst : s ≤ t) (ht : t ≤ b) (x : M) :
    |S.scalar t x - S.scalar s x| ≤ C * (t - s) := by
  have hmap : Continuous (fun r : ℝ => (r, x)) := continuous_id.prodMk continuous_const
  have hmaps : MapsTo (fun r : ℝ => (r, x)) (Icc s t) (D.carrier ×ˢ (univ : Set M)) :=
    fun r hr => ⟨by rw [hcarrier]; exact hr.2.trans ht, mem_univ x⟩
  have hcont := hS.scalarCont.comp hmap.continuousOn hmaps
  have hderiv (r : ℝ) (hr : r ∈ Ico s t) :
      HasDerivWithinAt (fun u : ℝ => S.scalar u x)
        (deriv (fun u : ℝ => S.scalar u x) r) (Ici r) r := by
    have hrreg : r ∈ D.regular := by rw [hregular]; exact hr.2.trans_le ht
    have hdiff : DifferentiableAt ℝ (fun u : ℝ => S.scalar u x) r :=
      (hS.scalarTime (K := D.carrier) (D.regular_subset hrreg) (fun _ h => h) x).differentiableAt
        (D.regular_mem_nhds hrreg)
    exact hdiff.hasDerivAt.hasDerivWithinAt
  have hnorm : ∀ r ∈ Ico s t, ‖deriv (fun u : ℝ => S.scalar u x) r‖ ≤ C :=
    fun r hr => hbound r (hr.2.trans_le ht) x
  exact norm_image_sub_le_of_norm_deriv_right_le_segment hcont hderiv hnorm
    t ⟨hst, le_rfl⟩

theorem exists_scalar_time_lipschitz_bound_of_complete_ancient_bounded_curvature
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b K : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (hK : 0 < K)
    (hcomplete : ∀ t ≤ b, RiemannianMetricComplete (I := I) (S.base.metric t))
    (hcurv : ∀ t ≤ b, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ K ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ≤ b, ∀ t ≤ b, ∀ x : M,
      |S.scalar s x - S.scalar t x| ≤ C * |s - t| := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_scalar_derivative_bound_of_complete_ancient_bounded_curvature
      S hS hcarrier hregular hK hcomplete hcurv
  refine ⟨C, hC, fun s hs t ht x => ?_⟩
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm (S.scalar s x), abs_sub_comm s, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact scalar_sub_le_of_derivative_bound S hS hcarrier hregular hbound hst ht x
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact scalar_sub_le_of_derivative_bound S hS hcarrier hregular hbound hts hs x

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/AncientScalarTimeControl.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientVolumeComparison.lean ======
section


set_option autoImplicit false
noncomputable section

section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Filter Set MeasureTheory
open CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped ContDiff _root_.Manifold _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private local instance terminalFatouTopology : TopologicalSpace F.M := F.topology
private local instance terminalFatouCharted : ChartedSpace H F.M := F.charted
private local instance terminalFatouSmooth : IsManifold I ∞ F.M := F.smooth
private local instance terminalFatouC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance terminalFatouT2 : T2Space F.M := F.t2
private local instance terminalFatouSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance terminalFatouMeasurable : MeasurableSpace F.M := borel F.M
private local instance terminalFatouBorel : BorelSpace F.M := ⟨rfl⟩

theorem ancient_volumeMeasure_le_of_time_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0) :
    riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric t) ≤
      riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric s) := by
  have hRic : ∀ q ∈ Ioo s t, ∀ y : F.M, ∀ w : TangentSpace I y,
      0 ≤ F.S.ricciAt q y (vec2 w w) := by
    intro q hq y w
    have hqmem : q ∈ ancientTimeInterval.carrier := hq.2.le.trans ht
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (F.S.base.metric q) y).mpr
    intro n c a b
    simpa only [SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hF.nonnegativeCurvatureOperator q hqmem y n c a b
  have hmetric (x : F.M) (v : TangentSpace I x) :
      (F.S.base.metric t).inner x v v ≤ (F.S.base.metric s).inner x v v := by
    have hanti := CanonicalNeighborhood.metric_inner_antitoneOn_of_ricci_nonnegative_interior F.S F.isSolution
      (a := s) (b := t) (fun _ hq => hq.2.trans ht)
      (fun _ hq => hq.2.trans_le ht) hRic x v
    exact hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simpa only [one_pow, Real.sqrt_one, ENNReal.ofReal_one, one_smul] using
    volumeMeasure_le (F.S.base.metric s) (F.S.base.metric t) one_pos
      (fun x v => by simpa only [one_mul] using hmetric x v)


end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

section

open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance terminalVolumeTopology : TopologicalSpace F.M := F.topology
local instance terminalVolumeCharted : ChartedSpace H F.M := F.charted
local instance terminalVolumeSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalVolumeT2 : T2Space F.M := F.t2
local instance terminalVolumeSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

theorem exists_ancientKappa_metric_inner_le_exp
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      ∀ x : F.M, ∀ v : TangentSpace I x,
      (F.S.base.metric s).inner x v v ≤
        Real.exp (2 * K * (t - s)) * (F.S.base.metric t).inner x v v := by
  obtain ⟨B, hB⟩ := ancientKappa_rmNormSqBounded_finrank F hF
  let K : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt B
  refine ⟨K, mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  intro s t hst ht x v
  have hslab : Icc s t ⊆ ancientTimeInterval.carrier := fun r hr => hr.2.trans ht
  have hreg : Ioo s t ⊆ ancientTimeInterval.regular := fun r hr => hr.2.trans_le ht
  have hpde := metricPDE_Icc F.S F.isSolution hslab hreg
  have hric : ∀ r ∈ Icc s t, ∀ y : F.M, ∀ w : TangentSpace I y,
      |ricciTensor (F.S.base.metric r) y w w| ≤
        K * (F.S.base.metric r).inner y w w :=
    fun r hr y w => ricci_quadratic_form_bound_of_solution_curvature_bound F.S y w
      (hB r (hslab hr) y)
  have hpair := (metricEquiv_Icc F.S.base.metric hpde hric t ⟨hst, le_rfl⟩ x v).1
  calc
    (F.S.base.metric s).inner x v v =
        Real.exp (2 * K * (t - s)) *
          (Real.exp (-(2 * K * (t - s))) * (F.S.base.metric s).inner x v v) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (2 * K * (t - s)) * (F.S.base.metric t).inner x v v :=
      mul_le_mul_of_nonneg_left hpair (Real.exp_pos _).le

theorem exists_ancientKappa_volumeMeasure_le_exp
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric s) ≤
        ENNReal.ofReal (Real.sqrt (Real.exp (2 * K * (t - s)) ^ Module.finrank ℝ E)) •
          riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric t) := by
  obtain ⟨K, hK, hmetric⟩ := exists_ancientKappa_metric_inner_le_exp F hF
  exact ⟨K, hK, fun s t hst ht =>
    volumeMeasure_le _ _ (Real.exp_pos _) (hmetric s t hst ht)⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientVolumeComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/Comparison.lean ======
section


set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D D' : RealTimeInterval}

theorem lRegularizedAction_le_mul_of_metric_le_of_scalar_le
    (S : SolutionOn (I := I) (M := M) D) (U : SolutionOn (I := I) (M := M) D')
    (hS : IsSolutionOn S) (hU : IsSolutionOn U)
    {T R a A : ℝ} (ha : 0 ≤ a)
    (hT : ∀ s ∈ Icc 0 a, T - s ^ 2 ∈ D.carrier)
    (hR : ∀ s ∈ Icc 0 a, R - s ^ 2 ∈ D'.carrier)
    (alpha : ℝ → M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (hmetric : ∀ s ∈ Icc 0 a,
      (S.base.metric (T - s ^ 2)).inner (alpha s) (lVelocity alpha s) (lVelocity alpha s) ≤
        A * (U.base.metric (R - s ^ 2)).inner (alpha s) (lVelocity alpha s) (lVelocity alpha s))
    (hscalar : ∀ s ∈ Icc 0 a, S.scalar (T - s ^ 2) (alpha s) ≤ A * U.scalar (R - s ^ 2) (alpha s)) :
    lRegularizedAction S T alpha 0 a ≤ A * lRegularizedAction U R alpha 0 a := by
  have hST : ContinuousOn (lRegularizedLagrangian S T alpha) (Icc 0 a) := by
    have hmap : ContinuousOn (fun s : ℝ => (T, s)) (Icc 0 a) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hmaps : MapsTo (fun s : ℝ => (T, s)) (Icc 0 a)
        {z : ℝ × ℝ | z.1 - z.2 ^ 2 ∈ D.carrier} := hT
    have hc := (lRegularizedLagrangian_continuousOn_carrier S hS alpha halpha).comp hmap hmaps
    exact hc
  have hUR : ContinuousOn (lRegularizedLagrangian U R alpha) (Icc 0 a) := by
    have hmap : ContinuousOn (fun s : ℝ => (R, s)) (Icc 0 a) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have hmaps : MapsTo (fun s : ℝ => (R, s)) (Icc 0 a)
        {z : ℝ × ℝ | z.1 - z.2 ^ 2 ∈ D'.carrier} := hR
    have hc := (lRegularizedLagrangian_continuousOn_carrier U hU alpha halpha).comp hmap hmaps
    exact hc
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 a) :
      lRegularizedLagrangian S T alpha s ≤ A * lRegularizedLagrangian U R alpha s := by
    have hkin := mul_le_mul_of_nonneg_left (hmetric s hs) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hscal := mul_le_mul_of_nonneg_left (hscalar s hs) (by positivity : 0 ≤ 2 * s ^ 2)
    change (1 / 2 : ℝ) * _ + 2 * s ^ 2 * _ ≤ A * ((1 / 2 : ℝ) * _ + 2 * s ^ 2 * _)
    nlinarith only [hkin, hscal]
  have h := intervalIntegral.integral_mono_on (μ := volume) ha (hST.intervalIntegrable_of_Icc ha)
    ((hUR.intervalIntegrable_of_Icc ha).const_mul A) hpoint
  simpa only [lRegularizedAction, intervalIntegral.integral_const_mul] using h


end DifferentialGeometry.PDE.RicciFlow.Perelman
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Regularized/Comparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/Comparison.lean ======
section


set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D D' : RealTimeInterval}

theorem lCost_le_mul_of_metric_le_of_scalar_le [PreconnectedSpace M]
    (S : SolutionOn (I := I) (M := M) D) (U : SolutionOn (I := I) (M := M) D')
    (hS : IsSolutionOn S) (hU : IsSolutionOn U)
    {T R tau A : ℝ} (htau : 0 < tau) (hA : 0 ≤ A)
    (hT : Icc (T - tau) T ⊆ D.carrier) (hR : Icc (R - tau) R ⊆ D'.carrier)
    (hscalarS : ∀ s ∈ Icc 0 tau, ∀ y : M, 0 ≤ S.scalar (T - s) y)
    (hmetric : ∀ s ∈ Icc 0 tau, ∀ y : M, ∀ v : TangentSpace I y,
      (S.base.metric (T - s)).inner y v v ≤ A * (U.base.metric (R - s)).inner y v v)
    (hscalar : ∀ s ∈ Icc 0 tau, ∀ y : M, S.scalar (T - s) y ≤ A * U.scalar (R - s) y)
    (p q : M) : lCost S T p q tau ≤ A * lCost U R p q tau := by
  have happrox (B : ℝ) (hB : lCost U R p q tau < B) : lCost S T p q tau ≤ A * B := by
    obtain ⟨alpha, halpha, hstart, hend, hact⟩ :=
      exists_lRegularizedAction_lt_of_lCost_lt_of_preconnected U R p q tau htau B hB
    have hsquare (s : ℝ) (hs : s ∈ Icc 0 (Real.sqrt tau)) : s ^ 2 ∈ Icc 0 tau :=
      ⟨sq_nonneg _, (sq_le_sq₀ hs.1 (Real.sqrt_nonneg tau)).mpr hs.2 |>.trans_eq (Real.sq_sqrt htau.le)⟩
    have hleft := lCost_le_lRegularizedAction_of_scalar_nonneg S htau.le hscalarS alpha halpha
    rw [hstart, hend] at hleft
    have haction := lRegularizedAction_le_mul_of_metric_le_of_scalar_le S U hS hU
      (Real.sqrt_nonneg tau)
      (fun s hs => hT ⟨sub_le_sub_left (hsquare s hs).2 T, sub_le_self _ (hsquare s hs).1⟩)
      (fun s hs => hR ⟨sub_le_sub_left (hsquare s hs).2 R, sub_le_self _ (hsquare s hs).1⟩)
      alpha halpha (fun s hs => hmetric (s ^ 2) (hsquare s hs) _ _)
      (fun s hs => hscalar (s ^ 2) (hsquare s hs) _)
    exact hleft.trans (haction.trans (mul_le_mul_of_nonneg_left hact.le hA))
  have hlim : Tendsto (fun B : ℝ => A * B) (𝓝[>] lCost U R p q tau)
      (𝓝 (A * lCost U R p q tau)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    ((show ∀ᶠ B in 𝓝[>] lCost U R p q tau, lCost U R p q tau < B from
      self_mem_nhdsWithin).mono fun B hB => happrox B hB)

end DifferentialGeometry.PDE.RicciFlow.Perelman
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Cost/Comparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientCostBaseTime.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set
open CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff _root_.Manifold

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private local instance terminalCostTopology : TopologicalSpace F.M := F.topology
private local instance terminalCostCharted : ChartedSpace H F.M := F.charted
private local instance terminalCostSmooth : IsManifold I ∞ F.M := F.smooth
private local instance terminalCostC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance terminalCostT2 : T2Space F.M := F.t2
private local instance terminalCostSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_lCost_base_time_bound_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R T tau : ℝ}, R ≤ T → T ≤ 0 → 0 < tau →
      ∀ p q : F.M, lCost F.S T p q tau ≤ lCost F.S R p q tau +
        2 * Real.sqrt tau ^ 3 * C * (T - R) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : ConnectedSpace F.M := hF.connected
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _ht, x, hx⟩ := hF.notFlat
    exact ⟨Tensor0SBundle.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.base.metric t) x (by decide : 0 < 4) (F.S.base.rm04 t x) hx⟩
  obtain ⟨B, hB⟩ := ancientKappa_rmNormSqBounded_finrank F hF
  let K := |B| + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hBK : B ≤ K ^ 2 := by
    dsimp only [K]
    nlinarith [le_abs_self B, abs_nonneg B, sq_nonneg (|B|)]
  obtain ⟨C, hC, hscalarTime⟩ :=
    DifferentialGeometry.PDE.RicciFlow.exists_scalar_time_lipschitz_bound_of_complete_ancient_bounded_curvature
      F.S F.isSolution hF.carrier_eq hF.regular_eq hK
      (fun t ht => ⟨hF.complete t ht⟩) (fun t ht x => (hB t ht x).trans hBK)
  have hmetric (x : F.M) (v : TangentSpace I x) :
      AntitoneOn (fun t => (F.S.base.metric t).inner x v v) (Iic 0) :=
    ancientModel_metric_inner_antitoneOn F hF x v
  obtain ⟨Bscalar, hBscalar⟩ := hF.globalScalarBound
  refine ⟨C, hC, ?_⟩
  intro R T tau hRT hT htau p q
  exact lCost_le_add_of_metric_antitone_of_scalar_time_lipschitz F.S F.isSolution
    hF.carrier_eq hC hmetric hscalarTime (fun t ht x => (hBscalar t ht x).1)
    hRT hT htau p q

theorem exists_lCost_base_time_exp_bound_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R T tau : ℝ}, R ≤ T → T ≤ 0 → 0 < tau →
      ∀ p q : F.M, lCost F.S R p q tau ≤
        Real.exp (K * (T - R)) * lCost F.S T p q tau := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : ConnectedSpace F.M := hF.connected
  obtain ⟨K, hK, hm⟩ := exists_ancientKappa_metric_inner_le_exp F hF
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  refine ⟨2 * K, mul_nonneg (by norm_num) hK, ?_⟩
  intro R T tau hRT hT htau p q
  apply lCost_le_mul_of_metric_le_of_scalar_le F.S F.S F.isSolution F.isSolution
    htau (Real.exp_pos _).le
    (fun s hs => hs.2.trans (hRT.trans hT)) (fun s hs => hs.2.trans hT)
    (fun s hs x => (hC (R - s) ((sub_le_self _ hs.1).trans (hRT.trans hT)) x).1)
  · intro s hs x v
    have h := hm (R - s) (T - s) (sub_le_sub_right hRT _) ((sub_le_self _ hs.1).trans hT) x v
    simpa only [sub_sub_sub_cancel_right] using h
  · intro s hs x
    have hRs : R - s ≤ 0 := (sub_le_self _ hs.1).trans (hRT.trans hT)
    have hTs : T - s ≤ 0 := (sub_le_self _ hs.1).trans hT
    have hsc := ancientKappa_scalar_monotoneOn F hF x hRs hTs (sub_le_sub_right hRT _)
    have he : 1 ≤ Real.exp (2 * K * (T - R)) := Real.one_le_exp (mul_nonneg
      (mul_nonneg (by norm_num) hK) (sub_nonneg.mpr hRT))
    exact hsc.trans (le_mul_of_one_le_left (hC (T - s) hTs x).1 he)


end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientCostBaseTime.lean ======
