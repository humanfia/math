-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointLocalCurvature.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Foundations/LocalFlowInjectivity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointInjectivity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/HalfLineMetricData.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointCompactLimit.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientScalarMonotonicity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSqrtLipschitz
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientEndpoint
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CGTInjectivityRadius
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Foundations.NoncollapseInjectivity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NonnegativeCurvatureScalarNorm
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.PointedCompactMetricBounds
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.PointedLowerBound
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.TimeLipschitz
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLinePrecompactness
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Limits.HalfLine
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalMetricCompactness
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientMetricMonotonicity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointLocalCurvature.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set Filter
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private theorem ancient_rmNormSq_le_on_backward_ball
    (U : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hU : IsAncientKappaSolution kappa U)
    (p q : U.M) {A r : ℝ} (hr : 0 ≤ r)
    (hbase : redLength U.S 0 p q 1 ≤ A)
    {t : ℝ} (ht : t ≤ -1) (x : U.M)
    (hdist : riemannianEDistOf (U.S.base.metric (-1)) q x ≤ ENNReal.ofReal r) :
    U.rmNormSq (I := I) t x ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 *
        (3 * (Real.sqrt A + Real.sqrt 3 / 2 * r) ^ 2)) ^ 2 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hscale : scaleMetric (1 : ℝ)⁻¹ (inv_pos.mpr zero_lt_one)
      (U.S.base.metric (-1)) = U.S.base.metric (-1) := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    simp only [scaleMetric_inner, inv_one, one_mul]
  have hlength : redLength U.S 0 p x 1 ≤
      (Real.sqrt A + Real.sqrt 3 / 2 * r) ^ 2 := by
    apply redLength_le_of_rescaled_distance_le U hU p q x zero_lt_one hr hbase
    simpa only [hscale] using hdist
  have hscalarOne : U.S.scalar (-1) x ≤ 3 * redLength U.S 0 p x 1 := by
    simpa only [div_one] using scalar_le_three_mul_redLength_div_of_ancient U hU p x zero_lt_one
  have htzero : t ≤ 0 := ht.trans (by norm_num)
  have hscalar : U.S.scalar t x ≤
      3 * (Real.sqrt A + Real.sqrt 3 / 2 * r) ^ 2 :=
    (hU.scalar_monotoneOn x htzero (by norm_num) ht).trans
      (hscalarOne.trans (mul_le_mul_of_nonneg_left hlength (by norm_num)))
  have htmem : t ∈ ancientTimeInterval.carrier := by
    simpa only [ancientTimeInterval_carrier, mem_Iic] using htzero
  have hroot : Real.sqrt (U.rmNormSq (I := I) t x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        (3 * (Real.sqrt A + Real.sqrt 3 / 2 * r) ^ 2) :=
    (hU.rmNorm_le_scalar t htmem x).trans
      (mul_le_mul_of_nonneg_left hscalar (sq_nonneg _))
  have hnonneg : 0 ≤ U.rmNormSq (I := I) t x := by
    simpa only [PointedFlowData.rmNormSq, SolutionOn.family] using
      normSq0S_nonneg (I := I) (U.S.base.metric t) x 4 (U.S.base.rm04 t x)
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg (U.rmNormSq (I := I) t x))
    (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 2 *
      (3 * (Real.sqrt A + Real.sqrt 3 / 2 * r) ^ 2))).2 hroot
  rwa [Real.sq_sqrt hnonneg] at hsq

variable {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

variable (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)

theorem poleEndpointRescaledFlowSeq_rmNormSq_le_of_redLength_le
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i)
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i))
    (p : F.M) {A r : ℝ} (hr : 0 ≤ r)
    (hbase : ∀ i, redLength
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).S 0 p (q i) 1 ≤ A)
    (i : ℕ) {s : ℝ} (hs : s ≤ 0) (x : F.M)
    (hdist : riemannianEDistOf
      (((poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).S.base.metric 0)
      (q i) x ≤ ENNReal.ofReal r) :
    ((poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).rmNormSq
        (I := I) s x ≤
      ((Module.finrank ℝ E : ℝ) ^ 2 *
        (3 * (Real.sqrt A + Real.sqrt 3 / 2 * r) ^ 2)) ^ 2 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let U := (poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i
  have hdistU : riemannianEDistOf (U.S.base.metric (-1)) (q i) x ≤ ENNReal.ofReal r := by
    have hmetric :
        ((poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).S.base.metric 0 =
          U.S.base.metric (-1) := by
      exact (poleEndpointRescaledFlowSeq_metric_zero F hcar hreg b hbmem tau q hsigma i).trans
        (poleRescaledFlowSeq_metric_neg_one F hcar hreg b hbmem tau q hsigma i).symm
    have htransport := congrArg
      (fun g : SmoothRiemannianMetric I F.M =>
        riemannianEDistOf (I := I) (M := F.M) g (q i) x ≤ ENNReal.ofReal r) hmetric
    apply htransport.mp
    convert hdist using 1
    rfl
  have hbound := ancient_rmNormSq_le_on_backward_ball U (hancient i) p (q i) hr
    (hbase i) (by linarith only [hs] : s - 1 ≤ -1) x hdistU
  change normSq0S
      (((poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).S.base.metric s)
      x 4
      (metricRm04At
        (((poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).S.base.metric s) x)
      ≤ _
  rw [poleEndpointRescaledFlowSeq_metric_eq_shift]
  exact hbound

theorem exists_poleEndpointRescaledFlowSeq_local_curvature_bound
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i)
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).S 0 p (q i) 1 ≤ A)
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i : ℕ, ∀ s ≤ (0 : ℝ), ∀ x : F.M,
      riemannianEDistOf
          (((poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).S.base.metric 0)
          (q i) x ≤ ENNReal.ofReal r →
        ((poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).rmNormSq
          (I := I) s x ≤ K := by
  refine ⟨((Module.finrank ℝ E : ℝ) ^ 2 *
    (3 * (Real.sqrt A + Real.sqrt 3 / 2 * r) ^ 2)) ^ 2, sq_nonneg _, ?_⟩
  intro i s hs x hx
  exact poleEndpointRescaledFlowSeq_rmNormSq_le_of_redLength_le
    F hcar hreg b hbmem tau q hsigma kappa hancient p hr hbase i hs x hx

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointLocalCurvature.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Foundations/LocalFlowInjectivity.lean ======
section



noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Bundle _root_.Manifold MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

private local instance localInjectivityMeasurableE : MeasurableSpace E := borel E
private local instance localInjectivityBorelE : BorelSpace E := ⟨rfl⟩

private theorem curvature_control_radius {C : ℝ} (hC : 0 ≤ C) :
    0 < 1 / (C + 1) ∧ 1 / (C + 1) ≤ 1 ∧ (1 / (C + 1)) ^ 4 * C ≤ 1 := by
  let r : ℝ := 1 / (C + 1)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hproduct : r * (C + 1) = 1 := by
    dsimp only [r]
    exact one_div_mul_cancel (by positivity)
  have hrone : r ≤ 1 := by nlinarith [mul_nonneg hr.le hC]
  have hrC : r * C ≤ 1 := by nlinarith
  have hpower : r ^ 3 ≤ 1 := pow_le_one₀ hr.le hrone
  have hmul := mul_le_mul hpower hrC (mul_nonneg hr.le hC) zero_le_one
  refine ⟨hr, hrone, ?_⟩
  change r ^ 4 * C ≤ 1
  nlinarith only [hmul]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem smallBall_volume_of_unit_curvature
    {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
    (hzero : 0 ∈ D.carrier) {kappa C rho s : ℝ}
    (hnc : PointedFlowNoncollapsedAllScales F kappa)
    (hC : 0 ≤ C) (hrhoOne : rho ≤ 1) (hcontrol : rho ^ 4 * C ≤ 1)
    (hunit : ∀ z : F.M, riemannianEDistOf (F.S.base.metric 0) F.basepoint z <
      ENNReal.ofReal 1 → F.rmNormSq (I := I) 0 z ≤ C)
    (hs : 0 < s) (hsrho : s ≤ rho) :
    ENNReal.ofReal kappa * ENNReal.ofReal s ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric 0)
        {z : F.M | riemannianEDistOf (F.S.base.metric 0) F.basepoint z <
          ENNReal.ofReal s} := by
  let B := PointedFlowData.baseFlowBall (I := I) F hzero s hs
  have hcurvature : B.IsSpatiallyRmControlled := by
    intro z hz
    change riemannianEDistOf (F.S.base.metric 0) F.basepoint z < ENNReal.ofReal s at hz
    have hzunit := hz.trans_le (ENNReal.ofReal_le_ofReal (hsrho.trans hrhoOne))
    change s ^ 4 * F.rmNormSq (I := I) 0 z ≤ 1
    calc
      _ ≤ s ^ 4 * C := mul_le_mul_of_nonneg_left (hunit z hzunit) (pow_nonneg hs.le 4)
      _ ≤ rho ^ 4 * C :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hsrho 4) hC
      _ ≤ 1 := hcontrol
  exact (hnc ⟨0, hzero⟩ B hcurvature).2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem nonempty_flowScaleInjectivityBound_of_noncollapsed_unit_curvature
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hzero : 0 ∈ X.D.carrier) {kappa C : ℝ} (hkappa : 0 < kappa) (hC : 0 ≤ C)
    (hconn : ∀ i, ConnectedSpace (X.term i).M)
    (hnc : ∀ i, PointedFlowNoncollapsedAllScales (X.term i) kappa)
    (hnonneg : ∀ i, PointedFlowNonnegativeCurvatureOperator (X.term i) 0)
    (hunit : ∀ i, ∀ z : (X.term i).M,
      riemannianEDistOf ((X.term i).S.base.metric 0) (X.term i).basepoint z <
        ENNReal.ofReal 1 → (X.term i).rmNormSq (I := I) 0 z ≤ C) :
    Nonempty (FlowScaleInjectivityBound (I := I) X) := by
  classical
  let rho : ℝ := 1 / (C + 1)
  obtain ⟨hrho, hrhoOne, hcontrol⟩ := curvature_control_radius hC
  change 0 < rho at hrho
  change rho ≤ 1 at hrhoOne
  change rho ^ 4 * C ≤ 1 at hcontrol
  let K : ℝ := C + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨rJ, hrJ, hrJrho, herror⟩ :=
    exists_uniform_local_jacobi_scale (Module.finrank ℝ E) hrho hK.le
  let R : ℝ := min rJ (Real.pi / Real.sqrt K)
  have hR : 0 < R := lt_min hrJ (div_pos Real.pi_pos (Real.sqrt_pos.mpr hK))
  have hRj : R ≤ rJ := min_le_left _ _
  have hRrho : R ≤ rho := hRj.trans hrJrho
  have hRpi : R ≤ Real.pi / Real.sqrt K := min_le_right _ _
  have hs : 0 < R / 8 := by positivity
  have hsrho : R / 8 ≤ rho := by linarith
  have hη : 0 < selectedCGTInjRadius E kappa R := selectedCGTInjRadius_pos hkappa hR
  let Y := X.atZero (I := I)
  refine ⟨{ ρ := selectedCGTInjRadius E kappa R, pos := hη, bound := ?_ }⟩
  intro i
  refine ⟨hη, ?_⟩
  intro hcomplete
  let _ : TopologicalSpace (Y.obj i).M := (Y.obj i).topology
  let _ : ChartedSpace H (Y.obj i).M := (Y.obj i).charted
  let _ : IsManifold I ∞ (Y.obj i).M := (Y.obj i).smooth
  let _ : IsManifold I 1 (Y.obj i).M := IsManifold.of_le (n := ∞) (by decide)
  let _ : T2Space (Y.obj i).M := (Y.obj i).t2
  let _ : SigmaCompactSpace (Y.obj i).M := (Y.obj i).sigmaCompact
  let _ : T2Space (TangentBundle I (Y.obj i).M) := (Y.obj i).t2TangentBundle
  let _ : RiemannianBundle (fun y : (Y.obj i).M => TangentSpace I y) :=
    (Y.obj i).riemBundle (I := I)
  let _ : (y : (Y.obj i).M) → InnerProductSpace ℝ (TangentSpace I y) :=
    (Y.obj i).riemInner (I := I)
  let _ : IsContinuousRiemannianBundle E (fun y : (Y.obj i).M => TangentSpace I y) :=
    (Y.obj i).riemBundle_cont (I := I)
  let _ : EMetricSpace (Y.obj i).M := (Y.obj i).emetricSpace (I := I)
  have : IsRiemannianManifold I (Y.obj i).M := ⟨fun _ _ => rfl⟩
  let _ : CompleteSpace (Y.obj i).M := MetricComplete.complete (I := I) (Y.obj i) hcomplete
  let _ : ConnectedSpace (Y.obj i).M := hconn i
  let hEnorm : IsMetricNorm (I := I) (Y.obj i).metric := by
    intro y v
    with_unfolding_all
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) (Y.obj i).metric y v
  have hRm : ∀ y : (Y.obj i).M,
      riemannianEDist I (Y.obj i).basepoint y < ENNReal.ofReal rho →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) (Y.obj i).metric y 4
        (metricRm04At (I := I) (Y.obj i).metric y)) ≤ K := by
    intro y hy
    have hyOf : riemannianEDistOf (I := I) (Y.obj i).metric
        (Y.obj i).basepoint y < ENNReal.ofReal rho := by
      rw [riemannianEDistOf_eq_riemannianEDist (I := I) (Y.obj i).metric hEnorm]
      exact hy
    have hsq := hunit i y (hyOf.trans_le (ENNReal.ofReal_le_ofReal hrhoOne))
    apply Real.sqrt_le_iff.mpr
    refine ⟨hK.le, ?_⟩
    change (X.term i).rmNormSq (I := I) 0 y ≤ K ^ 2
    exact hsq.trans (by dsimp only [K]; nlinarith)
  have hRic : RicciBoundedBelow (I := I) (Y.obj i).metric
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (0 : ℝ) ^ 2)) := by
    intro y v
    have hcone : metricAlgebraicCurvatureTensorAt (I := I) (Y.obj i).metric y ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) := by
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
        (I := I) (Y.obj i).metric y).mpr
      intro m c a b
      have hraw := hnonneg i y m c a b
      change 0 ≤ ∑ j, ∑ k, c j * c k *
        (metricRm04 (I := I) (Y.obj i).metric y) (vec4 (a j) (b j) (b k) (a k)) at hraw
      simpa only [metricRm04StandardAt_apply, metricRm04_apply] using hraw
    have h := metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (I := I) (Y.obj i).metric y hcone v
    change (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (0 : ℝ) ^ 2)) *
      (Y.obj i).metric.inner y v v ≤ ricciTensor (I := I) (Y.obj i).metric y v v
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, neg_zero, zero_mul,
      metricRicciAt_apply_eq_ricciTensor] using h
  have hvolOf := smallBall_volume_of_unit_curvature (X.term i) hzero (hnc i)
    hC hrhoOne hcontrol (hunit i) hs hsrho
  have hvol : ENNReal.ofReal kappa * ENNReal.ofReal (R / 8) ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure (I := I) (M := (Y.obj i).M) (Y.obj i).metric
        {y : (Y.obj i).M | riemannianEDist I (Y.obj i).basepoint y < ENNReal.ofReal (R / 8)} := by
    change ENNReal.ofReal kappa * ENNReal.ofReal (R / 8) ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure (I := I) (M := (Y.obj i).M) (Y.obj i).metric
        {y : (Y.obj i).M | riemannianEDistOf (I := I) (Y.obj i).metric
          (Y.obj i).basepoint y < ENNReal.ofReal (R / 8)} at hvolOf
    simpa only [riemannianEDistOf_eq_riemannianEDist (I := I) (Y.obj i).metric hEnorm]
      using hvolOf
  have hcgt := intrInj_ge_vol_of_ball (I := I) (Y.obj i).metric hEnorm
    (Y.obj i).basepoint hK hR hRrho hRpi hRm
    (fun a ha haR => herror a ha (haR.trans hRj))
    (r₀ := R / 8) (s := R / 8) hs hs (by linarith) (by linarith)
    (q := 0) (by norm_num) hRic hvol
  have hhalf : R / 8 / 2 = R / 16 := by ring
  have hadd : R / 8 + R / 8 = R / 4 := by ring
  rw [hhalf, hadd] at hcgt
  have hinj := (selectedCGTInjRadius_le_quotient (E := E) hkappa.le hR).trans hcgt
  simpa only [Y, PointedRiemannianManifold.intrinsicInjRadius] using hinj

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Foundations/LocalFlowInjectivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointInjectivity.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set Filter
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem nonempty_poleEndpointRescaledFlowSeq_baseInjBound
    (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
    (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
    (hsigma : ∀ i, 0 < tau i + b) {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F)
    (hancient : ∀ i, IsAncientKappaSolution kappa
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength
      ((poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma).term i).S 0 p (q i) 1 ≤ A) :
    Nonempty (FlowScaleInjectivityBound (I := I)
      (poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma)) := by
  obtain ⟨C, hC, hlocal⟩ := exists_poleEndpointRescaledFlowSeq_local_curvature_bound
    F hcar hreg b hbmem tau q hsigma (fun _ => kappa) hancient p hbase 1 zero_le_one
  let Y := poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
  apply nonempty_flowScaleInjectivityBound_of_noncollapsed_unit_curvature Y
    (by change (0 : ℝ) ≤ 0; exact le_rfl) hF.kappa_pos hC
    (fun _ => hF.connected)
    (fun i => poleEndpointRescaledFlowSeq_noncollapsed F hcar hreg b hbmem
      tau q hsigma kappa hF.noncollapsed i)
    (fun i => poleEndpointRescaledFlowSeq_nonnegativeCurvatureOperator F hcar hreg b hbmem
      tau q hsigma hF.nonnegativeCurvatureOperator i le_rfl)
  intro i x hx
  apply hlocal i 0 le_rfl x
  convert hx.le using 1; rfl

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointInjectivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/HalfLineMetricData.lean ======
section



noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_complete_halfLineMetricConvergenceData_of_local_curvature_bound
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = ancientTimeInterval)
    (hcomplete : FlowMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.term i).M := (X.term i).topology
      ConnectedSpace (X.term i).M)
    (hinj : FlowScaleInjectivityBound (I := I) X)
    (hlocal : ∀ A : ℝ, 0 < A → ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M,
          riemannianEDistOf (I := I) ((X.term i).S.base.metric 0)
              (X.term i).basepoint x ≤ ENNReal.ofReal A →
            (X.term i).rmNormSq (I := I) t x ≤ K)
    (hlower : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ x : (X.term i).M, ∀ v : TangentSpace I x,
          c * ((X.term i).S.base.metric 0).inner x v v ≤
            ((X.term i).S.base.metric t).inner x v v) :
    ∃ (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧ ∃ (Phi : PointedCGHMaps (I := I) X P phi)
        (R : SmoothRiemannianMetric I P.M),
        R = P.metric ∧ RiemannianMetricComplete R ∧
        ∃ (bf : BumpFamily Phi) (hsrc : SourceIsSigmaCompact Phi)
          (htgt : TargetIsSigmaCompact Phi)
          (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt),
          ConnectedSpace P.M ∧
            ∀ t : ℝ, t ≤ 0 →
              MetricComplete ({ P with metric := co.gInf t } : PointedRiemannianManifold I) := by
  classical
  have h0 : (0 : ℝ) ∈ X.D.carrier := by
    simp only [hD, ancientTimeInterval_carrier, mem_Iic, le_refl]
  have hjets := exists_eventually_curvDerivNorm_le_on_window_of_local_curvature_bound
    X hD hcomplete hlocal hlower
  obtain ⟨mc, hcanonical, _hreference, hconnectedP⟩ :=
    exists_local_pointed_metric_compactness (X.atZero (I := I))
      (hcomplete.at_time h0) hconnected hinj (fun A hA p => by
        obtain ⟨C, hC, hbound⟩ := hjets A hA 1 zero_lt_one p
        refine ⟨C, hC, hbound.mono fun i hi => ?_⟩
        exact fun x hx => hi 0 ⟨by norm_num, le_rfl⟩ x hx)
  let P := mc.limit
  let : ConnectedSpace P.M := hconnectedP
  let Phi := pointedCGHMapsOfManifold X P mc.subseq mc.maps
  have hsrc : SourceIsSigmaCompact Phi := fun i =>
    DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (Phi.source_open i)
  have htgt : TargetIsSigmaCompact Phi := fun i =>
    DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (Phi.target_open i)
  obtain ⟨bf⟩ := nonempty_bumpFamily Phi
  let G := gSeqExt Phi P.metric bf hsrc htgt
  have hG := eventually_gSeqExt_eq_pullback Phi P.metric bf hsrc htgt
  have hbounds := exists_eventually_pointed_extension_metric_bounds_on_compact
    X hD hcomplete mc.strictMono.tendsto_atTop mc.maps mc.convergence.metrics hcanonical
    mc.limit_complete G hG hlocal hlower
  have hlow := exists_eventually_pointed_metric_extension_lower_bound X
    mc.strictMono.tendsto_atTop mc.maps mc.convergence.metrics hcanonical bf hsrc htgt hlower
  have hwindow (n : ℕ) : Icc (-(n : ℝ)) 0 ⊆ Icc (-((n : ℝ) + 1)) 0 :=
    fun _ ht => ⟨by linarith [ht.1], ht.2⟩
  have hind (n i : ℕ) (K : Set P.M) (hK : IsCompact K) (p : ℕ) :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (-(n : ℝ)) 0, ∀ t ∈ Icc (-(n : ℝ)) 0,
        ∀ q ≤ p, ∀ x ∈ K, metricDerivNorm q (G i s) (G i t) P.metric x ≤ L * |s - t| := by
    have hcar : Icc (-((n : ℝ) + 1)) 0 ⊆ X.D.carrier := by
      rw [hD, ancientTimeInterval_carrier]
      exact Icc_subset_Iic_self
    have hreg : Ico (-((n : ℝ) + 1)) 0 ⊆ X.D.regular := by
      rw [hD, ancientTimeInterval_regular]
      exact Ico_subset_Iio_self
    obtain ⟨L, hL, hb⟩ := exists_metric_extension_time_lipschitz_constant_on_closed_interval
      Phi P.metric bf hsrc htgt (neg_neg_of_pos (by positivity)) hcar hreg i K hK p
    exact ⟨L, hL, fun s hs t ht q hq x hx => hb s (hwindow n hs) t (hwindow n ht) q hq x hx⟩
  have hlip (n : ℕ) (K : Set P.M) (hK : IsCompact K) (p : ℕ) :
      ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ i in atTop,
        ∀ s ∈ Icc (-(n : ℝ)) 0, ∀ t ∈ Icc (-(n : ℝ)) 0, ∀ q ≤ p, ∀ x ∈ K,
          metricDerivNorm q (G i s) (G i t) P.metric x ≤ L * |s - t| := by
    obtain ⟨C, L, _hC, hL, hb⟩ := hbounds ((n : ℝ) + 1) (by positivity) p K hK
    exact ⟨L, hL, hb.mono fun _ hi s hs t ht q hq x hx =>
      hi.2 q hq s (hwindow n hs) t (hwindow n ht) x hx⟩
  have hcov (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-(n : ℝ)) 0) (q : ℕ)
      (K : Set P.M) (hK : IsCompact K) :
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K, metricCovDerivNorm q (G i t) P.metric x ≤ C := by
    obtain ⟨C, L, _hC, _hL, hb⟩ := hbounds ((n : ℝ) + 1) (by positivity) q K hK
    exact ⟨C, hb.mono fun _ hi x hx => hi.1 q le_rfl t (hwindow n ht) x hx⟩
  obtain ⟨co⟩ := exists_halfLineMetricConvergenceData_of_eventual_pointwise_lower
    Phi P.metric bf hsrc htgt hind hlip hcov (fun n t ht x => by
      obtain ⟨c, hc, hb⟩ := hlow ((n : ℝ) + 1) (by positivity)
      exact ⟨c, hc, (hb {x} isCompact_singleton).mono fun _ hi v =>
        hi t (hwindow n ht) x (mem_singleton x) v⟩)
  refine ⟨P, mc.subseq, mc.strictMono, Phi, P.metric, rfl, ?_,
    bf, hsrc, htgt, co, hconnectedP, ?_⟩
  · exact ⟨mc.limit_complete⟩
  · intro t ht0
    obtain ⟨c, hc, hb⟩ := hlow (1 - t) (by linarith)
    apply co.metricComplete_of_eventually_lower Phi mc.limit_complete ht0 hc
    intro x v
    filter_upwards [co.strictMono.tendsto_atTop.eventually (hb {x} isCompact_singleton)]
      with i hi
    exact hi t ⟨by linarith, ht0⟩ x (mem_singleton x) v

end

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/HalfLineMetricData.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointCompactLimit.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

section Inner

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_complete_halfLineMetricConvergenceData_of_poleEndpoint_redLength_bound
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (b : ℝ) (hbmem : b ∈ D.carrier)
    (tau : ℕ → ℝ) (q : ℕ → F.M) (hsigma : ∀ i, 0 < tau i + b)
    (hancient : ∀ i, IsAncientKappaSolution kappa
      ((poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem tau q hsigma).term i))
    {A : ℝ} (hbase : ∀ i, redLength
      ((poleRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem tau q hsigma).term i).S
      0 p (q i) 1 ≤ A) :
    let Y := poleEndpointRescaledFlowSeq F hF.carrier_eq hF.regular_eq b hbmem tau q hsigma
    ∃ (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧ ∃ (Phi : PointedCGHMaps Y P phi)
        (R : SmoothRiemannianMetric I P.M),
        R = P.metric ∧ RiemannianMetricComplete R ∧
        ∃ (bf : BumpFamily Phi) (hsrc : SourceIsSigmaCompact Phi)
          (htgt : TargetIsSigmaCompact Phi)
          (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt),
          ConnectedSpace P.M ∧ ∀ t : ℝ, t ≤ 0 →
            MetricComplete ({ P with metric := co.gInf t } : PointedRiemannianManifold I) := by
  intro Y
  have hYcomplete : FlowMetricComplete Y :=
    poleEndpointRescaledFlowSeq_complete F hF.carrier_eq hF.regular_eq
      b hbmem tau q hsigma (fun t ht => ⟨hF.complete t ht⟩)
  have hYconnected : ∀ i, ConnectedSpace (Y.term i).M := fun _ => hF.connected
  obtain ⟨hinj⟩ := nonempty_poleEndpointRescaledFlowSeq_baseInjBound
    F hF.carrier_eq hF.regular_eq b hbmem tau q hsigma hF hancient p hbase
  have hlocal : ∀ A : ℝ, 0 < A → ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ i in atTop, ∀ t ∈ Icc (-T) 0, ∀ x : (Y.term i).M,
        riemannianEDistOf ((Y.term i).S.base.metric 0) (Y.term i).basepoint x ≤
          ENNReal.ofReal A → (Y.term i).rmNormSq (I := I) t x ≤ K := by
    intro A hA T _
    obtain ⟨K, hK, hcurv⟩ := exists_poleEndpointRescaledFlowSeq_local_curvature_bound
      F hF.carrier_eq hF.regular_eq b hbmem tau q hsigma
        (fun _ => kappa) hancient p hbase A hA.le
    refine ⟨K, hK, Eventually.of_forall ?_⟩
    intro i t ht x hx
    exact hcurv i t ht.2 x hx
  have hlower : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop, ∀ t ∈ Icc (-T) 0, ∀ x : (Y.term i).M,
        ∀ v : TangentSpace I x,
          c * ((Y.term i).S.base.metric 0).inner x v v ≤
            ((Y.term i).S.base.metric t).inner x v v := by
    intro T _
    refine ⟨1, zero_lt_one, Eventually.of_forall ?_⟩
    intro i t ht x v
    have hRic : ∀ s ∈ Ioo t 0, ∀ y : (Y.term i).M, ∀ w : TangentSpace I y,
        0 ≤ (Y.term i).S.ricciAt s y (vec2 w w) := by
      intro s hs y w
      apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
        (I := I) ((Y.term i).S.base.metric s) y).mpr
      intro n c a d
      simpa [SolutionFamily.rm04, metricRm04StandardAt_apply, vec4] using
        poleEndpointRescaledFlowSeq_nonnegativeCurvatureOperator
          F hF.carrier_eq hF.regular_eq b hbmem tau q hsigma
          hF.nonnegativeCurvatureOperator i hs.2.le y n c a d
    have hanti := metric_inner_antitoneOn_of_ricci_nonnegative_interior
      (Y.term i).S (Y.term i).isSolution (a := t) (b := 0)
      (fun s hs => hs.2) (fun s hs => hs.2) hRic x v
    simpa only [one_mul] using hanti ⟨le_rfl, ht.2⟩ ⟨ht.2, le_rfl⟩ ht.2
  exact exists_complete_halfLineMetricConvergenceData_of_local_curvature_bound
    Y rfl hYcomplete hYconnected hinj hlocal hlower

end Inner

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PoleEndpointCompactLimit.lean ======
