-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CollapsedBallGeometry.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CollapsedReducedVolume.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AsymptoticShrinkerNormalization.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniversalReducedVolume.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniversalKappaConstant.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StandardHarnackLimit
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NormalizedKLimMetricControl
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.HarnackSelectedInjectivity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalVolumeOrder
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostBounds
import Submission.DG.Geometry.Curvature.Bounds.ScalarNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Submission.DG.Analysis.Integration.Measure.Riemannian.ExponentialWeight
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostTwoPoint
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticVolumeRatio
import Submission.DG.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Ordered
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceNormalized
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientAsymptoticReducedVolume
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedVolumeMonotonicity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceSequence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedVolumeNormalization
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RoundBackwardSpaceForm
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkerMassClassification
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NoncompactShrinkerMassClassification

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CollapsedBallGeometry.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance collapsedBallTopology : TopologicalSpace F.M := F.topology
local instance collapsedBallCharted : ChartedSpace H F.M := F.charted
local instance collapsedBallSmooth : IsManifold I ∞ F.M := F.smooth
local instance collapsedBallC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance collapsedBallT2 : T2Space F.M := F.t2
local instance collapsedBallSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

omit [I.Boundaryless] in
private theorem curvature_controlled_point_scalar_le
    (hdim : Module.finrank ℝ E = 3) {r : ℝ} (hr : 0 < r) (x : F.M)
    (hcontrol : r ^ 4 * F.rmNormSq (I := I) 0 x ≤ 1) : F.S.scalar 0 x ≤ 9 / r ^ 2 := by
  have hq := pointedFlow_rmNormSq_nonneg F 0 x
  have hsqrt := Real.sqrt_nonneg (F.rmNormSq (I := I) 0 x)
  have hsquare := Real.sq_sqrt hq
  have hproductSquare : (r ^ 2 * Real.sqrt (F.rmNormSq (I := I) 0 x)) ^ 2 ≤ 1 := by
    calc
      (r ^ 2 * Real.sqrt (F.rmNormSq (I := I) 0 x)) ^ 2 =
          r ^ 4 * F.rmNormSq (I := I) 0 x := by rw [mul_pow, hsquare]; ring
      _ ≤ 1 := hcontrol
  have hproduct : r ^ 2 * Real.sqrt (F.rmNormSq (I := I) 0 x) ≤ 1 :=
    (sq_le_sq₀ (mul_nonneg (sq_nonneg r) hsqrt) zero_le_one).mp (by simpa using hproductSquare)
  have hscalar := scalar_abs_le_rm (F.S.base.metric 0) x
  change |F.S.scalar 0 x| ≤ (Module.finrank ℝ E : ℝ) ^ 2 *
    Real.sqrt (F.rmNormSq (I := I) 0 x) at hscalar
  rw [hdim] at hscalar
  norm_num at hscalar
  have hscalarUpper : F.S.scalar 0 x ≤ 9 * Real.sqrt (F.rmNormSq (I := I) 0 x) :=
    (le_abs_self (F.S.scalar 0 x)).trans hscalar
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hscalarUpper (sq_nonneg r)]


theorem ancientKappaThree_controlledBall_scalar_bound
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p : F.M) {r : ℝ} (hr : 0 < r)
    (hcontrol : ∀ x ∈ riemannianBallOf (F.S.base.metric 0) p r,
      r ^ 4 * F.rmNormSq (I := I) 0 x ≤ 1)
    {t : ℝ} (ht : t ≤ 0) {x : F.M} (hx : x ∈ riemannianBallOf (F.S.base.metric 0) p r) :
    0 ≤ F.S.scalar t x ∧ F.S.scalar t x ≤ 9 / r ^ 2 := by
  obtain ⟨C, hC⟩ := hF.globalScalarBound
  refine ⟨(hC t ht x).1, ?_⟩
  exact ((ancientKappaThree_toKLim F hF hdim).scalar_le_terminal ht x).trans
    (curvature_controlled_point_scalar_le F hdim hr x (hcontrol x hx))


theorem ancientKappaThree_controlledBall_backward_volume
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p : F.M) {r theta : ℝ} (hr : 0 < r) (htheta : 0 < theta)
    (hcontrol : ∀ x ∈ riemannianBallOf (F.S.base.metric 0) p r,
      r ^ 4 * F.rmNormSq (I := I) 0 x ≤ 1) :
    riemannianBallOf (F.S.base.metric (-(theta * r ^ 2))) p r ⊆
        riemannianBallOf (F.S.base.metric 0) p r ∧
    riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric (-(theta * r ^ 2)))
        (riemannianBallOf (F.S.base.metric (-(theta * r ^ 2))) p r) ≤
      ENNReal.ofReal (Real.exp ((27 / 2 : ℝ) * theta)) *
        riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric 0)
          (riemannianBallOf (F.S.base.metric 0) p r) := by
  have hK := ancientKappaThree_toKLim F hF hdim
  have htime : -(theta * r ^ 2) ≤ 0 := neg_nonpos.mpr (by positivity)
  have hballs : riemannianBallOf (F.S.base.metric (-(theta * r ^ 2))) p r ⊆
      riemannianBallOf (F.S.base.metric 0) p r := by
    intro x hx
    exact (hK.edist_le htime le_rfl p x).trans_lt hx
  refine ⟨hballs, ?_⟩
  have hQ : Real.sqrt (Real.exp (9 * theta) ^ Module.finrank ℝ E) =
      Real.exp ((27 / 2 : ℝ) * theta) := by
    rw [hdim]
    have hsq : Real.exp ((27 / 2 : ℝ) * theta) ^ 2 = Real.exp (9 * theta) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have hopen : MeasurableSet (riemannianBallOf (F.S.base.metric 0) p r) :=
    (isOpen_lt (continuous_riemannianEDist (F.S.base.metric 0) p) continuous_const).measurableSet
  have hmetric : ∀ x ∈ riemannianBallOf (F.S.base.metric 0) p r,
      ∀ v : TangentSpace I x,
        (F.S.base.metric (-(theta * r ^ 2))).inner x v v ≤
          Real.exp (9 * theta) * (F.S.base.metric 0).inner x v v := by
    intro x hx v
    have h := hK.metric_inner_le_exp_terminal_bound htime x
      (curvature_controlled_point_scalar_le F hdim hr x (hcontrol x hx)) v
    have heq : (9 / r ^ 2) * (-(-(theta * r ^ 2))) = 9 * theta := by
      field_simp [hr.ne']
    simpa only [heq] using h
  have hvolume := riemannianVolumeMeasure_le_on (F.S.base.metric 0)
    (F.S.base.metric (-(theta * r ^ 2))) hopen (Real.exp_pos (9 * theta)) hmetric
  rw [hQ] at hvolume
  exact (measure_mono hballs).trans hvolume


theorem ancientKappaThree_controlledBall_pole_reducedCost
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p : F.M) {r theta : ℝ} (hr : 0 < r) (htheta : 0 < theta)
    (hcontrol : ∀ x ∈ riemannianBallOf (F.S.base.metric 0) p r,
      r ^ 4 * F.rmNormSq (I := I) 0 x ≤ 1) :
    lCost F.S 0 p p (theta * r ^ 2) / (2 * Real.sqrt (theta * r ^ 2)) ≤ 3 * theta := by
  have htau : 0 < theta * r ^ 2 := by positivity
  have hp : p ∈ riemannianBallOf (F.S.base.metric 0) p r := by
    change riemannianEDistOf (F.S.base.metric 0) p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  have hscalar : ∀ s ∈ Icc 0 (theta * r ^ 2), ∀ x : F.M, 0 ≤ F.S.scalar (0 - s) x := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    intro s hs x
    exact (hC (0 - s) (by change 0 - s ≤ 0; linarith [hs.1]) x).1
  have hbound : ∀ s ∈ Icc 0 (theta * r ^ 2), F.S.scalar (0 - s) p ≤ 9 / r ^ 2 := by
    intro s hs
    exact (ancientKappaThree_controlledBall_scalar_bound F hF hdim p hr hcontrol
      (by linarith [hs.1]) hp).2
  have hcontinuous : ContinuousOn (fun s : ℝ => F.S.scalar (0 - s) p) (Icc 0 (theta * r ^ 2)) := by
    have hmaps : MapsTo (fun s : ℝ => (0 - s, p)) (Icc 0 (theta * r ^ 2))
        (ancientTimeInterval.carrier ×ˢ univ) := by
      intro s hs
      exact ⟨by change 0 - s ≤ 0; linarith [hs.1], mem_univ p⟩
    have h := F.isSolution.scalarCont.comp
      (((continuous_const.fun_sub continuous_id).prodMk continuous_const).continuousOn)
      hmaps
    simpa only [Function.comp_def, Pi.sub_apply, id_eq] using h
  have h := reducedCost_at_pole_le F.S 0 htau hscalar p hbound hcontinuous
  convert h using 1
  field_simp [hr.ne']
  ring

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CollapsedBallGeometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CollapsedReducedVolume.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

private theorem reduced_volume_scale_factor {r theta : ℝ} (hr : 0 < r) (htheta : 0 < theta) :
    (4 * Real.pi * (theta * r ^ 2)) ^ (-(3 / 2 : ℝ)) * r ^ 3 =
      (4 * Real.pi * theta) ^ (-(3 / 2 : ℝ)) := by
  have hmul : 4 * Real.pi * (theta * r ^ 2) = (4 * Real.pi * theta) * r ^ 2 := by ring
  rw [hmul, Real.mul_rpow (by positivity) (sq_nonneg r)]
  have hpower : (r ^ 2) ^ (-(3 / 2 : ℝ)) = (r ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    change r ^ ((2 : ℝ) * (-(3 / 2 : ℝ))) = (r ^ 3)⁻¹
    have hexponent : (2 : ℝ) * (-(3 / 2 : ℝ)) = -(3 : ℝ) := by norm_num
    rw [hexponent, Real.rpow_neg hr.le, Real.rpow_ofNat]
  rw [hpower, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hr.ne'), mul_one]

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance collapsedReducedTopology : TopologicalSpace F.M := F.topology
local instance collapsedReducedCharted : ChartedSpace H F.M := F.charted
local instance collapsedReducedSmooth : IsManifold I ∞ F.M := F.smooth
local instance collapsedReducedC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance collapsedReducedT2 : T2Space F.M := F.t2
local instance collapsedReducedTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle
local instance collapsedReducedSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩


theorem ancientKappaThree_collapsedBall_reducedVolume_upper
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (p : F.M) {r v theta : ℝ} (hr : 0 < r) (hv : 0 < v) (htheta : 0 < theta)
    (hcontrol : ∀ x ∈ riemannianBallOf (F.S.base.metric 0) p r,
      r ^ 4 * F.rmNormSq (I := I) 0 x ≤ 1)
    (hvolume : riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric 0)
      (riemannianBallOf (F.S.base.metric 0) p r) < ENNReal.ofReal (v * r ^ 3)) :
    intrinsicReducedVolume F.S 0 p (theta * r ^ 2) ≤
      ENNReal.ofReal ((4 * Real.pi * theta) ^ (-(3 / 2 : ℝ)) *
        Real.exp ((27 / 2 : ℝ) * theta) * v + collapsedReducedVolumeTail (27 / 2) theta) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let _ : ConnectedSpace F.M := hF.connected
  let tau := theta * r ^ 2
  have htau : 0 < tau := by dsimp only [tau]; positivity
  have htime : -tau ∈ ancientTimeInterval.carrier := by change -tau ≤ 0; linarith
  let L := F.atTime (I := I) (-tau)
  let _ : TopologicalSpace L.M := L.topology
  let P := properMetricOn L (hF.complete (-tau) htime) hF.connected
  let m : MetricSpace F.M := P.ms.replaceTopology (ProperMetricOn.top_eq L P).symm
  let _ : MetricSpace F.M := m
  let d : F.M → ℝ := fun x => dist p x
  let ell : F.M → ℝ := fun x => lCost F.S 0 p x tau / (2 * Real.sqrt tau)
  let A : ℝ := (4 * Real.pi * tau) ^ (-(3 / 2 : ℝ))
  let B : ℝ := 1 + (27 / 2 : ℝ) * theta / 3
  let mu := riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric (-tau))
  have hd (x : F.M) : riemannianEDistOf (F.S.base.metric (-tau)) p x = ENNReal.ofReal (d x) := by
    have h := P.realizes p x
    change riemannianEDistOf (F.S.base.metric (-tau)) p x = ENNReal.ofReal (d x) at h
    exact h
  have hballs (R : ℝ) : {x | d x < R} = riemannianBallOf (F.S.base.metric (-tau)) p R := by
    ext x
    change d x < R ↔ riemannianEDistOf (F.S.base.metric (-tau)) p x < ENNReal.ofReal R
    rw [hd x, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (dist_nonneg : 0 ≤ d x)]
  have hnonneg : ∀ x, 0 ≤ ell x := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    intro x
    apply div_nonneg (lCost_nonneg_of_scalar_nonneg F.S 0 htau.le _ p x) (by positivity)
    intro s hs y
    exact (hC (0 - s) (by change 0 - s ≤ 0; linarith [hs.1]) y).1
  have hcoercive : ∀ x, collapsedVolumeChi * (d x) ^ 2 / (theta * r ^ 2) - B ≤ ell x := by
    intro x
    have h := ancientKappaThree_reducedCost_two_point F hF hdim p x htau
    rw [hd x, ENNReal.toReal_ofReal (dist_nonneg : 0 ≤ d x)] at h
    have hp := ancientKappaThree_controlledBall_pole_reducedCost F hF hdim p hr htheta hcontrol
    dsimp only [B, ell, tau] at h ⊢
    linarith
  have hinner : mu {x | d x < r} ≤ ENNReal.ofReal
      ((Real.exp ((27 / 2 : ℝ) * theta) * v) * r ^ 3) := by
    rw [hballs]
    have h := (ancientKappaThree_controlledBall_backward_volume F hF hdim p hr htheta hcontrol).2
    apply h.trans
    have h' := mul_le_mul_of_nonneg_left hvolume.le
      (bot_le : (0 : ENNReal) ≤ ENNReal.ofReal (Real.exp ((27 / 2 : ℝ) * theta)))
    simpa only [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc] using h'
  have hRic : RicciBoundedBelow (I := I) (F.S.base.metric (-tau)) 0 := by
    intro x v
    rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (F.S.base.metric (-tau)) x).mpr
    intro n c a b
    simpa only [SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hF.nonnegativeCurvatureOperator (-tau) htime x n c a b
  have hcomplete : RiemannianMetricComplete (I := I) (F.S.base.metric (-tau)) :=
    ⟨hF.complete (-tau) htime⟩
  have houter : ∀ j : ℕ, mu {x | d x < r * ((j : ℝ) + 2)} ≤
      ENNReal.ofReal ((4 * Real.pi / 3) * ((j : ℝ) + 2) ^ 3 * r ^ 3) := by
    intro j
    rw [hballs]
    have h := (riemannianBallOf_volume_bishop_nonnegative
      (F.S.base.metric (-tau)) hcomplete hRic p).2 (r * ((j : ℝ) + 2)) (by positivity)
    have homega : euclideanUnitBallVolume 3 = ENNReal.ofReal (4 * Real.pi / 3) := by
      simp only [euclideanUnitBallVolume, EuclideanSpace.volume_ball_fin_three,
        ENNReal.ofReal_one, one_pow, one_mul, mul_comm Real.pi 4]
    rw [hdim, homega, ← ENNReal.ofReal_mul (by positivity)] at h
    convert h using 1
    congr 1
    ring
  have hgauss := gaussian_lintegral_le_inner_add_cubic_tail mu d ell hr htheta
    (A := A) (B := B) (v := Real.exp ((27 / 2 : ℝ) * theta) * v) (W := 4 * Real.pi / 3)
    (by dsimp only [A]; positivity) (by positivity : 0 ≤ 4 * Real.pi / 3)
    hnonneg hcoercive hinner houter
  have hdensity : intrinsicReducedVolume F.S 0 p tau =
      ∫⁻ x, ENNReal.ofReal (A * Real.exp (-ell x)) ∂mu := by
    unfold intrinsicReducedVolume
    simp only [zero_sub, hdim]
    apply lintegral_congr
    intro x
    dsimp only [A, ell]
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add,
      Real.log_mul (by positivity : (4 * Real.pi : ℝ) ≠ 0) htau.ne']
    congr 2
    ring
  rw [← hdensity] at hgauss
  have hscale : A * r ^ 3 = (4 * Real.pi * theta) ^ (-(3 / 2 : ℝ)) :=
    reduced_volume_scale_factor hr htheta
  have hfirst : A * (Real.exp ((27 / 2 : ℝ) * theta) * v) * r ^ 3 =
      (4 * Real.pi * theta) ^ (-(3 / 2 : ℝ)) * Real.exp ((27 / 2 : ℝ) * theta) * v := by
    calc
      _ = (A * r ^ 3) * Real.exp ((27 / 2 : ℝ) * theta) * v := by ring
      _ = _ := by rw [hscale]
  have htail : A * Real.exp B * (4 * Real.pi / 3) * r ^ 3 *
      (∑' j : ℕ, ((j : ℝ) + 2) ^ 3 *
        Real.exp (-collapsedVolumeChi * ((j : ℝ) + 1) ^ 2 / theta)) =
      collapsedReducedVolumeTail (27 / 2) theta := by
    unfold collapsedReducedVolumeTail
    calc
      _ = Real.exp B * (A * r ^ 3) * (4 * Real.pi / 3) *
          (∑' j : ℕ, ((j : ℝ) + 2) ^ 3 *
            Real.exp (-collapsedVolumeChi * ((j : ℝ) + 1) ^ 2 / theta)) := by ring
      _ = _ := by rw [hscale]
  rw [hfirst, htail, ← ENNReal.ofReal_add (by positivity)
    (collapsedReducedVolumeTail_nonneg (27 / 2) htheta)] at hgauss
  exact hgauss

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CollapsedReducedVolume.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AsymptoticShrinkerNormalization.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance normalizedSourceTopology : TopologicalSpace F.M := F.topology
local instance normalizedSourceCharted : ChartedSpace H F.M := F.charted
local instance normalizedSourceSmooth : IsManifold I ∞ F.M := F.smooth
local instance normalizedSourceT2 : T2Space F.M := F.t2
local instance normalizedSourceSigma : SigmaCompactSpace F.M := F.sigmaCompact


attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

theorem exists_samePole_normalized_asymptotic_shrinker
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop) :
    ∃ (q : ℕ → F.M) (L : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      (∀ i, lCost F.S 0 p (q i) (tau i) / (2 * Real.sqrt (tau i)) ≤
        (Module.finrank ℝ E : ℝ) / 2) ∧
      ∃ (Phi : PointedRiemannianConvergenceMaps (I := I) (backwardSliceSequence F tau htau q) L phi)
        (C : MetricConvergenceData (I := I) Phi),
        (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k) ∧
        MetricComplete (I := I) L ∧
        (let _ : TopologicalSpace L.M := L.topology
         let _ : ChartedSpace H L.M := L.charted
         let _ : IsManifold I ∞ L.M := L.smooth
         let _ : T2Space L.M := L.t2
         let _ : SigmaCompactSpace L.M := L.sigmaCompact
         ConnectedSpace L.M ∧
         (∃ x : L.M, metricScalarAt L.metric x ≠ 0) ∧
         (∀ x : L.M, ∀ (n : ℕ) (c : Fin n → ℝ) (v w : Fin n → TangentSpace I x),
           0 ≤ ∑ i, ∑ j, c i * c j * metricRm04StandardAt L.metric x (v i) (w i) (w j) (v j)) ∧
         ∃ f : C^∞⟮I, L.M; ℝ⟯,
           gradientRicciSoliton L.metric f 1 ∧
           IsHamiltonNormalizedPotential L.metric f ∧
           Tendsto (fun i => intrinsicReducedVolume F.S 0 p (tau (phi i)))
             atTop (𝓝 (normalizedShrinkerMass L.metric f))) := by
  classical
  choose q hq using fun i => exists_redLength_le_half_finrank_of_ancient F hF p (htau i)
  obtain ⟨L, phi, hphi, Phi, C, hcanonical, _href, hcomplete, hconnected,
    hpos, hcone, f, hsol, hmass, _hpotential⟩ :=
    exists_backward_slice_normalized_shrinker_of_reducedLength_bound
      F hF p tau htau hescape q hq
  refine ⟨q, L, phi, hphi, hq, Phi, C, hcanonical, hcomplete, hconnected,
    ⟨L.basepoint, (hpos L.basepoint).ne'⟩, ?_, f, hsol.2.1, ?_, ?_⟩
  · intro x m c v w
    exact (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      L.metric x).mp (hcone x) m c v w
  · exact Geometry.normalizedGradientRicciSoliton_potential_equation hsol
  · rw [hmass]
    exact (ancient_reducedVolume_tendsto_atTop F hF p).comp (hescape.comp hphi.tendsto_atTop)

omit [I.Boundaryless] in
set_option backward.isDefEq.respectTransparency false in
theorem ancient_reducedVolume_antitone_of_redVolume_antitone
    (hgap : ∀ (D : RealTimeInterval)
      (S : SolutionOn (I := I) (M := F.M) D)
      (T : ℝ) (x : F.M) {tau1 tau2 : ℝ},
      IsSolutionOn (I := I) S →
      0 < tau1 → tau1 ≤ tau2 → T ∈ D.carrier →
      Set.Ico (T - tau2) T ⊆ D.regular →
      redVolume S T x tau2 ≤ redVolume S T x tau1)
    (p : F.M) :
    AntitoneOn (intrinsicReducedVolume F.S 0 p) (Ioi 0) := by
  intro tau1 h1 tau2 h2 h12
  exact hgap ancientTimeInterval F.S 0 p F.isSolution h1 h12 (by simp)
    (fun t ht => ht.2)

section IcoSlab

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
def redVolumeIcoSlabAntitone {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ (T : ℝ) (x : M) {tau1 tau2 : ℝ},
    IsSolutionOn (I := I) S →
    0 < tau1 → tau1 ≤ tau2 → T ∈ D.carrier →
    Set.Ico (T - tau2) T ⊆ D.regular →
    redVolume S T x tau2 ≤ redVolume S T x tau1

end IcoSlab

omit [I.Boundaryless] in
theorem ancient_reducedVolume_antitone_of_icoSlabAntitone
    (h : ∀ (D : RealTimeInterval) (S : SolutionOn (I := I) (M := F.M) D),
      redVolumeIcoSlabAntitone (I := I) (D := D) S)
    (p : F.M) :
    AntitoneOn (intrinsicReducedVolume F.S 0 p) (Ioi 0) :=
  ancient_reducedVolume_antitone_of_redVolume_antitone F
    (fun D S T x => h D S T x) p

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AsymptoticShrinkerNormalization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniversalReducedVolume.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance universalVolumeTopology : TopologicalSpace F.M := F.topology
local instance universalVolumeCharted : ChartedSpace H F.M := F.charted
local instance universalVolumeSmooth : IsManifold I ∞ F.M := F.smooth
local instance universalVolumeC1 : IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance universalVolumeT2 : T2Space F.M := F.t2
local instance universalVolumeSigma : SigmaCompactSpace F.M := F.sigmaCompact


theorem ancientKappaThree_reducedVolume_lower
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F) (p : F.M)
    {tau0 : ℝ} (htau0 : 0 < tau0) :
    ENNReal.ofReal (Real.exp (-1)) ≤ intrinsicReducedVolume F.S 0 p tau0 := by
  let tau : ℕ → ℝ := fun i => (i : ℝ) + 1
  have htau : ∀ i, 0 < tau i := fun i => by dsimp only [tau]; positivity
  have hescape : Tendsto tau atTop atTop := by
    apply tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    dsimp only [tau]
    linarith
  obtain ⟨q, L, phi, hphi, _hcenters, Phi, C, hcanonical, hcomplete, hgeometry⟩ :=
    exists_samePole_normalized_asymptotic_shrinker F hF p tau htau hescape
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace H L.M := L.charted
  let _ : IsManifold I ∞ L.M := L.smooth
  let _ : IsManifold I 1 L.M := IsManifold.of_le (n := ∞) (by decide)
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  obtain ⟨hconnected, hnonflat, hnco, f, hsoliton, hnormal, hmass⟩ := hgeometry
  have hmassLower : ENNReal.ofReal (Real.exp (-1)) ≤ normalizedShrinkerMass L.metric f := by
    rcases normalized_nonflat_three_shrinker_classification L hdim hcomplete hconnected
      hnonflat hnco f hsoliton hnormal with hround | hdouble | hsingle
    · obtain ⟨hcompact, hscalar, hEin⟩ := hround
      obtain ⟨hT, D, e, hmetric⟩ :=
        ancient_sphericalSpaceFormFlow_of_round_backward_convergence F hdim hF.connected
          tau htau hescape q hphi Phi C hcanonical hcompact (by norm_num : 0 < (3 : ℝ) / 2)
          hscalar hEin
      exact False.elim (hnotround ⟨3 / (2 * F.S.scalar 0 F.basepoint), hT, D, e, hmetric⟩)
    · rw [hdouble]
      apply ENNReal.ofReal_le_ofReal
      have hpos := Real.exp_pos (-1 : ℝ)
      linarith
    · exact hsingle.ge
  apply hmassLower.trans
  apply le_of_tendsto hmass
  have htimes : Tendsto (fun i => tau (phi i)) atTop atTop :=
    hescape.comp hphi.tendsto_atTop
  filter_upwards [htimes.eventually_ge_atTop tau0] with i hi
  exact ancient_reducedVolume_antitone F hF p htau0 (htau (phi i)) hi

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniversalReducedVolume.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniversalKappaConstant.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff


def universalKappaTheta : ℝ :=
  Classical.choose (exists_collapsedVolumeTail_small (27 / 2))

theorem universalKappaTheta_spec :
    0 < universalKappaTheta ∧ universalKappaTheta ≤ 1 ∧
      collapsedReducedVolumeTail (27 / 2) universalKappaTheta < Real.exp (-1) / 4 :=
  Classical.choose_spec (exists_collapsedVolumeTail_small (27 / 2))


def universalKappaConstant : ℝ :=
  (4 * Real.pi * universalKappaTheta) ^ (3 / 2 : ℝ) *
    Real.exp (-((27 / 2 : ℝ) * universalKappaTheta)) * Real.exp (-1) / 4

theorem universalKappaConstant_pos : 0 < universalKappaConstant := by
  have htheta := universalKappaTheta_spec.1
  unfold universalKappaConstant
  positivity


theorem universalKappaConstant_normalization :
    (4 * Real.pi * universalKappaTheta) ^ (-(3 / 2 : ℝ)) *
      Real.exp ((27 / 2 : ℝ) * universalKappaTheta) * universalKappaConstant =
        Real.exp (-1) / 4 := by
  have hb : 0 < 4 * Real.pi * universalKappaTheta := by
    have htheta := universalKappaTheta_spec.1
    positivity
  have hp : (4 * Real.pi * universalKappaTheta) ^ (-(3 / 2 : ℝ)) *
      (4 * Real.pi * universalKappaTheta) ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero]
  have he : Real.exp ((27 / 2 : ℝ) * universalKappaTheta) *
      Real.exp (-((27 / 2 : ℝ) * universalKappaTheta)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold universalKappaConstant
  calc
    _ = ((4 * Real.pi * universalKappaTheta) ^ (-(3 / 2 : ℝ)) *
          (4 * Real.pi * universalKappaTheta) ^ (3 / 2 : ℝ)) *
        (Real.exp ((27 / 2 : ℝ) * universalKappaTheta) *
          Real.exp (-((27 / 2 : ℝ) * universalKappaTheta))) * Real.exp (-1) / 4 := by ring
    _ = _ := by rw [hp, he]; ring

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance universalKappaTopology : TopologicalSpace F.M := F.topology
local instance universalKappaCharted : ChartedSpace H F.M := F.charted
local instance universalKappaSmooth : IsManifold I ∞ F.M := F.smooth
local instance universalKappaT2 : T2Space F.M := F.t2
local instance universalKappaSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩


theorem ancientKappaThree_terminal_universal_noncollapsed
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow F) (p : F.M)
    {r : ℝ} (hr : 0 < r)
    (hcontrol : ∀ x ∈ riemannianBallOf (F.S.base.metric 0) p r,
      r ^ 4 * F.rmNormSq (I := I) 0 x ≤ 1) :
    ENNReal.ofReal (universalKappaConstant * r ^ 3) ≤
      riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric 0)
        (riemannianBallOf (F.S.base.metric 0) p r) := by
  by_contra hvolume
  have htheta := universalKappaTheta_spec.1
  have hlower := ancientKappaThree_reducedVolume_lower F hF hdim hnotround p
    (mul_pos htheta (sq_pos_of_pos hr))
  have hupper := ancientKappaThree_collapsedBall_reducedVolume_upper F hF hdim p hr
    universalKappaConstant_pos htheta hcontrol (lt_of_not_ge hvolume)
  rw [universalKappaConstant_normalization] at hupper
  have hsmall : Real.exp (-1) / 4 +
      collapsedReducedVolumeTail (27 / 2) universalKappaTheta < Real.exp (-1) := by
    have htail := universalKappaTheta_spec.2.2
    have he := Real.exp_pos (-1 : ℝ)
    linarith
  have hnonneg : 0 ≤ Real.exp (-1) / 4 +
      collapsedReducedVolumeTail (27 / 2) universalKappaTheta :=
    add_nonneg (by positivity) (collapsedReducedVolumeTail_nonneg (27 / 2) htheta)
  exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnonneg).mpr hsmall)
    (hlower.trans hupper)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniversalKappaConstant.lean ======
