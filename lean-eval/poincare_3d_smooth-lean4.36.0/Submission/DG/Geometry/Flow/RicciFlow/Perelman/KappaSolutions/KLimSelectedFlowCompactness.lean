-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimSelectedLocalGeometry.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimSelectedInjectivity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimSelectedFlowCompactness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.HarnackPointSelection
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimCurvatureBounds
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.HarnackSelectedInjectivity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimNormalization
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalAncientFlowCompactness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessBallCapture

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimSelectedLocalGeometry.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance klimSelectedLocalTopology : TopologicalSpace F.M := F.topology
local instance klimSelectedLocalCharted : ChartedSpace H F.M := F.charted
local instance klimSelectedLocalSmooth : IsManifold I ∞ F.M := F.smooth
local instance klimSelectedLocalC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance klimSelectedLocalT2 : T2Space F.M := F.t2
local instance klimSelectedLocalSigma : SigmaCompactSpace F.M := F.sigmaCompact

variable {kappa : ℝ}

theorem terminalCurvatureNormalizedFlowSeq_klim_three_rmNormSq_bound
    (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 3)
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) (i : ℕ) (r : ℝ)
    (hlocal : ∀ z : F.M,
      (riemannianEDistOf (I := I) (F.S.base.metric 0) z (x i)).toReal < r →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    {s : ℝ} (hs : s ≤ 0) (z : F.M)
    (hz : (@riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)).obj i).metric
      z (x i)).toReal < r * Real.sqrt (F.S.scalar 0 (x i))) :
    ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).rmNormSq (I := I) s z ≤ 48 := by
  have h := terminalCurvatureNormalizedFlowSeq_three_rmNormSq_bound_mul
    F hK hdim x hQ i r 4 hlocal hs z hz
  norm_num at h ⊢
  exact h

theorem terminalCurvatureNormalizedFlowSeq_klim_three_smallBall_volume
    (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 3)
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) (i : ℕ) (r : ℝ)
    (hlocal : ∀ z : F.M,
      (riemannianEDistOf (I := I) (F.S.base.metric 0) z (x i)).toReal < r →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (y : F.M) (rho : ℝ) (hrho : 0 < rho) (hrhoQuarter : rho ≤ 1 / 4)
    (hdomain : riemannianBallOf (I := I)
        (scaleMetric (F.S.scalar 0 (x i)) (hQ i) (F.S.base.metric 0)) y rho ⊆
      {z : F.M | (riemannianEDistOf (I := I)
        (scaleMetric (F.S.scalar 0 (x i)) (hQ i) (F.S.base.metric 0)) z (x i)).toReal <
          r * Real.sqrt (F.S.scalar 0 (x i))}) :
    ENNReal.ofReal kappa * ENNReal.ofReal rho ^ 3 ≤
      riemannianVolumeMeasure (I := I) (M := F.M)
        (scaleMetric (F.S.scalar 0 (x i)) (hQ i) (F.S.base.metric 0))
        (riemannianBallOf (I := I)
          (scaleMetric (F.S.scalar 0 (x i)) (hQ i) (F.S.base.metric 0)) y rho) := by
  let S : SolutionOn (I := I) (M := F.M) ancientTimeInterval :=
    ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S
  let g0 : SmoothRiemannianMetric I F.M :=
    scaleMetric (F.S.scalar 0 (x i)) (hQ i) (F.S.base.metric 0)
  have hmetric : S.base.metric 0 = g0 :=
    terminalCurvatureNormalizedFlowSeq_metric F hK x hQ i
  let time : ancientTimeInterval.FlowTime := ⟨0, by simp⟩
  let B : FlowMetricBall S time := ⟨y, rho, hrho⟩
  have hset : B.set = riemannianBallOf (I := I) g0 y rho := by
    change {z : F.M | riemannianEDistOf (I := I) (S.base.metric 0) y z <
      ENNReal.ofReal rho} = _
    rw [hmetric]
    rfl
  have hcontrol : B.IsSpatiallyRmControlled := by
    intro z hz
    have hzball : z ∈ riemannianBallOf (I := I) g0 y rho := by
      rw [← hset]
      exact hz
    have hzdomain := hdomain hzball
    have hzterminal : (@riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)).obj i).metric
        z (x i)).toReal < r * Real.sqrt (F.S.scalar 0 (x i)) := by
      rw [terminalCurvatureNormalizedFlowSeq_metric]
      exact hzdomain
    have hRm := terminalCurvatureNormalizedFlowSeq_klim_three_rmNormSq_bound
      F hK hdim x hQ i r hlocal (s := 0) le_rfl z hzterminal
    have hpow : rho ^ 4 ≤ (1 / 4 : ℝ) ^ 4 :=
      pow_le_pow_left₀ hrho.le hrhoQuarter 4
    have hmul := mul_le_mul_of_nonneg_left hRm (pow_nonneg hrho.le 4)
    change rho ^ 4 *
      ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).rmNormSq (I := I) 0 z ≤ 1
    nlinarith
  have hvolume := (terminalCurvatureNormalizedFlowSeq_noncollapsed
    F hK x hQ i time B hcontrol).2
  change ENNReal.ofReal kappa * ENNReal.ofReal rho ^ Module.finrank ℝ E ≤
    riemannianVolumeMeasure (I := I) (M := F.M) (S.base.metric 0) B.set at hvolume
  rw [hdim, hmetric, hset] at hvolume
  exact hvolume

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimSelectedLocalGeometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimSelectedInjectivity.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter _root_.Manifold MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

private local instance klimSelectedInjMeasurableE : MeasurableSpace E := borel E
private local instance klimSelectedInjBorelE : BorelSpace E := ⟨rfl⟩
local instance klimSelectedInjTopology : TopologicalSpace F.M := F.topology
local instance klimSelectedInjCharted : ChartedSpace H F.M := F.charted
local instance klimSelectedInjSmooth : IsManifold I ∞ F.M := F.smooth
local instance klimSelectedInjC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance klimSelectedInjSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance klimSelectedInjT2 : T2Space F.M := F.t2
local instance klimSelectedInjTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle

variable {kappa : ℝ}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem klimSelectedInj_edist_comm
    (g : SmoothRiemannianMetric I F.M) (y z : F.M) :
    riemannianEDistOf (I := I) g y z = riemannianEDistOf (I := I) g z y := by
  let _ : RiemannianBundle (fun q : F.M => TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist I y z = Manifold.riemannianEDist I z y
  exact Manifold.riemannianEDist_comm (I := I) (x := y) (y := z)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
def terminalCurvatureNormalizedFlowSeq_klim_three_baseInjBound
    (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 3)
    (x : ℕ → F.M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hlocal : ∀ i z,
      (riemannianEDistOf (I := I) (F.S.base.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hlarge : ∀ i, 1 / 4 < r i * Real.sqrt (F.S.scalar 0 (x i))) :
    FlowScaleInjectivityBound (I := I) (terminalCurvatureNormalizedFlowSeq F hK x hQ) := by
  classical
  let hscale := exists_uniform_local_jacobi_scale
    (Module.finrank ℝ E) (R := (1 / 4 : ℝ)) (K := 7) (by norm_num) (by norm_num)
  let rJ : ℝ := hscale.choose
  have hrJ : 0 < rJ := hscale.choose_spec.1
  have hrJQuarter : rJ ≤ 1 / 4 := hscale.choose_spec.2.1
  have herror := hscale.choose_spec.2.2
  let R : ℝ := min rJ (Real.pi / Real.sqrt 7)
  have hR : 0 < R := lt_min hrJ (div_pos Real.pi_pos (by positivity))
  have hRj : R ≤ rJ := min_le_left _ _
  have hRQuarter : R ≤ 1 / 4 := hRj.trans hrJQuarter
  have hRpi : R ≤ Real.pi / Real.sqrt 7 := min_le_right _ _
  have hs : 0 < R / 8 := by positivity
  have hsQuarter : R / 8 ≤ 1 / 4 := by linarith
  have hη : 0 < selectedCGTInjRadius E kappa R :=
    selectedCGTInjRadius_pos (E := E) hK.kappa_pos hR
  let Y := (terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)
  refine { ρ := selectedCGTInjRadius E kappa R, pos := hη, bound := ?_ }
  intro i
  refine ⟨hη, ?_⟩
  intro hcomplete
  let _ : TopologicalSpace (Y.obj i).M := (Y.obj i).topology
  let _ : ChartedSpace H (Y.obj i).M := (Y.obj i).charted
  let _ : IsManifold I ∞ (Y.obj i).M := (Y.obj i).smooth
  let _ : IsManifold I 1 (Y.obj i).M :=
    IsManifold.of_le (I := I) (M := (Y.obj i).M) (n := ∞) (by decide)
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
  let _ : ConnectedSpace (Y.obj i).M := hK.connected
  let hEnorm : IsMetricNorm (I := I) (Y.obj i).metric := by
    intro y v
    with_unfolding_all
      exact tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) (Y.obj i).metric y v
  let g : @SmoothRiemannianMetric E _ _ H _ I F.M F.topology F.charted F.smooth :=
    scaleMetric (F.S.scalar 0 (x i)) (hQ i)
      (F.S.base.metric (parabolicTime 0 (F.S.scalar 0 (x i)) 0))
  have hmetric : g = scaleMetric (F.S.scalar 0 (x i)) (hQ i) (F.S.base.metric 0) := by
    dsimp only [g]
    rw [parabolicTime_zero]
  have hRm : ∀ y : (Y.obj i).M,
      riemannianEDist I (Y.obj i).basepoint y < ENNReal.ofReal (1 / 4) →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) (Y.obj i).metric y 4
        (metricRm04At (I := I) (Y.obj i).metric y)) ≤ 7 := by
    intro y hy
    have hyOf : @riemannianEDistOf E _ _ H _ I (Y.obj i).M
        (Y.obj i).topology (Y.obj i).charted (Y.obj i).smooth
        (Y.obj i).metric (Y.obj i).basepoint y <
        ENNReal.ofReal (1 / 4) := by
      rw [riemannianEDistOf_eq_riemannianEDist (I := I) (Y.obj i).metric hEnorm]
      exact hy
    change F.M at y
    change riemannianEDistOf (I := I) g (x i) y < ENNReal.ofReal (1 / 4) at hyOf
    have hyreal : (riemannianEDistOf (I := I) (M := F.M) g y (x i)).toReal <
        r i * Real.sqrt (F.S.scalar 0 (x i)) := by
      exact (congrArg ENNReal.toReal (klimSelectedInj_edist_comm F g y (x i))).trans_lt
        ((ENNReal.toReal_lt_of_lt_ofReal hyOf).trans (hlarge i))
    have hsq := terminalCurvatureNormalizedFlowSeq_klim_three_rmNormSq_bound
      F hK hdim x hQ i (r i) (hlocal i) (s := 0) le_rfl y hyreal
    change Tensor0SBundle.normSq0S (I := I) (M := F.M) g y 4
      (metricRm04 (I := I) (M := F.M) g y) ≤ 48 at hsq
    rw [metricRm04_apply] at hsq
    change Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
      (metricRm04At (I := I) g y)) ≤ 7
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num, hsq.trans (by norm_num)⟩
  have hnonneg := terminalCurvatureNormalizedFlowSeq_nonnegativeCurvatureOperator
    F hK x hQ i (s := 0) le_rfl
  have hRic : RicciBoundedBelow (I := I) (Y.obj i).metric
      (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (0 : ℝ) ^ 2)) := by
    intro y v
    change F.M at y
    change TangentSpace I y at v
    have hcone : metricAlgebraicCurvatureTensorAt (I := I) g y ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) := by
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
        (I := I) g y).mpr
      intro m c a b
      have ht := hnonneg y m c a b
      change 0 ≤ ∑ j, ∑ l, c j * c l *
        (metricRm04 (I := I) (M := F.M) g y)
          (vec4 (I := I) (a j) (b j) (b l) (a l)) at ht
      simpa only [metricRm04StandardAt_apply, metricRm04_apply] using ht
    have h := metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (I := I) g y hcone v
    change (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (0 : ℝ) ^ 2)) *
      g.inner y v v ≤ ricciTensor (I := I) g y v v
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, neg_zero, zero_mul,
      metricRicciAt_apply_eq_ricciTensor] using h
  have hdomain : riemannianBallOf (I := I) g (x i) (R / 8) ⊆
      {z : F.M | (riemannianEDistOf (I := I) g z (x i)).toReal <
        r i * Real.sqrt (F.S.scalar 0 (x i))} := by
    intro z hz
    change riemannianEDistOf (I := I) g (x i) z < ENNReal.ofReal (R / 8) at hz
    change (riemannianEDistOf (I := I) g z (x i)).toReal < _
    exact (congrArg ENNReal.toReal (klimSelectedInj_edist_comm F g z (x i))).trans_lt
      (((ENNReal.toReal_lt_of_lt_ofReal hz).trans_le hsQuarter).trans (hlarge i))
  have hdomainScaled : riemannianBallOf (I := I)
      (scaleMetric (F.S.scalar 0 (x i)) (hQ i) (F.S.base.metric 0)) (x i) (R / 8) ⊆
      {z : F.M | (riemannianEDistOf (I := I)
        (scaleMetric (F.S.scalar 0 (x i)) (hQ i) (F.S.base.metric 0)) z (x i)).toReal <
          r i * Real.sqrt (F.S.scalar 0 (x i))} := by
    simpa only [hmetric] using hdomain
  have hvolScaled := terminalCurvatureNormalizedFlowSeq_klim_three_smallBall_volume
    F hK hdim x hQ i (r i) (hlocal i) (x i) (R / 8) hs hsQuarter hdomainScaled
  have hvolOf : ENNReal.ofReal kappa * ENNReal.ofReal (R / 8) ^ 3 ≤
      riemannianVolumeMeasure (I := I) (M := F.M) g
        (riemannianBallOf (I := I) g (x i) (R / 8)) := by
    simpa only [hmetric] using hvolScaled
  have hvol : ENNReal.ofReal kappa * ENNReal.ofReal (R / 8) ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure (I := I) (M := (Y.obj i).M) (Y.obj i).metric
        {y : (Y.obj i).M | riemannianEDist I (Y.obj i).basepoint y <
          ENNReal.ofReal (R / 8)} := by
    change ENNReal.ofReal kappa * ENNReal.ofReal (R / 8) ^ 3 ≤
      riemannianVolumeMeasure (I := I) (M := (Y.obj i).M) (Y.obj i).metric
        {y : (Y.obj i).M | riemannianEDistOf (I := I) (Y.obj i).metric
          (Y.obj i).basepoint y < ENNReal.ofReal (R / 8)} at hvolOf
    simpa only [hdim,
      riemannianEDistOf_eq_riemannianEDist (I := I) (Y.obj i).metric hEnorm] using hvolOf
  have hcgt := intrInj_ge_vol_of_ball (I := I) (Y.obj i).metric hEnorm
    (Y.obj i).basepoint (K := 7) (ρ := (1 / 4 : ℝ)) (R := R)
    (by norm_num) hR hRQuarter hRpi hRm
    (fun a ha haR => herror a ha (haR.trans hRj))
    (r₀ := R / 8) (s := R / 8) hs hs (by linarith) (by linarith)
    (q := 0) (by norm_num) hRic hvol
  have hhalf : R / 8 / 2 = R / 16 := by ring
  have hadd : R / 8 + R / 8 = R / 4 := by ring
  rw [hhalf, hadd] at hcgt
  have hinj := (selectedCGTInjRadius_le_quotient (E := E) hK.kappa_pos.le hR).trans hcgt
  simpa only [Y, PointedRiemannianManifold.intrinsicInjRadius] using hinj

theorem exists_terminalCurvatureNormalizedFlowSeq_klim_three_baseInjBound_tail
    (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 3)
    (x : ℕ → F.M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hlocal : ∀ i z,
      (riemannianEDistOf (I := I) (F.S.base.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hexpand : Tendsto (fun i => r i * Real.sqrt (F.S.scalar 0 (x i))) atTop atTop) :
    ∃ N : ℕ, Nonempty (FlowScaleInjectivityBound (I := I)
      (terminalCurvatureNormalizedFlowSeq F hK (fun i => x (N + i))
        (fun i => hQ (N + i)))) := by
  have hevent : ∀ᶠ i in atTop, 1 / 4 < r i * Real.sqrt (F.S.scalar 0 (x i)) :=
    hexpand.eventually (eventually_gt_atTop (1 / 4))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨N, ⟨terminalCurvatureNormalizedFlowSeq_klim_three_baseInjBound F hK hdim
    (fun i => x (N + i)) (fun i => r (N + i)) (fun i => hQ (N + i))
    (fun i => hlocal (N + i)) ?_⟩⟩
  intro i
  exact hN (N + i) (Nat.le_add_right N i)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimSelectedInjectivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimSelectedFlowCompactness.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter _root_.Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance klimSelectedFlowTopology : TopologicalSpace F.M := F.topology
local instance klimSelectedFlowCharted : ChartedSpace H F.M := F.charted
local instance klimSelectedFlowSmooth : IsManifold I ∞ F.M := F.smooth
local instance klimSelectedFlowOne : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance klimSelectedFlowT2 : T2Space F.M := F.t2
local instance klimSelectedFlowSigma : SigmaCompactSpace F.M := F.sigmaCompact

variable {kappa : ℝ}

omit [I.Boundaryless] in
theorem KLim.metric_zero_le (hK : KLim kappa F) {s : ℝ} (hs : s ≤ 0)
    (x : F.M) (v : TangentSpace I x) :
    (F.S.base.metric 0).inner x v v ≤ (F.S.base.metric s).inner x v v := by
  have hRic : ∀ q ∈ Set.Ioo s 0, ∀ y : F.M, ∀ w : TangentSpace I y,
      0 ≤ F.S.ricciAt q y (vec2 w w) := by
    intro q hq y w
    have hqmem : q ∈ D.carrier := by
      simpa only [hK.carrier_eq, Set.mem_Iic] using hq.2.le
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (F.S.base.metric q) y).mpr
    intro n c a b
    simpa [SolutionFamily.rm04, metricRm04StandardAt_apply, vec4] using
      hK.nonnegativeCurvatureOperator q hqmem y n c a b
  have hanti := metric_inner_antitoneOn_of_ricci_nonnegative_interior F.S F.isSolution
    (a := s) (b := 0)
    (fun q hq => by simpa only [hK.carrier_eq, Set.mem_Iic] using hq.2)
    (fun q hq => by simpa only [hK.regular_eq, Set.mem_Iio] using hq.2)
    hRic x v
  exact hanti ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs

omit [I.Boundaryless] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem klimSelectedFlow_edist_comm
    (g : SmoothRiemannianMetric I F.M) (y z : F.M) :
    riemannianEDistOf (I := I) g y z = riemannianEDistOf (I := I) g z y := by
  let _ : RiemannianBundle (fun q : F.M => TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist I y z = Manifold.riemannianEDist I z y
  exact Manifold.riemannianEDist_comm (I := I) (x := y) (y := z)

omit [I.Boundaryless] in
theorem eventually_terminalCurvatureNormalizedFlowSeq_klim_three_rmNormSq_bound
    (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 3)
    (x : ℕ → F.M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hlocal : ∀ i z,
      (riemannianEDistOf (I := I) (F.S.base.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hexpand : Tendsto (fun i => r i * Real.sqrt (F.S.scalar 0 (x i))) atTop atTop)
    {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ i in atTop, ∀ s ≤ (0 : ℝ), ∀ z : F.M,
      @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
          (((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)).obj i).metric
          (x i) z ≤ ENNReal.ofReal A →
        ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).rmNormSq (I := I) s z ≤
          48 := by
  filter_upwards [hexpand.eventually_gt_atTop A] with i hi
  intro s hs z hz
  let g : @SmoothRiemannianMetric E _ _ H _ I F.M F.topology F.charted F.smooth :=
    scaleMetric (F.S.scalar 0 (x i)) (hQ i)
      (F.S.base.metric (parabolicTime 0 (F.S.scalar 0 (x i)) 0))
  have hdist : (riemannianEDistOf (I := I) g z (x i)).toReal <
      r i * Real.sqrt (F.S.scalar 0 (x i)) := by
    exact (congrArg ENNReal.toReal (klimSelectedFlow_edist_comm F g z (x i))).trans_lt
      ((ENNReal.toReal_le_of_le_ofReal hA hz).trans_lt hi)
  exact terminalCurvatureNormalizedFlowSeq_klim_three_rmNormSq_bound
    F hK hdim x hQ i (r i) (hlocal i) hs z hdist

theorem exists_terminalCurvatureNormalizedFlowSeq_klim_three_ancient_limit
    (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 3)
    (x : ℕ → F.M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hlocal : ∀ i z,
      (riemannianEDistOf (I := I) (F.S.base.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hexpand : Tendsto (fun i => r i * Real.sqrt (F.S.scalar 0 (x i))) atTop atTop)
    (hlarge : ∀ i, 1 / 4 < r i * Real.sqrt (F.S.scalar 0 (x i))) :
    let Y := terminalCurvatureNormalizedFlowSeq F hK x hQ
    ∃ (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I) Y (L.atTime (I := I) 0) phi,
        (let _ : TopologicalSpace L.M := L.topology
         ConnectedSpace L.M) ∧
        (∀ t ≤ (0 : ℝ), MetricComplete (I := I) (L.atTime (I := I) t)) ∧
        ∀ t ≤ (0 : ℝ),
          ∃ C : MetricConvergenceData (I := I)
              (Phi.atTime (X := Y) (L := L) (phi := phi) t),
            (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData
              (I := I) (Phi.atTime (X := Y) (L := L) (phi := phi) t) k) ∧
            (∀ k,
              let D := C.domain k
              let _ : TopologicalSpace
                (MetricSourceDomain (I := I)
                  (Phi.atTime (X := Y) (L := L) (phi := phi) t) k) := D.topology
              let _ : ChartedSpace H
                (MetricSourceDomain (I := I)
                  (Phi.atTime (X := Y) (L := L) (phi := phi) t) k) := D.charted
              let _ : IsManifold I ∞
                (MetricSourceDomain (I := I)
                  (Phi.atTime (X := Y) (L := L) (phi := phi) t) k) := D.smooth
              D.referenceMetric = D.limitMetric) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let Y := terminalCurvatureNormalizedFlowSeq F hK x hQ
  have hterms (i : ℕ) : KLim kappa (Y.term i) :=
    KLim.curvatureNormalizedFlow F hK
      0 (F.S.scalar 0 (x i)) (hQ i)
      (by simpa only [hK.carrier_eq, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0))
      (x i) rfl
  let hinj : FlowScaleInjectivityBound (I := I) Y :=
    terminalCurvatureNormalizedFlowSeq_klim_three_baseInjBound F hK hdim
      x r hQ hlocal hlarge
  have hlocalInput : ∀ A : ℝ, 0 < A → ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (Y.term i).M := (Y.term i).topology
        let _ : ChartedSpace H (Y.term i).M := (Y.term i).charted
        let _ : IsManifold I ∞ (Y.term i).M := (Y.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ z : (Y.term i).M,
          riemannianEDistOf (I := I) ((Y.term i).S.base.metric 0)
              (Y.term i).basepoint z ≤ ENNReal.ofReal A →
            (Y.term i).rmNormSq (I := I) t z ≤ K := by
    intro A hA T _hT
    refine ⟨48, by norm_num, ?_⟩
    filter_upwards [eventually_terminalCurvatureNormalizedFlowSeq_klim_three_rmNormSq_bound
      F hK hdim x r hQ hlocal hexpand hA.le] with i hi
    intro t ht z hz
    change F.M at z
    exact hi t ht.2 z hz
  have hlowerInput : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (Y.term i).M := (Y.term i).topology
        let _ : ChartedSpace H (Y.term i).M := (Y.term i).charted
        let _ : IsManifold I ∞ (Y.term i).M := (Y.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ z : (Y.term i).M, ∀ v : TangentSpace I z,
          c * ((Y.term i).S.base.metric 0).inner z v v ≤
            ((Y.term i).S.base.metric t).inner z v v := by
    intro T _hT
    refine ⟨1, zero_lt_one, Filter.Eventually.of_forall ?_⟩
    intro i
    dsimp only
    intro t ht z v
    have horder := KLim.metric_zero_le (Y.term i) (hterms i) ht.2 z v
    simpa only [one_mul] using horder
  obtain ⟨L, phi, hphi, Phi, hconnected, hcomplete, hconvergence⟩ :=
    exists_local_ancient_flow_compactness Y rfl
      (terminalCurvatureNormalizedFlowSeq_complete F hK x hQ)
      (terminalCurvatureNormalizedFlowSeq_connected F hK x hQ)
      hinj hlocalInput hlowerInput
  refine ⟨L, phi, hphi, Phi, hconnected, ?_, ?_⟩
  · intro t ht
    exact hcomplete t (by change t ∈ ancientTimeInterval.carrier; simpa using ht)
  · intro t ht
    exact hconvergence t (by change t ∈ ancientTimeInterval.carrier; simpa using ht)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/KLimSelectedFlowCompactness.lean ======
