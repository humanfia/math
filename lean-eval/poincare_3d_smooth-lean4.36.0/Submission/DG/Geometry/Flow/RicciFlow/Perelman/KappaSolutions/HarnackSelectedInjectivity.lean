-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/HarnackLocalGeometry.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/HarnackSelectedInjectivity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.HarnackPointSelection
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessBallCapture
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Foundations.NoncollapseInjectivity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalCGTInjectivity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CGTInjectivityRadius

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/HarnackLocalGeometry.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance harnackLocalTopology : TopologicalSpace F.M := F.topology
local instance harnackLocalCharted : ChartedSpace H F.M := F.charted
local instance harnackLocalSmooth : IsManifold I ∞ F.M := F.smooth
local instance harnackLocalC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance harnackLocalSigmaCompact : SigmaCompactSpace F.M := F.sigmaCompact
local instance harnackLocalT2 : T2Space F.M := F.t2
local instance harnackLocalTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle

variable {kappa : ℝ}

namespace KLim

variable {F}

theorem metric_inner_le (hK : KLim kappa F) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0)
    (x : F.M) (v : TangentSpace I x) :
    (F.S.base.metric t).inner x v v ≤ (F.S.base.metric s).inner x v v := by
  have hRic : ∀ q ∈ Set.Ioo s t, ∀ y : F.M, ∀ w : TangentSpace I y,
      0 ≤ F.S.ricciAt q y (vec2 w w) := by
    intro q hq y w
    have hqmem : q ∈ D.carrier := by
      simpa only [hK.carrier_eq, Set.mem_Iic] using hq.2.le.trans ht
    change 0 ≤ metricRicciAt (I := I) (M := F.M) (F.S.base.metric q) y (vec2 w w)
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (I := I) (M := F.M)
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (I := I) (F.S.base.metric q) y).mpr
    intro n c a b
    simpa only [SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hK.nonnegativeCurvatureOperator q hqmem y n c a b
  have hanti := metric_inner_antitoneOn_of_ricci_nonnegative_interior F.S F.isSolution
    (a := s) (b := t)
    (fun q hq => by simpa only [hK.carrier_eq, Set.mem_Iic] using hq.2.trans ht)
    (fun q hq => by simpa only [hK.regular_eq, Set.mem_Iio] using hq.2.trans_le ht)
    hRic x v
  exact hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst

theorem edist_le (hK : KLim kappa F) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 0)
    (x y : F.M) :
    riemannianEDistOf (I := I) (F.S.base.metric t) x y ≤
      riemannianEDistOf (I := I) (F.S.base.metric s) x y :=
  edistOf_mono (F.S.base.metric t) (F.S.base.metric s)
    (hK.metric_inner_le hst ht) x y

end KLim

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem harnackLocal_edist_comm (g : SmoothRiemannianMetric I F.M) (x y : F.M) :
    riemannianEDistOf (I := I) g x y = riemannianEDistOf (I := I) g y x := by
  let _ : RiemannianBundle (fun q : F.M => TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist I x y = Manifold.riemannianEDist I y x
  exact Manifold.riemannianEDist_comm (I := I) (x := x) (y := y)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem harnackLocal_edist_triangle
    (g : SmoothRiemannianMetric I F.M) (x y z : F.M) :
    riemannianEDistOf (I := I) g x z ≤
      riemannianEDistOf (I := I) g x y + riemannianEDistOf (I := I) g y z := by
  let _ : RiemannianBundle (fun q : F.M => TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist I x z ≤
    Manifold.riemannianEDist I x y + Manifold.riemannianEDist I y z
  exact Manifold.riemannianEDist_triangle (I := I) (x := x) (y := y) (z := z)


theorem terminalCurvatureNormalizedFlowSeq_edist_zero_le (hK : KLim kappa F)
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) (i : ℕ)
    {s : ℝ} (hs : s ≤ 0) (y z : F.M) :
    @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric 0) y z ≤
    @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric s) y z := by
  change @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
    ((curvatureNormalizedSolution F.S 0 (F.S.scalar 0 (x i)) (hQ i) _).base.metric 0) y z ≤
    @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
    ((curvatureNormalizedSolution F.S 0 (F.S.scalar 0 (x i)) (hQ i) _).base.metric s) y z
  rw [curvatureNormalizedSolution_edist, curvatureNormalizedSolution_edist, parabolicTime_zero]
  exact mul_le_mul_right
    (hK.edist_le (parabolicTime_nonpos le_rfl (hQ i) hs) le_rfl y z) _

theorem terminalCurvatureNormalizedFlowSeq_ball_subset (hK : KLim kappa F)
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) (i : ℕ)
    {s : ℝ} (hs : s ≤ 0) (p : F.M) (R : ℝ) :
    {z : F.M | @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric s) p z <
        ENNReal.ofReal R} ⊆
    {z : F.M | @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric 0) p z <
        ENNReal.ofReal R} := by
  intro z hz
  exact (terminalCurvatureNormalizedFlowSeq_edist_zero_le F hK x hQ i hs p z).trans_lt hz

theorem terminalCurvatureNormalizedFlowSeq_buffered_ball_subset (hK : KLim kappa F)
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) (i : ℕ)
    {a A rho : ℝ} (ha : a ≤ 0) (hA : 0 ≤ A) (hrho : 0 ≤ rho) (y z : F.M)
    (hy : @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric 0)
      (x i) y ≤ ENNReal.ofReal A)
    (hz : @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric a)
      y z ≤ ENNReal.ofReal rho) :
    @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric 0)
      (x i) z ≤ ENNReal.ofReal (A + rho) := by
  have hz0 := (terminalCurvatureNormalizedFlowSeq_edist_zero_le
    F hK x hQ i ha y z).trans hz
  calc
    @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric 0)
        (x i) z ≤
      @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric 0)
        (x i) y + @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric 0) y z :=
      harnackLocal_edist_triangle F _ (x i) y z
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal rho := add_le_add hy hz0
    _ = ENNReal.ofReal (A + rho) := (ENNReal.ofReal_add hA hrho).symm

theorem terminalCurvatureNormalizedFlowSeq_buffered_rmNormSq_bound (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2)
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) (i : ℕ) (r : ℝ)
    (hlocal : ∀ z : F.M,
      (riemannianEDistOf (I := I) (F.S.base.metric 0) z (x i)).toReal < r →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    {a s A rho : ℝ} (ha : a ≤ 0) (hs : s ≤ 0) (hA : 0 ≤ A) (hrho : 0 ≤ rho)
    (hmargin : A + rho < r * Real.sqrt (F.S.scalar 0 (x i))) (y z : F.M)
    (hy : @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric 0)
      (x i) y ≤ ENNReal.ofReal A)
    (hz : @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric a)
      y z ≤ ENNReal.ofReal rho) :
    ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).rmNormSq (I := I) s z ≤ 16 := by
  have hz0 := terminalCurvatureNormalizedFlowSeq_buffered_ball_subset
    F hK x hQ i ha hA hrho y z hy hz
  have hzlt := hz0.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    (lt_of_le_of_lt (add_nonneg hA hrho) hmargin)).mpr hmargin)
  have hzreal : (@riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric 0)
      z (x i)).toReal < r * Real.sqrt (F.S.scalar 0 (x i)) := by
    let g : SmoothRiemannianMetric I F.M :=
      scaleMetric (F.S.scalar 0 (x i)) (hQ i)
        (F.S.base.metric (parabolicTime 0 (F.S.scalar 0 (x i)) 0))
    change (riemannianEDistOf (I := I) g z (x i)).toReal <
      r * Real.sqrt (F.S.scalar 0 (x i))
    change riemannianEDistOf (I := I) g (x i) z <
      ENNReal.ofReal (r * Real.sqrt (F.S.scalar 0 (x i))) at hzlt
    exact (congrArg ENNReal.toReal (harnackLocal_edist_comm F g z (x i))).trans_lt
      (ENNReal.toReal_lt_of_lt_ofReal hzlt)
  exact terminalCurvatureNormalizedFlowSeq_rmNormSq_bound
    F hK hdim x hQ i r hlocal hs z hzreal

theorem terminalCurvatureNormalizedFlowSeq_scalar_unbounded (hK : KLim kappa F)
    (hunbounded : ¬ BddAbove (Set.range (F.S.scalar 0)))
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) (i : ℕ) :
    ¬ BddAbove (Set.range
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.scalar 0)) := by
  rintro ⟨C, hC⟩
  apply hunbounded
  refine ⟨F.S.scalar 0 (x i) * C, ?_⟩
  rintro b ⟨z, rfl⟩
  have hz : ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.scalar 0 z ≤ C :=
    hC (Set.mem_range_self z)
  rw [terminalCurvatureNormalizedFlowSeq_scalar, zero_div] at hz
  have hmul := mul_le_mul_of_nonneg_left hz (hQ i).le
  simpa only [← mul_assoc, mul_inv_cancel₀ (hQ i).ne', one_mul] using hmul

theorem terminalCurvatureNormalizedFlowSeq_not_boundedGeometry (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2)
    (hunbounded : ¬ BddAbove (Set.range (F.S.scalar 0)))
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) :
    ¬ Nonempty (SeqBoundedGeometry (I := I)
      ((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I))) := by
  rintro ⟨hgeom⟩
  apply terminalCurvatureNormalizedFlowSeq_scalar_unbounded F hK hunbounded x hQ 0
  refine ⟨hgeom.C 0, ?_⟩
  rintro b ⟨z, rfl⟩
  change F.M at z
  have hz := hgeom.bound 0 0 z
  let g : SmoothRiemannianMetric I F.M :=
    scaleMetric (F.S.scalar 0 (x 0)) (hQ 0)
      (F.S.base.metric (parabolicTime 0 (F.S.scalar 0 (x 0)) 0))
  change curvDerivNorm (I := I) 0 g z ≤ hgeom.C 0 at hz
  change Real.sqrt (DifferentialGeometry.Tensor0SBundle.normSq0S (I := I)
    g z 4 (metricRm04 (I := I) g z)) ≤ hgeom.C 0 at hz
  rw [metricRm04_apply, metricRm_normSq_eq_scalar_sq_of_finrank_two
    (I := I) (M := F.M) _ hdim,
    Real.sqrt_sq_eq_abs] at hz
  change metricScalarAt (I := I) g z ≤ hgeom.C 0
  exact (le_abs_self _).trans hz

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

theorem terminalCurvatureNormalizedFlowSeq_closedBall_isCompact (hK : KLim kappa F)
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) (i : ℕ)
    {s : ℝ} (hs : s ≤ 0) (p : F.M) (R : ℝ) :
    IsCompact {z : F.M | @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
      (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric s) p z ≤
        ENNReal.ofReal R} := by
  let g : SmoothRiemannianMetric I F.M :=
    scaleMetric (F.S.scalar 0 (x i)) (hQ i)
      (F.S.base.metric (parabolicTime 0 (F.S.scalar 0 (x i)) s))
  have hcomplete : RiemannianMetricComplete (I := I) g :=
    ⟨(terminalCurvatureNormalizedFlowSeq_complete F hK x hQ).complete_on i s hs⟩
  exact hcomplete.closedEBall_isCompact p R


def terminalHalfScaleVolData (hK : KLim kappa F)
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) :
    FlowNoncollapsingScale (I := I) (terminalCurvatureNormalizedFlowSeq F hK x hQ) where
  zero_mem := by change (0 : ℝ) ≤ 0; exact le_rfl
  kappa := kappa
  kappa_pos := hK.kappa_pos
  radius := 1 / 2
  radius_pos := by norm_num

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem terminalHalfScaleVolData_curvature (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2)
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) (i : ℕ) (r : ℝ)
    (hlocal : ∀ z : F.M,
      (riemannianEDistOf (I := I) (F.S.base.metric 0) z (x i)).toReal < r →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hlarge : 1 / 2 < r * Real.sqrt (F.S.scalar 0 (x i))) :
    (PointedFlowData.baseFlowBall (I := I)
      ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i)
      (terminalHalfScaleVolData F hK x hQ).zero_mem (1 / 2) (by norm_num)).IsRmControlled := by
  constructor
  · intro s hs
    exact hs.2
  · intro s hs z hz
    change F.M at z
    have hz0 : @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric 0)
        (x i) z < ENNReal.ofReal (1 / 2) :=
      (terminalCurvatureNormalizedFlowSeq_edist_zero_le F hK x hQ i hs.2 (x i) z).trans_lt hz
    have hzreal : (@riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric 0)
        z (x i)).toReal < r * Real.sqrt (F.S.scalar 0 (x i)) := by
      let g : SmoothRiemannianMetric I F.M :=
        scaleMetric (F.S.scalar 0 (x i)) (hQ i)
          (F.S.base.metric (parabolicTime 0 (F.S.scalar 0 (x i)) 0))
      change (riemannianEDistOf (I := I) g z (x i)).toReal <
        r * Real.sqrt (F.S.scalar 0 (x i))
      change riemannianEDistOf (I := I) g (x i) z < ENNReal.ofReal (1 / 2) at hz0
      exact (congrArg ENNReal.toReal (harnackLocal_edist_comm F g z (x i))).trans_lt
        ((ENNReal.toReal_lt_of_lt_ofReal hz0).trans hlarge)
    have hRm := terminalCurvatureNormalizedFlowSeq_rmNormSq_bound
      F hK hdim x hQ i r hlocal hs.2 z hzreal
    change (1 / 2 : ℝ) ^ 4 *
      ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).rmNormSq (I := I) s z ≤ 1
    nlinarith

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem terminalHalfScaleVolData_bound (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2)
    (x : ℕ → F.M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hlocal : ∀ i z,
      (riemannianEDistOf (I := I) (F.S.base.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hlarge : ∀ i, 1 / 2 < r i * Real.sqrt (F.S.scalar 0 (x i))) :
    IsFlowNoncollapsingScaleBound (I := I) (terminalHalfScaleVolData F hK x hQ) := by
  constructor
  · intro i
    exact terminalHalfScaleVolData_curvature F hK hdim x hQ i (r i) (hlocal i) (hlarge i)
  · intro i
    apply terminalCurvatureNormalizedFlowSeq_noncollapsed F hK x hQ i
    exact FlowMetricBall.isSpatiallyRmControlled_of_isRmControlled _
      (terminalHalfScaleVolData_curvature F hK hdim x hQ i (r i) (hlocal i) (hlarge i))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_terminalHalfScaleVolData_bound_tail (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2)
    (x : ℕ → F.M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hlocal : ∀ i z,
      (riemannianEDistOf (I := I) (F.S.base.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hexpand : Tendsto (fun i => r i * Real.sqrt (F.S.scalar 0 (x i))) atTop atTop) :
    ∃ N : ℕ, IsFlowNoncollapsingScaleBound (I := I)
      (terminalHalfScaleVolData F hK (fun i => x (N + i)) (fun i => hQ (N + i))) := by
  have hevent : ∀ᶠ i in atTop, 1 / 2 < r i * Real.sqrt (F.S.scalar 0 (x i)) :=
    hexpand.eventually (eventually_gt_atTop (1 / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨N, terminalHalfScaleVolData_bound F hK hdim (fun i => x (N + i))
    (fun i => r (N + i)) (fun i => hQ (N + i)) (fun i => hlocal (N + i)) ?_⟩
  intro i
  exact hN (N + i) (Nat.le_add_right N i)

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/HarnackLocalGeometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/HarnackSelectedInjectivity.lean ======
section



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
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance selectedInjMeasurableE : MeasurableSpace E := borel E
private local instance selectedInjBorelE : BorelSpace E := ⟨rfl⟩

variable [NeZero (Module.finrank ℝ E)]

variable [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance selectedInjTopology : TopologicalSpace F.M := F.topology
local instance selectedInjCharted : ChartedSpace H F.M := F.charted
local instance selectedInjSmooth : IsManifold I ∞ F.M := F.smooth
local instance selectedInjC1 : IsManifold I 1 F.M :=
  IsManifold.of_le (I := I) (M := F.M) (n := ∞) (by decide)
local instance selectedInjSigmaCompact : SigmaCompactSpace F.M := F.sigmaCompact
local instance selectedInjT2 : T2Space F.M := F.t2
local instance selectedInjTangentT2 : T2Space (TangentBundle I F.M) := F.t2TangentBundle

variable {kappa : ℝ}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem selectedInj_edist_comm (g : SmoothRiemannianMetric I F.M) (y z : F.M) :
    riemannianEDistOf (I := I) g y z = riemannianEDistOf (I := I) g z y := by
  let _ : RiemannianBundle (fun q : F.M => TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  change Manifold.riemannianEDist I y z = Manifold.riemannianEDist I z y
  exact Manifold.riemannianEDist_comm (I := I) (x := y) (y := z)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem terminalCurvatureNormalizedFlowSeq_smallBall_volume (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2)
    (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)) (i : ℕ) (r : ℝ)
    (hlocal : ∀ z : F.M,
      (riemannianEDistOf (I := I) (F.S.base.metric 0) z (x i)).toReal < r →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hlarge : 1 / 2 < r * Real.sqrt (F.S.scalar 0 (x i)))
    {s : ℝ} (hs : 0 < s) (hsHalf : s ≤ 1 / 2) :
    ENNReal.ofReal kappa * ENNReal.ofReal s ^ Module.finrank ℝ E ≤
      @riemannianVolumeMeasure E _ _ _ H _ I F.M F.topology F.charted F.smooth
        F.t2 F.sigmaCompact
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric 0)
        {z : F.M | @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
          (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric 0)
          (x i) z < ENNReal.ofReal s} := by
  let g : SmoothRiemannianMetric I F.M :=
    scaleMetric (F.S.scalar 0 (x i)) (hQ i)
      (F.S.base.metric (parabolicTime 0 (F.S.scalar 0 (x i)) 0))
  let B := PointedFlowData.baseFlowBall (I := I)
    ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i)
    (by change (0 : ℝ) ≤ 0; exact le_rfl) s hs
  have hcontrol : B.IsSpatiallyRmControlled := by
    intro z hz
    change F.M at z
    have hz0 : @riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).S.base.metric 0)
        (x i) z < ENNReal.ofReal s := hz
    have hzreal : (@riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)).obj i).metric
        z (x i)).toReal < r * Real.sqrt (F.S.scalar 0 (x i)) := by
      change (riemannianEDistOf (I := I) g z (x i)).toReal <
        r * Real.sqrt (F.S.scalar 0 (x i))
      change riemannianEDistOf (I := I) g (x i) z < ENNReal.ofReal s at hz0
      exact (congrArg ENNReal.toReal (selectedInj_edist_comm F g z (x i))).trans_lt
        (((ENNReal.toReal_lt_of_lt_ofReal hz0).trans_le hsHalf).trans hlarge)
    have hRm := terminalCurvatureNormalizedFlowSeq_rmNormSq_bound
      F hK hdim x hQ i r hlocal (s := 0) le_rfl z hzreal
    have hpow : s ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ hs.le hsHalf 4
    have hmul := mul_le_mul_of_nonneg_left hRm (pow_nonneg hs.le 4)
    change s ^ 4 *
      ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i).rmNormSq (I := I) 0 z ≤ 1
    nlinarith
  have hnc := terminalCurvatureNormalizedFlowSeq_noncollapsed F hK x hQ i
    (⟨0, by change (0 : ℝ) ≤ 0; exact le_rfl⟩) B hcontrol
  exact hnc.2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
def terminalCurvatureNormalizedFlowSeq_baseInjBound (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2)
    (x : ℕ → F.M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hlocal : ∀ i z,
      (riemannianEDistOf (I := I) (F.S.base.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hlarge : ∀ i, 1 / 2 < r i * Real.sqrt (F.S.scalar 0 (x i))) :
    FlowScaleInjectivityBound (I := I) (terminalCurvatureNormalizedFlowSeq F hK x hQ) := by
  classical
  let hscale := exists_uniform_local_jacobi_scale
    (Module.finrank ℝ E) (R := (1 / 2 : ℝ)) (K := 4) (by norm_num) (by norm_num)
  let rJ : ℝ := hscale.choose
  have hrJ : 0 < rJ := hscale.choose_spec.1
  have hrJHalf : rJ ≤ 1 / 2 := hscale.choose_spec.2.1
  have herror := hscale.choose_spec.2.2
  let R : ℝ := min rJ (Real.pi / Real.sqrt 4)
  have hR : 0 < R := lt_min hrJ (div_pos Real.pi_pos (by positivity))
  have hRj : R ≤ rJ := min_le_left _ _
  have hRHalf : R ≤ 1 / 2 := hRj.trans hrJHalf
  have hRpi : R ≤ Real.pi / Real.sqrt 4 := min_le_right _ _
  have hs : 0 < R / 8 := by positivity
  have hsHalf : R / 8 ≤ 1 / 2 := by linarith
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
  let g : SmoothRiemannianMetric I F.M :=
    scaleMetric (F.S.scalar 0 (x i)) (hQ i)
      (F.S.base.metric (parabolicTime 0 (F.S.scalar 0 (x i)) 0))
  have hRm : ∀ y : (Y.obj i).M,
      riemannianEDist I (Y.obj i).basepoint y < ENNReal.ofReal (1 / 2) →
      Real.sqrt (Tensor0SBundle.normSq0S (I := I) (Y.obj i).metric y 4
        (metricRm04At (I := I) (Y.obj i).metric y)) ≤ 4 := by
    intro y hy
    have hyOf : @riemannianEDistOf E _ _ H _ I (Y.obj i).M
        (Y.obj i).topology (Y.obj i).charted (Y.obj i).smooth
        (Y.obj i).metric (Y.obj i).basepoint y <
        ENNReal.ofReal (1 / 2) := by
      rw [riemannianEDistOf_eq_riemannianEDist (I := I) (Y.obj i).metric hEnorm]
      exact hy
    change F.M at y
    change riemannianEDistOf (I := I) g (x i) y < ENNReal.ofReal (1 / 2) at hyOf
    have hyreal : (@riemannianEDistOf E _ _ H _ I F.M F.topology F.charted F.smooth
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)).obj i).metric
        y (x i)).toReal <
        r i * Real.sqrt (F.S.scalar 0 (x i)) := by
      change (riemannianEDistOf (I := I) g y (x i)).toReal <
        r i * Real.sqrt (F.S.scalar 0 (x i))
      exact (congrArg ENNReal.toReal (selectedInj_edist_comm F g y (x i))).trans_lt
        ((ENNReal.toReal_lt_of_lt_ofReal hyOf).trans (hlarge i))
    have hsq := terminalCurvatureNormalizedFlowSeq_rmNormSq_bound
      F hK hdim x hQ i (r i) (hlocal i) (s := 0) le_rfl y hyreal
    change Tensor0SBundle.normSq0S (I := I) g y 4
      (metricRm04 (I := I) g y) ≤ 16 at hsq
    rw [metricRm04_apply] at hsq
    change Real.sqrt (Tensor0SBundle.normSq0S (I := I) g y 4
      (metricRm04At (I := I) g y)) ≤ 4
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    have hfour : (4 : ℝ) ^ 2 = 16 := by norm_num
    rw [hfour]
    exact hsq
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
      have hraw := hnonneg y m c a b
      change 0 ≤ ∑ j, ∑ k, c j * c k *
        (metricRm04 (I := I) g y) (vec4 (a j) (b j) (b k) (a k)) at hraw
      simpa only [metricRm04StandardAt_apply, metricRm04_apply] using hraw
    have h := metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (I := I) g y hcone v
    change (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (0 : ℝ) ^ 2)) *
      g.inner y v v ≤ ricciTensor (I := I) g y v v
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, neg_zero, zero_mul,
      metricRicciAt_apply_eq_ricciTensor] using h
  have hvolOf := terminalCurvatureNormalizedFlowSeq_smallBall_volume
    F hK hdim x hQ i (r i) (hlocal i) (hlarge i) hs hsHalf
  have hvol : ENNReal.ofReal kappa * ENNReal.ofReal (R / 8) ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure (I := I) (M := (Y.obj i).M) (Y.obj i).metric
        {y : (Y.obj i).M | riemannianEDist I (Y.obj i).basepoint y <
          ENNReal.ofReal (R / 8)} := by
    change ENNReal.ofReal kappa * ENNReal.ofReal (R / 8) ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure (I := I) (M := (Y.obj i).M) (Y.obj i).metric
        {y : (Y.obj i).M | riemannianEDistOf (I := I) (Y.obj i).metric
          (Y.obj i).basepoint y < ENNReal.ofReal (R / 8)} at hvolOf
    simpa only [riemannianEDistOf_eq_riemannianEDist (I := I) (Y.obj i).metric hEnorm]
      using hvolOf
  have hcgt := intrInj_ge_vol_of_ball (I := I) (Y.obj i).metric hEnorm
    (Y.obj i).basepoint (K := 4) (ρ := (1 / 2 : ℝ)) (R := R)
    (by norm_num) hR hRHalf hRpi hRm
    (fun a ha haR => herror a ha (haR.trans hRj))
    (r₀ := R / 8) (s := R / 8) hs hs (by linarith) (by linarith)
    (q := 0) (by norm_num) hRic hvol
  have hhalf : R / 8 / 2 = R / 16 := by ring
  have hadd : R / 8 + R / 8 = R / 4 := by ring
  rw [hhalf, hadd] at hcgt
  have hinj := (selectedCGTInjRadius_le_quotient (E := E) hK.kappa_pos.le hR).trans hcgt
  simpa only [Y, PointedRiemannianManifold.intrinsicInjRadius] using hinj

theorem exists_terminalCurvatureNormalizedFlowSeq_baseInjBound_tail (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2)
    (x : ℕ → F.M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hlocal : ∀ i z,
      (riemannianEDistOf (I := I) (F.S.base.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i))
    (hexpand : Tendsto (fun i => r i * Real.sqrt (F.S.scalar 0 (x i))) atTop atTop) :
    ∃ N : ℕ, Nonempty (FlowScaleInjectivityBound (I := I)
      (terminalCurvatureNormalizedFlowSeq F hK (fun i => x (N + i))
        (fun i => hQ (N + i)))) := by
  have hevent : ∀ᶠ i in atTop, 1 / 2 < r i * Real.sqrt (F.S.scalar 0 (x i)) :=
    hexpand.eventually (eventually_gt_atTop (1 / 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨N, ⟨terminalCurvatureNormalizedFlowSeq_baseInjBound F hK hdim
    (fun i => x (N + i)) (fun i => r (N + i)) (fun i => hQ (N + i))
    (fun i => hlocal (N + i)) ?_⟩⟩
  intro i
  exact hN (N + i) (Nat.le_add_right N i)

theorem exists_harnack_terminal_blowup_with_baseInjBound (hK : KLim kappa F)
    (hdim : Module.finrank ℝ E = 2)
    (hunbounded : ¬ BddAbove (Set.range (F.S.scalar 0))) (p : F.M) :
    ∃ (x : ℕ → F.M) (r : ℕ → ℝ) (hQ : ∀ i, 0 < F.S.scalar 0 (x i)),
      (∀ i, 0 < r i ∧ r i ≤ 1 / 2) ∧
      Tendsto (fun i => F.S.scalar 0 (x i)) atTop atTop ∧
      Tendsto (fun i => r i * Real.sqrt (F.S.scalar 0 (x i))) atTop atTop ∧
      Tendsto (fun i => (riemannianEDistOf (I := I) (F.S.base.metric 0) p (x i)).toReal)
        atTop atTop ∧
      Tendsto (fun i => Real.sqrt (F.S.scalar 0 (x i)) *
        (riemannianEDistOf (I := I) (F.S.base.metric 0) p (x i)).toReal) atTop atTop ∧
      (∀ i z, (riemannianEDistOf (I := I) (F.S.base.metric 0) z (x i)).toReal < r i →
        F.S.scalar 0 z ≤ 4 * F.S.scalar 0 (x i)) ∧
      Nonempty (FlowScaleInjectivityBound (I := I) (terminalCurvatureNormalizedFlowSeq F hK x hQ)) ∧
      (∀ i, PointedFlowScalarAtBase (I := I)
        ((terminalCurvatureNormalizedFlowSeq F hK x hQ).term i) 1) := by
  obtain ⟨x, r, hQ, hr, hQescape, _hQr, hexpand, hdist, hscaledDist,
    _hratio, hlocal, _hbackward, _hclosed⟩ :=
    exists_harnack_terminal_blowup_sequence F hK hunbounded p
  obtain ⟨N, hInj⟩ := exists_terminalCurvatureNormalizedFlowSeq_baseInjBound_tail
    F hK hdim x r hQ hlocal hexpand
  have hshift : Tendsto (fun i : ℕ => N + i) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat N
  refine ⟨(fun i => x (N + i)), (fun i => r (N + i)), (fun i => hQ (N + i)),
    (fun i => hr (N + i)), ?_, ?_, ?_, ?_, (fun i => hlocal (N + i)), hInj, ?_⟩
  · simpa only [Function.comp_def] using hQescape.comp hshift
  · simpa only [Function.comp_def] using hexpand.comp hshift
  · simpa only [Function.comp_def] using hdist.comp hshift
  · simpa only [Function.comp_def] using hscaledDist.comp hshift
  · intro i
    exact terminalCurvatureNormalizedFlowSeq_scalar_base F hK
      (fun j => x (N + j)) (fun j => hQ (N + j)) i

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/HarnackSelectedInjectivity.lean ======
