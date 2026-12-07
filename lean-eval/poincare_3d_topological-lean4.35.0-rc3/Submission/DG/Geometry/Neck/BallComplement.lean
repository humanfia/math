-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Exponential/Intrinsic/Framed/BallImage.lean, DifferentialGeometry/Topology/Manifold/BallComplement.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/BackwardInjectivity.lean, DifferentialGeometry/Geometry/Neck/BallComplement.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Exponential.Intrinsic.Framed.BallChart
import Submission.DG.Topology.PuncturedConnected
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.EntropyBounds
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Bounds.InjectivityRadius
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalConjugateRadius

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Exponential/Intrinsic/Framed/BallImage.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Set Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

omit [CompleteSpace E] [ConnectedSpace M] in
theorem intrinsicFramedExp_image_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (p : M) {r : ℝ} :
    intrinsicFramedExp g hEnorm p '' Metric.ball (0 : E) r =
      Metric.eball p (ENNReal.ofReal r) := by
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact intrinsicFrame_mem_eball g hEnorm p (by simpa only [Metric.mem_ball, dist_zero_right] using hv)
  · intro hq
    have hq' : riemannianEDist I p q < ENNReal.ofReal r := by
      rw [← IsRiemannianManifold.out (I := I)]
      change edist q p < ENNReal.ofReal r at hq
      simpa only [PseudoEMetricSpace.edist_comm] using hq
    obtain ⟨v, hv, hvnorm⟩ := hopf_rinow_expMapIntrinsic_surjective_minimizing_of_ne_top
      g hEnorm p q (ne_of_lt (hq'.trans ENNReal.ofReal_lt_top))
    let w : E := (normalFrame (I := I) g p).symm v
    have hw : ‖w‖ = (riemannianEDist I p q).toReal := by
      rw [← normalFrame_sqrt (I := I) g p w]
      dsimp [w]
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact hvnorm
    refine ⟨w, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, hw]
      exact ENNReal.toReal_lt_of_lt_ofReal hq'
    · have h := intrinsicFrame_apply (I := I) g hEnorm p w
      have hn : normalFrame (I := I) g p w = v :=
        ContinuousLinearEquiv.apply_symm_apply _ _
      exact h.trans ((congrArg (expMapIntrinsic (I := I) g hEnorm p) hn).trans hv)

omit [CompleteSpace E] [ConnectedSpace M] in
theorem IntrinsicBallChart.image_ball
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (p : M)
    {r R : ℝ} (c : IntrinsicBallChart g hEnorm p R) (hrR : r ≤ R) :
    c.hom '' Metric.ball (0 : E) r = Metric.eball p (ENNReal.ofReal r) := by
  rw [← intrinsicFramedExp_image_ball g hEnorm p]
  exact image_congr (fun z hz => c.hom_eq (Metric.ball_subset_ball hrR hz))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/Intrinsic/Framed/BallImage.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BallComplement.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Topology

namespace DifferentialGeometry.Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace M] [T2Space M] [PreconnectedSpace M] [LocallyPathConnectedSpace M]

theorem isPathConnected_compl_image_ball_radius
    (e : OpenPartialHomeomorph E M) (hdim : 1 < Module.rank ℝ E)
    {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall 0 r ⊆ e.source) :
    IsPathConnected ((e '' Metric.ball 0 r)ᶜ : Set M) := by
  let scale : E ≃ₜ E := Homeomorph.smulOfNeZero r hr.ne'
  let f := scale.toOpenPartialHomeomorph.trans e
  have hfsource : Metric.closedBall (0 : E) 1 ⊆ f.source := by
    intro z hz
    refine ⟨mem_univ _, hball ?_⟩
    change r • z ∈ Metric.closedBall (0 : E) r
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    have hz' : ‖z‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz' hr.le
  have himage : f '' Metric.ball (0 : E) 1 = e '' Metric.ball (0 : E) r := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨r • z, ?_, rfl⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
      have hz' : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
      simpa only [mul_one] using mul_lt_mul_of_pos_left hz' hr
    · rintro ⟨z, hz, rfl⟩
      refine ⟨r⁻¹ • z, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        have hz' : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
        calc r⁻¹ * ‖z‖ < r⁻¹ * r := mul_lt_mul_of_pos_left hz' (inv_pos.mpr hr)
             _ = 1 := inv_mul_cancel₀ hr.ne'
      · change e (r • (r⁻¹ • z)) = e z
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [← himage]
  exact isPathConnected_compl_image_ball f hdim hfsource

end DifferentialGeometry.Topology

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BallComplement.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/BackwardInjectivity.lean ======
section


set_option autoImplicit false
noncomputable section
open Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.Integral.Measure

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_uniform_injectivity_of_metricNoncollapsed
    {kappa : ℝ} (hkappa : 0 < kappa) :
    ∃ iota : ℝ, 0 < iota ∧
      ∀ (P : PointedRiemannianManifold.{u, 0, 0} I3) (scales : Set ℝ),
        MetricComplete P → MetricNoncollapsed P kappa scales →
        ∀ (p : P.M) (r : ℝ), r ∈ scales → 0 < r →
          (∀ y ∈ riemannianBallOf P.metric p r,
            r ^ 4 * Tensor0SBundle.normSq0S P.metric y 4 (metricRm04At P.metric y) ≤ 1) →
          HasInjRadiusAt P p (iota * r) := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  obtain ⟨iota, hiota, hinj⟩ := local_metric_injectivity (I := I3) hkappa
  refine ⟨iota, hiota, ?_⟩
  intro P scales hcomplete hnc p r hrs hr hcurv
  have hvol := hnc p r hrs hr hcurv
  have hvol' : ENNReal.ofReal (kappa * r ^ Module.finrank ℝ ThreeSpace) ≤
      riemannianVolumeMeasure I3 P.M P.metric (riemannianBallOf P.metric p r) := by
    simpa only [show Module.finrank ℝ ThreeSpace = 3 by simp [ThreeSpace]] using hvol
  exact hasInjRadiusAt_of_expMap_injOn P p (mul_pos hiota hr)
    (hinj P.M P.metric ⟨hcomplete.complete⟩ p r hr hcurv hvol')

theorem exists_uniform_injectivity_of_metricNoncollapsed_curvature_bound
    {kappa K : ℝ} (hkappa : 0 < kappa) (hK : 0 ≤ K) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ P : PointedRiemannianManifold.{u, 0, 0} I3,
        MetricComplete P → MetricNoncollapsed P kappa (Ioc 0 1) →
        (∀ x : P.M, Tensor0SBundle.normSq0S P.metric x 4 (metricRm04At P.metric x) ≤ K) →
        ∀ p : P.M, HasInjRadiusAt P p eta := by
  obtain ⟨iota, hiota, hinj⟩ := exists_uniform_injectivity_of_metricNoncollapsed.{u} hkappa
  let r : ℝ := min 1 (1 / (K + 1))
  have hr : 0 < r := lt_min one_pos (one_div_pos.mpr (by linarith))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrK : r * (K + 1) ≤ 1 :=
    (le_div_iff₀ (by linarith : 0 < K + 1)).mp (min_le_right _ _)
  have hrpow : r ^ 4 ≤ r := by
    have hr2 : r ^ 2 ≤ r := by nlinarith
    have hr4 : (r ^ 2) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
    nlinarith [sq_nonneg r]
  have hscale : r ^ 4 * K ≤ 1 := by
    calc
      r ^ 4 * K ≤ r * K := mul_le_mul_of_nonneg_right hrpow hK
      _ ≤ r * (K + 1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
      _ ≤ 1 := hrK
  refine ⟨iota * r, mul_pos hiota hr, ?_⟩
  intro P hcomplete hnc hbound p
  exact hinj P (Ioc 0 1) hcomplete hnc p r ⟨hr, hr1⟩ hr (fun y _ =>
    (mul_le_mul_of_nonneg_left (hbound y) (pow_nonneg hr.le 4)).trans hscale)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/BackwardInjectivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/BallComplement.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_uniform_pathConnected_ball_complement_of_metricNoncollapsed
    {kappa K : ℝ} (hkappa : 0 < kappa) (hK : 0 ≤ K)
    (P : PointedRiemannianManifold.{u, 0, 0} I3)
    (hcomplete : MetricComplete P) (hconnected : ConnectedSpace P.M)
    (hnc : MetricNoncollapsed P kappa (Ioc 0 1))
    (hcurv : ∀ x : P.M, Tensor0SBundle.normSq0S P.metric x 4 (metricRm04At P.metric x) ≤ K) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : P.M,
      IsPathConnected (riemannianBallOf P.metric p r)ᶜ := by
  let _ : ConnectedSpace P.M := hconnected
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : IsManifold I3 1 P.M := IsManifold.of_le (n := ∞) (by decide)
  let _ : RiemannianBundle (fun x : P.M => TangentSpace I3 x) := P.riemBundle
  let _ : (x : P.M) → InnerProductSpace ℝ (TangentSpace I3 x) := P.riemInner
  let _ : IsContinuousRiemannianBundle ThreeSpace (fun x : P.M => TangentSpace I3 x) :=
    P.riemBundle_cont
  let _ : EMetricSpace P.M := P.emetricSpace
  let _ : CompleteSpace P.M := hcomplete.complete
  let _ : IsRiemannianManifold I3 P.M := ⟨fun _ _ => rfl⟩
  let _ : LocallyPathConnectedSpace P.M := ChartedSpace.locallyPathConnectedSpace ThreeSpace P.M
  let hEnorm : IsMetricNorm P.metric := fun x v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm P.metric x v
  obtain ⟨eta, heta, hinj⟩ := exists_uniform_injectivity_of_metricNoncollapsed_curvature_bound.{u}
    hkappa hK
  obtain ⟨rc, hrc, hrc1, herr⟩ := exists_uniform_local_jacobi_scale
    (Module.finrank ℝ ThreeSpace) (R := 1) (K := Real.sqrt K) one_pos (Real.sqrt_nonneg _)
  let R := min rc eta / 2
  have hR : 0 < R := half_pos (lt_min hrc heta)
  have hRrc : R ≤ rc := by dsimp [R]; linarith [min_le_left rc eta]
  have hReta : R < eta := by dsimp [R]; linarith [min_le_right rc eta]
  refine ⟨R / 2, half_pos hR, ?_⟩
  intro p
  have hlocal : IsLocalDiffeomorphOn (𝓘(ℝ, ThreeSpace)) I3 ∞
      (intrinsicFramedExp P.metric hEnorm p) (Metric.ball (0 : ThreeSpace) R) :=
    intrinsicFrame_localOn_of_local_curvature P.metric hEnorm p (Real.sqrt_nonneg _)
      (hRrc.trans hrc1) (fun y _ => Real.sqrt_le_sqrt (hcurv y))
      (fun s hs hsr => herr s hs (hsr.trans hRrc))
  have hinjective : InjOn (intrinsicFramedExp P.metric hEnorm p)
      (Metric.ball (0 : ThreeSpace) R) := by
    have h := (hinj P hcomplete hnc hcurv p).injOn_ball hcomplete hReta
    with_unfolding_all exact h
  obtain ⟨c⟩ := exists_intrinsic_ball_chart P.metric hEnorm p hlocal hinjective
  have hcball : Metric.closedBall (0 : ThreeSpace) (R / 2) ⊆ c.hom.source := by
    rw [c.source_eq]
    exact Metric.closedBall_subset_ball (half_lt_self hR)
  have hcomp := DifferentialGeometry.Topology.isPathConnected_compl_image_ball_radius
    c.hom.toOpenPartialHomeomorph
    (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace])) (half_pos hR) hcball
  have himg := c.image_ball P.metric hEnorm p (by linarith : R / 2 ≤ R)
  change IsPathConnected (c.hom '' Metric.ball (0 : ThreeSpace) (R / 2))ᶜ at hcomp
  rw [himg] at hcomp
  have hballEq : Metric.eball p (ENNReal.ofReal (R / 2)) =
      riemannianBallOf P.metric p (R / 2) := by
    ext x
    rw [Metric.mem_eball', IsRiemannianManifold.out (I := I3)]
    rw [← riemannianEDistOf_eq_riemannianEDist P.metric hEnorm]
    rfl
  rw [hballEq] at hcomp
  exact hcomp

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Neck/BallComplement.lean ======
