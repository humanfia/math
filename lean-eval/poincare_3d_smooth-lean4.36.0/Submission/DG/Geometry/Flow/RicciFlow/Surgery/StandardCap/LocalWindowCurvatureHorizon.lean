-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Comparison/OpenEmbeddingBallCompactness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/WindowIntrinsicBall.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/LocalWindowCurvatureHorizon.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.OpenEmbeddingBallCapture
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWindowVolume
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowRadius
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.InitialLocalEndpointHorizon
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.InitialWindowBounds
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Comparison/OpenEmbeddingBallCompactness.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold Function
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

theorem isCompact_riemannianClosedBallOf_of_metric_lower_on_opens
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens N) (f : U → M)
    (hf : IsLocalDiffeomorph J I ∞ f) (hinj : Injective f)
    (p : U) {r R L : ℝ} (hR : 0 < R) (hL : 0 < L) (hr : r < R / L)
    (hcompact : IsCompact (riemannianClosedBallOf h p.val R))
    (hsource : riemannianClosedBallOf h p.val R ⊆ U)
    (hlower : ∀ x : U, x.val ∈ riemannianClosedBallOf h p.val R →
      ∀ v : TangentSpace J x, h.inner x.val v v ≤ L ^ 2 *
        g.inner (f x) (mfderiv J I f x v) (mfderiv J I f x v)) :
    IsCompact (riemannianClosedBallOf g (f p) r) := by
  let : FiniteDimensional ℝ E :=
    Module.Finite.of_surjective ((hf p).mfderivToContinuousLinearEquiv (by decide)).toLinearMap
      ((hf p).mfderivToContinuousLinearEquiv (by decide)).surjective
  have hpre : IsCompact {x : U | x.val ∈ riemannianClosedBallOf h p.val R} :=
    _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hcompact
      (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hsource)
  have himage := hpre.image hf.contMDiff.continuous
  have hclosed : IsClosed (riemannianClosedBallOf g (f p) r) :=
    isClosed_le (Riemannian.continuous_riemannianEDist g (f p)) continuous_const
  apply himage.of_isClosed_subset hclosed
  intro y hy
  apply ball_subset_image_of_metric_lower_on_opens g h U f hf hinj p
    hR hL hcompact hsource hlower
  exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (div_pos hR hL)).mpr hr)

end DifferentialGeometry.Geometry.Metric
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/OpenEmbeddingBallCompactness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/WindowIntrinsicBall.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.StandardCap.CanonicalStaticInsertionWitness

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
  {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ}
  {m : ℕ} {ε : ℝ}

theorem exists_window_intrinsic_ball_control
    (w : CanonicalStaticInsertionWitness d A hA D m ε)
    (heps : ε ≤ 1 / 2) {ρ : ℝ} (hρ : 0 < ρ) (hρD : ρ < D) :
    ∃ p : standardCapWindow D, p.val = 0 ∧
      IsCompact {y : standardCapWindow D |
        riemannianEDistOf w.windowMetric p y ≤ ENNReal.ofReal (ρ / 4)} ∧
      ({y : standardCapWindow D |
        riemannianEDistOf w.windowMetric p y ≤ ENNReal.ofReal (ρ / 4)} ⊆
        {y : standardCapWindow D | ‖y.val‖ ≤ ρ}) ∧
      (∀ x : standardCapWindow D, ‖x.val‖ ≤ ρ / 32 →
        riemannianEDistOf w.windowMetric p x ≤ ENNReal.ofReal (ρ / 8)) := by
  let p : standardCapWindow D := ⟨0, by
    change ‖(0 : ThreeSpace)‖ < D + 1
    simp only [norm_zero]
    linarith⟩
  have hid : IsLocalDiffeomorph ThreeModel ThreeModel ∞ (@id (standardCapWindow D)) :=
    (Diffeomorph.refl ThreeModel (standardCapWindow D) ∞).isLocalDiffeomorph
  have hmodel : riemannianClosedBallOf metric p.val ρ = Metric.closedBall 0 ρ := by
    ext x
    change riemannianEDistOf metric 0 x ≤ ENNReal.ofReal ρ ↔ dist x 0 ≤ ρ
    rw [edist_zero, dist_zero_right, ENNReal.ofReal_le_ofReal_iff hρ.le]
  have hsource : riemannianClosedBallOf metric p.val ρ ⊆ standardCapWindow D := by
    intro x hx
    have hh : ‖x‖ ≤ ρ := by simpa only [hmodel, Metric.mem_closedBall, dist_zero_right] using hx
    change ‖x‖ < D + 1
    linarith
  have hcpt : IsCompact (riemannianClosedBallOf metric p.val ρ) := by
    rw [hmodel]
    exact isCompact_closedBall 0 ρ
  have hnorm (x : standardCapWindow D)
      (hx : x.val ∈ riemannianClosedBallOf metric p.val ρ) : ‖x.val‖ ≤ ρ := by
    simpa only [hmodel, Metric.mem_closedBall, dist_zero_right] using hx
  have hlow (x : standardCapWindow D)
      (hx : x.val ∈ riemannianClosedBallOf metric p.val ρ)
      (v : TangentSpace ThreeModel x) :
      metric.inner x.val v v ≤ (2 : ℝ)^2 * w.windowMetric.inner (id x)
        (mfderiv ThreeModel ThreeModel id x v) (mfderiv ThreeModel ThreeModel id x v) := by
    rw [mfderiv_id]
    change metric.inner x.val v v ≤ 2^2 * w.windowMetric.inner x v v
    have hb := (w.window_inner_bounds heps ((hnorm x hx).trans_lt hρD) v).1
    rw [standardCapMetric_eq_metric, SmoothRiemannianMetric.restrictOpen_inner] at hb
    have hn := metric_inner_self_nonneg w.windowMetric x v
    nlinarith
  have hcap := ball_subset_image_of_metric_lower_on_opens w.windowMetric metric
    (standardCapWindow D) id hid injective_id p hρ (by norm_num : (0 : ℝ) < 2)
    hcpt hsource hlow
  have hsub : {y : standardCapWindow D |
      riemannianEDistOf w.windowMetric p y ≤ ENNReal.ofReal (ρ/4)} ⊆
      {y : standardCapWindow D | ‖y.val‖ ≤ ρ} := by
    intro y hy
    have hy' : y ∈ riemannianBallOf w.windowMetric (id p) (ρ/2) :=
      hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ρ/2)).mpr
        (by linarith))
    obtain ⟨z,hz,hzy⟩ := hcap hy'
    change z = y at hzy
    subst y
    exact hnorm z hz
  have hc : IsCompact {y : standardCapWindow D |
      riemannianEDistOf w.windowMetric p y ≤ ENNReal.ofReal (ρ/4)} :=
    isCompact_riemannianClosedBallOf_of_metric_lower_on_opens w.windowMetric metric
      (standardCapWindow D) id hid injective_id p hρ (by norm_num : (0 : ℝ) < 2)
      (by linarith : ρ/4 < ρ/2) hcpt hsource hlow
  refine ⟨p,rfl,hc,hsub,?_⟩
  obtain ⟨q,hq,hinner⟩ := window_image_closedBall_subset_ball_of_metric_upper
    w.windowMetric (r := ρ/32) (R := ρ) (by positivity) (by linarith) hρD
    id hid injective_id (by
      intro x hx v
      rw [mfderiv_id]
      change w.windowMetric.inner x v v ≤ 2 * metric.inner x.val v v
      have hb := (w.window_inner_bounds heps (hx.trans_lt hρD) v).2
      rw [standardCapMetric_eq_metric, SmoothRiemannianMetric.restrictOpen_inner] at hb
      have hn := metric_inner_self_nonneg metric x.val v
      nlinarith)
  have hqp : q = p := Subtype.ext hq
  subst q
  intro x hx
  have hb := hinner (mem_image_of_mem id hx)
  change riemannianEDistOf w.windowMetric p x < ENNReal.ofReal (2*(ρ/32)) at hb
  exact hb.le.trans (ENNReal.ofReal_le_ofReal (by linarith))

end DifferentialGeometry.PDE.RicciFlow.StandardCap.CanonicalStaticInsertionWitness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/WindowIntrinsicBall.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/LocalWindowCurvatureHorizon.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal BigOperators
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap

private local instance (V : TopologicalSpace.Opens ThreeSpace) : SigmaCompactSpace V :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel V.isOpen)


private local instance : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp⟩

private theorem initial_curvature_norm_le_of_metric_bound
    {D : ℝ} {J : RealTimeInterval}
    (L : SolutionOn (I := ThreeModel) (M := standardCapWindow D) J)
    (g₀ : SmoothRiemannianMetric ThreeModel (standardCapWindow D))
    (hzero : L.base.metric 0 = g₀) (j : ℕ) (x : standardCapWindow D) {C : ℝ}
    (hb : Real.sqrt (normSq0S g₀ x (4 + j) (iterCov g₀ 4 (metricRm04 g₀) j x)) ≤ C) :
    nablaKRm04NormSqIntrinsic L j 0 x ≤ C ^ 2 := by
  rw [← curvNormSq_eq,hzero]
  unfold curvDerivNormSq
  rw [curvCovDeriv_normSq_eq]
  exact (Real.sqrt_le_iff).mp hb |>.2

theorem exists_uniform_window_flow_curvature_derivative_bound_of_local_curvature_bounded_horizon
    (N : ℕ) (ρ T K : ℝ) (hρ : 0 < ρ) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ}
        {m : ℕ} {ζ : ℝ} (w : CanonicalStaticInsertionWitness d A hA D m ζ),
      ζ ≤ 1/2 → N+2 ≤ m → ρ < D →
      ∀ (J : RealTimeInterval) (θ : ℝ), 0 < θ → θ ≤ T →
        Icc 0 θ ⊆ J.carrier → Ioo 0 θ ⊆ J.regular →
        ∀ L : SolutionOn (I := ThreeModel) (M := standardCapWindow D) J,
        IsSolutionOn L → L.base.metric 0 = w.windowMetric →
        (∀ (p : standardCapWindow D) (i j : Fin (Module.finrank ℝ ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × standardCapWindow D =>
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (L.base.metric q.1) p q.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet)) →
        (∀ t ∈ Icc 0 θ, ∀ x : standardCapWindow D, ‖x.val‖ ≤ ρ →
          nablaKRm04NormSqIntrinsic L 0 t x ≤ K) →
        ∀ j ≤ N, ∀ t ∈ Icc 0 θ, ∀ x : standardCapWindow D, ‖x.val‖ ≤ ρ/32 →
          nablaKRm04NormSqIntrinsic L j t x ≤ B := by
  classical
  choose A hA hinit using exists_uniform_window_curvature_derivative_bounds
  obtain ⟨B,hB,hbound⟩ :=
    exists_uniform_initial_curvature_derivative_bound_on_compact_ball_of_open_regular_interval
    (I := ThreeModel) N T (ρ/4) K (by positivity) (fun j => (A j)^2)
    (fun _ _ _ => sq_nonneg _)
  refine ⟨B,hB,?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A₀ hA₀ D m ζ w hζ hm hρD
    J θ hθ hθT hslab hreg L hL hzero hgram hcurv j hj t ht x hx
  obtain ⟨p,hp,hcompact,hcapture,hinner⟩ :=
    CanonicalStaticInsertionWitness.exists_window_intrinsic_ball_control w hζ hρ hρD
  have hcompactL : IsCompact {y : standardCapWindow D |
      riemannianEDistOf (L.base.metric 0) p y ≤ ENNReal.ofReal (ρ/4)} := by
    rwa [hzero]
  have houter (y : standardCapWindow D)
      (hy : riemannianEDistOf (L.base.metric 0) p y ≤ ENNReal.ofReal (ρ/4)) :
      ‖y.val‖ ≤ ρ := by
    rw [hzero] at hy
    exact hcapture hy
  apply hbound (standardCapWindow D) J L θ hθ hθT hL hslab hreg hgram p hcompactL
    (fun s hs y hy => hcurv s hs y (houter y hy))
    (fun k hk hkN y hy => initial_curvature_norm_le_of_metric_bound L w.windowMetric
      hzero k y (hinit k w hζ (by omega) y ((houter y hy).trans_lt hρD))) j hj t ht x
  rw [hzero]
  have hb := hinner x hx
  simpa only [div_div,show (4:ℝ)*2=8 by norm_num] using hb

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/LocalWindowCurvatureHorizon.lean ======
