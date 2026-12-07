-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/LocalInitialFlowComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/LocalInitialSpatialCap.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/InitialTipCurvature.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CapWindowSurvival.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.InitialFlowComparison
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.LocalWindowCurvatureHorizon
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.AmbientSpatialCap
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowScalarBounds
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWindowRestriction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardPositiveSeed
import Submission.DG.Geometry.Curvature.RicciSharpUniformPerturbation
import Submission.DG.Geometry.Curvature.RicciRestriction
import Submission.DG.Geometry.Flow.RicciFlow.Solution.LocalPullbackCurvature
import Submission.DG.Topology.Manifold.OpenEmbedding
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
import Submission.DG.Topology.Manifold.SmoothEmbeddingOpenTarget
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFirstLossIncoming
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.EventCutScaleProtection
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorInitialCurvature
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowFlowDistance
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.EqualDimensionImmersion
import Submission.DG.Geometry.Metric.DistancePullback
import Submission.DG.Geometry.Metric.PullbackScaling
import Submission.DG.Geometry.Curvature.Bounds.ScalarNorm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/LocalInitialFlowComparison.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal BigOperators
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap

private local instance (V : TopologicalSpace.Opens ThreeSpace) : SigmaCompactSpace V :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel V.isOpen)

theorem exists_uniform_initial_standard_cap_comparison_of_local_curvature
    (D r T K ε : ℝ) (hr : 0 < r) (hfit : 64 * r < D)
    (hT : 0 < T) (hε : 0 < ε) (N : ℕ) :
    ∃ η ε₀ : ℝ, 0 < η ∧ η ≤ T ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : CanonicalStaticInsertionWitness d A hA D m ζ),
      N+2 ≤ m → ζ ≤ ε₀ →
      ∀ (J : RealTimeInterval) (θ : ℝ), 0 < θ → θ ≤ T →
        Icc 0 θ ⊆ J.carrier → Ioo 0 θ ⊆ J.regular →
        ∀ L : SolutionOn (I := ThreeModel) (M := standardCapWindow D) J,
        IsSolutionOn L → L.base.metric 0 = w.windowMetric →
        (∀ (p : standardCapWindow D) (i j : Fin (Module.finrank ℝ ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × standardCapWindow D =>
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (L.base.metric q.1) p q.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet)) →
        (∀ t ∈ Icc 0 θ, ∀ x : standardCapWindow D, ‖x.val‖ ≤ 64*r →
          nablaKRm04NormSqIntrinsic L 0 t x ≤ K) →
        ∀ S : StandardSolution, ∀ t ∈ Icc 0 (min η θ),
          metricDerivNormSupOn {x : standardCapWindow D | ‖x.val‖ ≤ r} N
            (L.base.metric t) ((S.val.metric t).restrictOpen (standardCapWindow D))
            (standardCapMetric.restrictOpen (standardCapWindow D)) < ε := by
  obtain ⟨B, hB, hcurv⟩ :=
    exists_uniform_window_flow_curvature_derivative_bound_of_local_curvature_bounded_horizon
      N (64 * r) T K (by positivity)
  obtain ⟨η,ε₀,hη,hηT,hε₀,hε₀half,hcompare⟩ :=
    exists_uniform_initial_standard_cap_comparison D r (2*r) T ε (by linarith)
      (by linarith) hT hε N (fun _ => Real.sqrt B)
  refine ⟨η,ε₀,hη,hηT,hε₀,hε₀half,?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hm hζ
    J θ hθ hθT hcarrier hregular L hL hzero hgram hlocal
  have hjets := hcurv w (hζ.trans hε₀half) hm hfit J θ hθ hθT
    hcarrier hregular L hL hzero hgram hlocal
  apply hcompare w (by omega) hζ J θ hθ.le hθT hcarrier hregular L hL hzero hgram
  intro j hj t ht x hx
  unfold curvDerivNorm
  rw [curvNormSq_eq]
  apply Real.sqrt_le_sqrt
  apply hjets j hj t ht x
  have he : (64*r)/32 = 2*r := by ring
  rw [he]
  exact hx.le

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/LocalInitialFlowComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/LocalInitialSpatialCap.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology ENNReal BigOperators
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private local instance (V : Opens ThreeSpace) : SigmaCompactSpace V :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel V.isOpen)

private theorem initial_reference_comparison_parameters
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (D r : ℝ), r < D →
      ∀ t ∈ Icc 0 τ, ∀ g : SmoothRiemannianMetric ThreeModel (standardCapWindow D),
      (∀ S : StandardSolution,
        metricDerivNormSupOn {x : standardCapWindow D | ‖x.val‖ ≤ r} N
          g ((S.val.metric t).restrictOpen (standardCapWindow D))
          (metric.restrictOpen (standardCapWindow D)) < ε/2) →
        metricDerivENormSupOn {x : standardCapWindow D | ‖x.val‖ ≤ r} N
          g (metric.restrictOpen (standardCapWindow D))
          (metric.restrictOpen (standardCapWindow D)) < ENNReal.ofReal ε := by
  obtain ⟨α,hα,Λ,hΛ,C,L,hC,hL,hstd⟩ := standard_uniform_fixed_cap_metric_bounds
  obtain ⟨αlife,hαlife,_,_,hlife,_⟩ := standard_uniform_initial_window
  let Lsum := ∑ j ∈ Finset.range (N+1), L j
  have hLsum : 0 ≤ Lsum := Finset.sum_nonneg fun j _ => hL j
  let τ := min α (min αlife (ε/(4*(Lsum+1))))
  have hτ : 0 < τ := lt_min hα (lt_min hαlife (by positivity))
  have hτα : τ ≤ α := min_le_left _ _
  have hτlife : τ ≤ αlife := (min_le_right _ _).trans (min_le_left _ _)
  have hτrate : τ ≤ ε/(4*(Lsum+1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨τ,hτ,?_⟩
  intro D r hrD t ht g hclose
  obtain ⟨S⟩ := standard_solution_nonempty
  have hl : ENNReal.ofReal τ < S.val.lifetime :=
    (ENNReal.ofReal_le_ofReal hτlife).trans_lt (hlife S)
  have hrate := (hstd S.val τ hτ.le hτα hl).2.2
  have hsmall : Lsum*t ≤ ε/4 := by
    have hp := (le_div_iff₀ (by positivity : 0 < 4*(Lsum+1))).mp (ht.2.trans hτrate)
    nlinarith
  let K : Set (standardCapWindow D) := {x | ‖x.val‖ ≤ r}
  have hK : IsCompact K := by
    have hb : IsCompact {x : ThreeSpace | ‖x‖ ≤ r} := by
      simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0 : ThreeSpace) r
    exact _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hb (by
      intro x hx
      refine ⟨⟨x,?_⟩,rfl⟩
      change ‖x‖ < D+1
      change ‖x‖ ≤ r at hx
      linarith)
  have hbound : metricDerivNormSupOn K N g (metric.restrictOpen (standardCapWindow D))
      (metric.restrictOpen (standardCapWindow D)) ≤ 3*ε/4 := by
    apply metricDerivNormSupOn_le_of_forall K N _ _ _ _ (by positivity)
    intro j hj x hx
    have hg := (derivNorm_le_sup hK hj g ((S.val.metric t).restrictOpen (standardCapWindow D))
      (metric.restrictOpen (standardCapWindow D)) hx).trans_lt (hclose S)
    have hm := hrate j t ht 0 ⟨le_rfl,hτ.le⟩ x.val
    rw [S.val.initial,sub_zero,abs_of_nonneg ht.1] at hm
    have hLj : L j ≤ Lsum := Finset.single_le_sum (fun k _ => hL k)
      (Finset.mem_range.mpr (by omega))
    have hstdj : metricDerivNorm j ((S.val.metric t).restrictOpen (standardCapWindow D))
        (metric.restrictOpen (standardCapWindow D))
        (metric.restrictOpen (standardCapWindow D)) x ≤ ε/4 := by
      rw [metricDerivNorm_restrictOpen]
      exact hm.trans ((mul_le_mul_of_nonneg_right hLj ht.1).trans hsmall)
    have htri := metricDerivNorm_triangle j g ((S.val.metric t).restrictOpen (standardCapWindow D))
      (metric.restrictOpen (standardCapWindow D)) (metric.restrictOpen (standardCapWindow D)) x
    linarith
  rw [metricDerivENormSupOn_eq_ofReal_of_isCompact hK]
  exact (ENNReal.ofReal_le_ofReal hbound).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith))

theorem exists_uniform_initial_metric_closeness_of_local_curvature
    (D r T K ε : ℝ) (hr : 0 < r) (hfit : 64 * r < D)
    (hT : 0 < T) (hε : 0 < ε) (N : ℕ) :
    ∃ η ε₀ : ℝ, 0 < η ∧ η ≤ T ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : CanonicalStaticInsertionWitness d A hA D m ζ),
      N+2 ≤ m → ζ ≤ ε₀ →
      ∀ (J : RealTimeInterval) (θ : ℝ), 0 < θ → θ ≤ T →
        Icc 0 θ ⊆ J.carrier → Ioo 0 θ ⊆ J.regular →
        ∀ L : SolutionOn (I := ThreeModel) (M := standardCapWindow D) J,
        IsSolutionOn L → L.base.metric 0 = w.windowMetric →
        (∀ (p : standardCapWindow D) (i j : Fin (Module.finrank ℝ ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × standardCapWindow D =>
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (L.base.metric q.1) p q.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet)) →
        (∀ t ∈ Icc 0 θ, ∀ x : standardCapWindow D, ‖x.val‖ ≤ 64*r →
          nablaKRm04NormSqIntrinsic L 0 t x ≤ K) →
        ∀ t ∈ Icc 0 (min η θ),
          metricDerivENormSupOn {x : standardCapWindow D | ‖x.val‖ ≤ r} N
            (L.base.metric t) (standardCapMetric.restrictOpen (standardCapWindow D))
            (standardCapMetric.restrictOpen (standardCapWindow D)) < ENNReal.ofReal ε := by
  obtain ⟨η₀,ε₀,hη₀,hη₀T,hε₀,hε₀half,hcompare⟩ :=
    exists_uniform_initial_standard_cap_comparison_of_local_curvature D r T K (ε/2)
      hr hfit hT (by positivity) N
  obtain ⟨τ,hτ,hreference⟩ := initial_reference_comparison_parameters N hε
  let η := min η₀ τ
  have hη : 0 < η := lt_min hη₀ hτ
  refine ⟨η,ε₀,hη,(min_le_left _ _).trans hη₀T,hε₀,hε₀half,?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hm hζ
    J θ hθ hθT hcarrier hregular L hL hzero hgram hlocal t ht
  rw [standardCapMetric_eq_metric]
  apply hreference D r (by linarith) t
    ⟨ht.1, (ht.2.trans (min_le_left _ _)).trans (min_le_right _ _)⟩ (L.base.metric t)
  intro S
  simpa only [standardCapMetric_eq_metric] using
    hcompare w hm hζ J θ hθ hθT hcarrier hregular L hL hzero hgram hlocal S t
    ⟨ht.1, le_min ((ht.2.trans (min_le_left _ _)).trans (min_le_left _ _))
      (ht.2.trans (min_le_right _ _))⟩

private theorem spatial_cap_frontier_parameters
    (D r eps : ℝ) (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (hr : transitionEnd + eps⁻¹ + 1 < r) (hfit : r + eps⁻¹ + 1 ≤ D) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧
      ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold I3 ∞ M] [T2Space M],
      ∀ (g : SmoothRiemannianMetric I3 (standardCapWindow D))
        (h : SmoothRiemannianMetric I3 M) (Φ : standardCapWindow D → M),
        IsLocalDiffeomorph I3 I3 ∞ Φ → Injective Φ →
        (∀ (x : standardCapWindow D) (v w : TangentSpace I3 x),
          g.inner x v w = h.inner (Φ x) (mfderiv I3 I3 Φ x v) (mfderiv I3 I3 Φ x w)) →
        metricDerivENormSupOn {x : standardCapWindow D | ‖x.val‖ ≤ r+eps⁻¹}
          ⌈eps⁻¹⌉₊ g (metric.restrictOpen (standardCapWindow D))
          (metric.restrictOpen (standardCapWindow D)) < ENNReal.ofReal η →
            (∀ x : standardCapWindow D, ‖x.val‖ ≤ r+eps⁻¹ →
              1/2 < metricScalarAt h (Φ x) ∧
              metricScalarAt h (Φ x) < C) ∧
            ∀ s ∈ Ioo (-eps⁻¹) eps⁻¹,
              ∃ (p z : standardCapWindow D), p.val = r • (spherePoint : ThreeSpace) ∧ z.val = 0 ∧
                ∃ (nk : SpatialNeck h eps (Φ p))
                  (K : CompactDomain M),
                  K.carrier = Φ '' {x : standardCapWindow D | ‖x.val‖ ≤ r+s} ∧
                  Nonempty (CapCore K.carrier) ∧ Φ z ∈ interior K.carrier ∧
                  (∀ x : standardCapWindow D, ‖x.val‖ < r+s →
                    Φ x ∈ interior K.carrier) ∧
                  (∀ v : neckBuffer eps, ∃ x : standardCapWindow D,
                    x.val = (r+v.val.2) • (v.val.1 : ThreeSpace) ∧
                    nk.map v.val = Φ x) ∧
                  frontier K.carrier = range (fun q : Sphere 2 => nk.map (q,s)) ∧
                  IsSmoothEmbedding I2 I3 ∞ (fun q : Sphere 2 => nk.map (q,s)) ∧
                  (∀ q : Sphere 2, ∀ a : ℝ, s+a ∈ Ioo (-eps⁻¹) eps⁻¹ →
                    (nk.map (q,s+a) ∈ K.carrier ↔ a ≤ 0)) ∧
                  |metricScalarAt h (Φ p) - 1| < 1/8 ∧
                  K.carrier ⊆ riemannianBallOf h
                    (Φ z) (2*(r+s)) := by
  obtain ⟨δ,C,hδ,hC,hsc⟩ :=
    exists_uniform_window_scalar_bounds_of_metric_close D (r + eps⁻¹) (by linarith)
  let η := min (1/40000) (min (eps/20000) δ)
  have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) hδ)
  have hηsmall : η ≤ 1/40000 := min_le_left _ _
  have hηeps : 20000*η ≤ eps := by
    have hb : η ≤ eps/20000 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hηδ : η ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  have hk : 2 ≤ ⌈eps⁻¹⌉₊ := by
    have hb : (2:ℝ) ≤ eps⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ heps).mpr
      linarith
    exact_mod_cast hb.trans (Nat.le_ceil _)
  refine ⟨η,C,hη,hC,?_⟩
  intro M _ _ _ _ g h Φ hΦ hinj hmetric hclose
  constructor
  · intro x hx
    have hc := (metricDerivENormSupOn_mono (subset_refl _) hk g _ _).trans_lt hclose
    have hb := hsc g (hc.trans_le (ENNReal.ofReal_le_ofReal hηδ)) x hx
    have he := (curvature_of_injective_local_isometry g h Φ hΦ hinj hmetric x).1
    rwa [he] at hb
  · intro s hs
    obtain ⟨p,z,hp,hz,nk,K,hK,hcore,hzint,hint,hmap,hfront,hemb,hside,hscalar,hball⟩ :=
      exists_spatial_cap_frontier_of_window_metric_close D r eps heps hsmall hr
        hfit hs g h Φ hΦ hinj hmetric hη hηsmall hηeps hclose
    refine ⟨p,z,hp,hz,nk,K,hK,hcore,hzint,hint,hmap,hfront,hemb,hside,?_,hball⟩
    exact hscalar.trans_lt (by linarith)
theorem exists_uniform_spatial_cap_frontier_of_local_curvature
    (D r T K eps : ℝ) (heps : 0 < eps) (hsmall : eps < 1 / 11)
    (hr : transitionEnd + eps⁻¹ + 1 < r) (hfit : 64 * (r + eps⁻¹) < D) (hT : 0 < T) :
    ∃ η ε₀ C : ℝ, 0 < η ∧ η ≤ T ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 1 ≤ C ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : CanonicalStaticInsertionWitness d A hA D m ζ),
      ⌈eps⁻¹⌉₊+2 ≤ m → ζ ≤ ε₀ →
      ∀ (J : RealTimeInterval) (θ : ℝ), 0 < θ → θ ≤ T →
        Icc 0 θ ⊆ J.carrier → Ioo 0 θ ⊆ J.regular →
        ∀ L : SolutionOn (I := ThreeModel) (M := standardCapWindow D) J,
        IsSolutionOn L → L.base.metric 0 = w.windowMetric →
        (∀ (p : standardCapWindow D) (i j : Fin (Module.finrank ℝ ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × standardCapWindow D =>
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (L.base.metric q.1) p q.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet)) →
        (∀ t ∈ Icc 0 θ, ∀ x : standardCapWindow D, ‖x.val‖ ≤ 64*(r + eps⁻¹) →
          nablaKRm04NormSqIntrinsic L 0 t x ≤ K) →
        ∀ t ∈ Icc 0 (min η θ),
          ∀ {M' : Type*} [TopologicalSpace M'] [ChartedSpace ThreeSpace M']
            [IsManifold I3 ∞ M'] [T2Space M'] (h : SmoothRiemannianMetric I3 M')
            (Φ : standardCapWindow D → M'),
            IsLocalDiffeomorph I3 I3 ∞ Φ → Injective Φ →
            (∀ (x : standardCapWindow D) (v z : TangentSpace I3 x),
              (L.base.metric t).inner x v z =
                h.inner (Φ x) (mfderiv I3 I3 Φ x v) (mfderiv I3 I3 Φ x z)) →
            (∀ x : standardCapWindow D, ‖x.val‖ ≤ r+eps⁻¹ →
              1/2 < metricScalarAt h (Φ x) ∧
              metricScalarAt h (Φ x) < C) ∧
            ∀ s ∈ Ioo (-eps⁻¹) eps⁻¹,
              ∃ (p z : standardCapWindow D), p.val = r • (spherePoint : ThreeSpace) ∧ z.val = 0 ∧
                ∃ (nk : SpatialNeck h eps (Φ p))
                  (K : CompactDomain M'),
                  K.carrier = Φ '' {x : standardCapWindow D | ‖x.val‖ ≤ r+s} ∧
                  Nonempty (CapCore K.carrier) ∧ Φ z ∈ interior K.carrier ∧
                  (∀ x : standardCapWindow D, ‖x.val‖ < r+s →
                    Φ x ∈ interior K.carrier) ∧
                  (∀ v : neckBuffer eps, ∃ x : standardCapWindow D,
                    x.val = (r+v.val.2) • (v.val.1 : ThreeSpace) ∧
                    nk.map v.val = Φ x) ∧
                  frontier K.carrier = range (fun q : Sphere 2 => nk.map (q,s)) ∧
                  IsSmoothEmbedding I2 I3 ∞ (fun q : Sphere 2 => nk.map (q,s)) ∧
                  (∀ q : Sphere 2, ∀ a : ℝ, s+a ∈ Ioo (-eps⁻¹) eps⁻¹ →
                    (nk.map (q,s+a) ∈ K.carrier ↔ a ≤ 0)) ∧
                  |metricScalarAt h (Φ p) - 1| < 1/8 ∧
                  K.carrier ⊆ riemannianBallOf h
                    (Φ z) (2*(r+s)) := by
  have hi : 0 < eps⁻¹ := inv_pos.mpr heps
  have hr0 : 0 < r := by linarith [transitionEnd_pos]
  obtain ⟨δ,C,hδ,hC,hrecognize⟩ :=
    spatial_cap_frontier_parameters D r eps heps hsmall hr (by linarith [transitionEnd_pos])
  obtain ⟨η,ε₀,hη,hηT,hε₀,hε₀half,hclose⟩ :=
    exists_uniform_initial_metric_closeness_of_local_curvature D (r + eps⁻¹) T K δ
      (by positivity) hfit hT hδ ⌈eps⁻¹⌉₊
  refine ⟨η,ε₀,C,hη,hηT,hε₀,hε₀half,hC,?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ₀ k d A hA m ζ w hm hζ
    J θ hθ hθT hcarrier hregular L hL hzero hgram hlocal t ht M' _ _ _ _ h Φ hΦ hinj hmetric
  apply hrecognize (L.base.metric t) h Φ hΦ hinj hmetric
  simpa only [standardCapMetric_eq_metric] using
    hclose w hm hζ J θ hθ hθT hcarrier hregular L hL hzero hgram hlocal t ht


end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/LocalInitialSpatialCap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/InitialTipCurvature.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private local instance (V : Opens ThreeSpace) : SigmaCompactSpace V :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel V.isOpen)

theorem exists_uniform_initial_tip_ricci_lower_bound_of_local_curvature
    (T K : ℝ) (hT : 0 < T) :
    ∃ η ε₀ : ℝ, 0 < η ∧ η ≤ T ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ} {m : ℕ} {ζ : ℝ}
        (w : CanonicalStaticInsertionWitness d A hA D m ζ),
      65 ≤ D → 4 ≤ m → ζ ≤ ε₀ →
      ∀ (J : RealTimeInterval) (θ : ℝ), 0 < θ → θ ≤ T →
        Icc 0 θ ⊆ J.carrier → Ioo 0 θ ⊆ J.regular →
        ∀ L : SolutionOn (I := ThreeModel) (M := standardCapWindow D) J,
        IsSolutionOn L → L.base.metric 0 = w.windowMetric →
        (∀ (p : standardCapWindow D) (i j : Fin (Module.finrank ℝ ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × standardCapWindow D =>
              DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (L.base.metric q.1) p q.2 i j)
            (Icc 0 θ ×ˢ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet)) →
        (∀ t ∈ Icc 0 θ, ∀ x : standardCapWindow D, ‖x.val‖ ≤ 64 →
          nablaKRm04NormSqIntrinsic L 0 t x ≤ K) →
        ∀ t ∈ Icc 0 (min η θ), ∀ (x : standardCapWindow D), x.val = 0 →
          ∀ v : TangentSpace ThreeModel x,
            (1 / 2 : ℝ) * (L.base.metric t).inner x v v ≤ ricciTensor (L.base.metric t) x v v := by
  obtain ⟨η, ε₀, hη, hηT, hε₀, hεhalf, hclose⟩ :=
    exists_uniform_initial_metric_closeness_of_local_curvature 65 1 T K (1 / 1444)
      (by norm_num) (by norm_num) hT (by norm_num) 2
  refine ⟨η, ε₀, hη, hηT, hε₀, hεhalf, ?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA D m ζ w hD hm hζ
    J θ hθ hθT hcarrier hregular L hL hzero hgram hcurv t ht x hx v
  let hsub : standardCapWindow 65 ≤ standardCapWindow D :=
    fun y hy => hy.trans_le (add_le_add hD (le_refl 1))
  let inc : standardCapWindow 65 → standardCapWindow D := Opens.inclusion hsub
  have hi : IsLocalDiffeomorph ThreeModel ThreeModel ∞ inc :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
      inc (contMDiff_inclusion hsub) (fun y => by
        change Function.Injective (mfderiv ThreeModel ThreeModel (Opens.inclusion hsub) y)
        rw [mfderiv_opens_incl]
        exact Function.injective_id) rfl
  let S := L.localPullback inc hi
  have heq (s : ℝ) : S.base.metric s = (L.base.metric s).restrictOpenOfSubset hsub := by
    apply SmoothRiemannianMetric.ext_inner
    intro y a b
    change (localPullMetric (L.base.metric s) inc hi).inner y a b = _
    rw [localPullMetric_inner]
    simp only [inc, mfderiv_opens_incl]
    rfl
  have hSzero : S.base.metric 0 = (w.restrictWindow (by norm_num : (0 : ℝ) < 65) hD).windowMetric := by
    rw [heq, hzero, CanonicalStaticInsertionWitness.restrictWindow_windowMetric]
  have hSgram := L.localPullback_chartGramMatrix_joint_contMDiffOn inc hi (Icc 0 θ) hgram
  have hScurv : ∀ s ∈ Icc 0 θ, ∀ y : standardCapWindow 65, ‖y.val‖ ≤ 64 * 1 →
      nablaKRm04NormSqIntrinsic S 0 s y ≤ K := by
    intro s hs y hy
    have he : nablaKRm04NormSqIntrinsic S 0 s y = nablaKRm04NormSqIntrinsic L 0 s (inc y) := by
      simp only [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero, Nat.add_zero]
      exact normSq0S_metricRm04At_localPullMetric (L.base.metric s) inc hi y
    rw [he]
    exact hcurv s hs (inc y) (by simpa using hy)
  have hnear := hclose (w.restrictWindow (by norm_num : (0 : ℝ) < 65) hD)
    hm hζ J θ hθ hθT hcarrier hregular S (hL.localPullback inc hi) hSzero hSgram hScurv t ht
  let y : standardCapWindow 65 := ⟨0, by change ‖(0 : ThreeSpace)‖ < 65 + 1; norm_num⟩
  have hyx : inc y = x := Subtype.ext hx.symm
  cases hyx
  have hjets (j : ℕ) (hj : j ≤ 2) :
      metricDerivNorm j (S.base.metric t) (metric.restrictOpen (standardCapWindow 65))
        (metric.restrictOpen (standardCapWindow 65)) y ≤ 1 / 1444 := by
    rw [standardCapMetric_eq_metric] at hnear
    exact (metricDerivNorm_lt_of_sup_lt _ _ _ _ _ hnear hj (by change ‖(0 : ThreeSpace)‖ ≤ 1; norm_num)).le
  have hRic (a : TangentSpace ThreeModel y) :
      1 * (metric.restrictOpen (standardCapWindow 65)).inner y a a ≤
        ricciTensor (metric.restrictOpen (standardCapWindow 65)) y a a := by
    rw [DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen, mfderiv_subtype_val_apply,
      SmoothRiemannianMetric.restrictOpen_inner]
    change 1 * metric.inner 0 a a ≤ ricciTensor metric 0 a a
    exact (one_mul _).le.trans (ricciTensor_zero (show ThreeSpace from a) (show ThreeSpace from a)).symm.le
  let vy : TangentSpace ThreeModel y := v
  have hlow := ricciTensor_lower_bound_of_small_metric_derivatives
    (S.base.metric t) (metric.restrictOpen (standardCapWindow 65)) y
    (by norm_num : (1 / 1444 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hjets hRic (by norm_num [ThreeSpace]) vy
  change (1 / 2 : ℝ) * (localPullMetric (L.base.metric t) inc hi).inner y vy vy ≤
    ricciTensor (localPullMetric (L.base.metric t) inc hi) y vy vy at hlow
  rw [localPullMetric_inner, ricciTensor_localPull] at hlow
  have hd : mfderiv ThreeModel ThreeModel inc y vy = v := by
    change mfderiv ThreeModel ThreeModel (Opens.inclusion hsub) y vy = v
    rw [mfderiv_opens_incl]
    rfl
  rw [hd] at hlow
  exact hlow

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/InitialTipCurvature.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CapWindowSurvival.lean ======
section


noncomputable section
open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory

universe u

private local instance (D : ℝ) : SigmaCompactSpace (standardCapWindow D) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel (standardCapWindow D).isOpen)

private theorem terminal_chart_metric
    (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
    (i : Fin H.eventCount) (hf : first ≤ i.castSucc) {D q : ℝ} (hq : 0 < q)
    (Ξ : standardCapWindow D → H.backwardSurvivorTerminalFace first i hf)
    (hΞ : IsLocalDiffeomorph ThreeModel ThreeModel ∞ Ξ)
    (G : ℝ → SmoothRiemannianMetric ThreeModel (H.backwardSurvivorTerminalFace first i hf))
    (hlast : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G t = H.backwardSurvivorTerminalFaceMetric first i hf t)
    {Δ : RealTimeInterval} (L : SolutionOn (I := ThreeModel) (M := standardCapWindow D) Δ)
    (hmetric : ∀ t, L.base.metric t =
      localPullMetric (scaleMetric q hq (G (H.time first + t / q))) Ξ hΞ) :
    ∀ x (v w : TangentSpace ThreeModel x),
      (L.base.metric (q * (H.time i.succ - H.time first))).inner x v w =
        (scaleMetric q hq (H.event i).terminal.metric).inner
          ((H.backwardSurvivorTerminalFaceMap first i hf ∘ Ξ) x)
          (mfderiv ThreeModel ThreeModel (H.backwardSurvivorTerminalFaceMap first i hf ∘ Ξ) x v)
          (mfderiv ThreeModel ThreeModel (H.backwardSurvivorTerminalFaceMap first i hf ∘ Ξ) x w) := by
  intro x v w
  rw [hmetric, mul_div_cancel_left₀ _ hq.ne', add_sub_cancel,
    hlast _ ⟨(H.time_strictMono i.castSucc_lt_succ).le, le_rfl⟩,
    H.backwardSurvivorTerminalFaceMetric_terminal]
  rw [localPullMetric_inner, scaleMetric_inner, localPullMetric_inner, scaleMetric_inner]
  rw [mfderiv_comp x
    ((H.backwardSurvivorTerminalFaceMap_isLocalDiffeomorph first i hf).contMDiff.mdifferentiableAt (by simp))
    (hΞ.contMDiff.mdifferentiableAt (by simp))]
  rfl

theorem exists_uniform_cap_window_survival_time_of_radius_lower_bound
    (C₀ : ℝ) (C : ℝ≥0) (hC₀ : 0 < C₀) :
    ∃ η ε₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ D : ℝ, 65 ≤ D → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ),
      4 ≤ m → ζ ≤ ε₀ →
      (∀ x : standardCapWindow D, ∀ v : TangentSpace ThreeModel x,
        w.windowMetric.inner x v v ≤ (3/2 : ℝ) * StandardCap.metric.inner x.val v v) →
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (J : standardCapWindow D → (H.stage first).Carrier),
      IsSmoothEmbedding ThreeModel ThreeModel ∞ J →
      ∀ (q q₀ a₀ : ℝ), 0 < q → 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (J x) (mfderiv ThreeModel ThreeModel J x v)
          (mfderiv ThreeModel ThreeModel J x z)) →
      (∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q) →
      ∀ (parameters : CutoffParameters) (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      q * (H.time last - H.time first) ≤ η →
      ∀ (z : standardCapWindow D) (endpoint : (H.stage last).Carrier)
        (A : BackwardPointTrace H first last hle endpoint), A.point first le_rfl hle = J z →
      ∃ Ψ : standardCapWindow D → H.backwardSurvivorDomain first last hle,
        IsSmoothEmbedding ThreeModel ThreeModel ∞ Ψ ∧
        ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ψ x) = J x := by
  let K := (2 * Real.sqrt 3 * (C₀ + max (2 * C₀) (Real.exp 4))) ^ 2
  let Cs := 9 * Real.sqrt K + 1
  have hCs : 0 < Cs := by dsimp [Cs]; positivity
  obtain ⟨ηtip, ε₀, hηtip, hηtip1, hε₀, hεhalf, htip⟩ :=
    StandardCap.exists_uniform_initial_tip_ricci_lower_bound_of_local_curvature 1 K (by norm_num)
  obtain ⟨ηdist, hηdist, hdist⟩ :=
    StandardCap.exists_uniform_window_flow_edist_bound_of_initial_metric_upper K
  let η := min ηtip (min ηdist (8 * C * C₀ + 1)⁻¹)
  have hη : 0 < η := lt_min hηtip (lt_min hηdist (by positivity))
  refine ⟨η, ε₀, hη, hε₀, hεhalf, ?_⟩
  intro D hD65
  have hD : 0 < D := by linarith
  obtain ⟨δ₀, hδ₀, hprotect⟩ := exists_cutoff_protection_tolerance_of_ricci_lower_bound
    hCs (by positivity : 0 ≤ 4 * (D + 1)) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨δ₀, hδ₀, ?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hm hζ hupper
    H first last hle J hJ q q₀ a₀ hq hq₀ hq₀Q haq hzero hscalar parameters records
    hfixed hlower hδ hderiv htime z endpoint Atrace hanchor
  have htime8 : 8 * C * (H.time last - H.time first) * (C₀ * q) ≤ 1 := by
    have hh := htime.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hden : 0 < 8 * (C : ℝ) * C₀ + 1 := by positivity
    have hm := (le_div_iff₀ hden).mp (show q * (H.time last - H.time first) ≤
      1 / (8 * (C : ℝ) * C₀ + 1) from by simpa only [one_div] using hh)
    have ht0 := H.time_strictMono.monotone hle
    nlinarith [mul_nonneg hq.le (sub_nonneg.mpr ht0)]
  have hsurvive : range J ⊆ range (H.backwardSurvivorMap first last hle first le_rfl hle) := by
    by_contra hnot
    obtain ⟨i, hf, hl, _, Ξ, hΞs, hbirth, xbad, hbad⟩ :=
      H.exists_first_event_incoming_chart_of_initial_scalar_bound first last hle J hJ
        hq₀ hq₀Q hscalar hderiv htime8 hnot
    have hΞ : IsLocalDiffeomorph ThreeModel ThreeModel ∞ Ξ := fun x =>
      Perelman.KappaSolutions.immersionAt_isLocalDiffeomorphAt_of_finrank_eq rfl
        (hΞs.isImmersion.isImmersionAt x)
    let θ := q * (H.time i.succ - H.time first)
    have hθ : 0 < θ := mul_pos hq (sub_pos.mpr (H.time_strictMono (hf.trans_lt i.castSucc_lt_succ)))
    have hθη : θ ≤ η :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (H.time_strictMono.monotone hl) _) hq.le).trans htime
    have hθcap : θ ≤ ηtip := hθη.trans (min_le_left _ _)
    have hθdist : θ ≤ ηdist := hθη.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hθ1 : θ ≤ 1 := hθcap.trans hηtip1
    have htime2 : 2 * C * C₀ * θ ≤ 1 := by
      have ht0 := H.time_strictMono.monotone hl
      dsimp only [θ]
      nlinarith [mul_nonneg hq.le (sub_nonneg.mpr (H.time_strictMono.monotone hle)),
        mul_nonneg C.coe_nonneg hC₀.le]
    obtain ⟨G, hslabs, hlast, L, hL, hLzero, hmetric, hgram, hRm⟩ :=
      exists_normalized_backwardSurvivor_chart_solution_curvature_bound Ξ hΞ J hbirth
        hq₀ hq hq₀Q w.windowMetric hzero haq
        (fun x j hj hji => hderiv j hj (by
          exact (Fin.succ_le_succ_iff.mpr (show j ≤ i from hji)).trans hl) _)
        hscalar records hfixed hlower htime2
    have hcurv : ∀ t ∈ Icc 0 θ, ∀ x : standardCapWindow D,
        nablaKRm04NormSqIntrinsic L 0 t x ≤ K := by
      simpa only [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero, Nat.add_zero] using hRm
    let Φ := H.backwardSurvivorTerminalFaceMap first i hf ∘ Ξ
    have hΦ : IsLocalDiffeomorph ThreeModel ThreeModel ∞ Φ :=
      isLocalDiffeomorph_comp (H.backwardSurvivorTerminalFaceMap_isLocalDiffeomorph first i hf) hΞ
    have hΦinj : Injective Φ :=
      (H.backwardSurvivorTerminalFaceMap_injective first i hf).comp hΞs.isEmbedding.injective
    let h := scaleMetric q hq (H.event i).terminal.metric
    have hmet := terminal_chart_metric H first i hf hq Ξ hΞ G hlast L hmetric
    let tip : standardCapWindow D := ⟨0, by change ‖(0 : ThreeSpace)‖ < D + 1; simpa using (by linarith : (0 : ℝ) < D + 1)⟩
    have htipRic := htip w hD65 hm hζ _ θ hθ hθ1 (fun _ ht => ht) (fun _ ht => ht)
      L hL hLzero hgram (fun t ht x _ => hcurv t ht x) θ
      ⟨hθ.le, le_min hθcap le_rfl⟩ tip rfl
    have hpull : L.base.metric θ = localPullMetric h Φ hΦ := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v w
      exact (hmet x v w).trans (localPullMetric_inner h Φ hΦ x v w).symm
    have hRic : ∀ v : TangentSpace ThreeModel (Φ tip),
        (1 / 2 : ℝ) * q * (H.event i).terminal.metric.inner (Φ tip) v v ≤
          ricciTensor (H.event i).terminal.metric (Φ tip) v v := by
      intro v
      obtain ⟨w, hw⟩ := (hΦ.mfderivToContinuousLinearEquiv (by simp) tip).surjective v
      have hd : mfderiv ThreeModel ThreeModel Φ tip w = v := hw
      have hh := htipRic w
      rw [hpull, localPullMetric_inner, ricciTensor_localPull] at hh
      change (1 / 2 : ℝ) * (scaleMetric q hq (H.event i).terminal.metric).inner (Φ tip)
        (mfderiv ThreeModel ThreeModel Φ tip w) (mfderiv ThreeModel ThreeModel Φ tip w) ≤
        ricciTensor (scaleMetric q hq (H.event i).terminal.metric) (Φ tip)
          (mfderiv ThreeModel ThreeModel Φ tip w) (mfderiv ThreeModel ThreeModel Φ tip w) at hh
      rw [hd, ricciTensor_scaleMetric, scaleMetric_inner] at hh
      simpa only [mul_assoc] using hh
    have hconnected : IsPreconnected (range Φ) := by
      let : PreconnectedSpace (standardCapWindow D) := by
        apply isPreconnected_iff_preconnectedSpace.mp
        change IsPreconnected {x : ThreeSpace | ‖x‖ < D+1}
        simpa only [Metric.ball, dist_zero_right] using
          (convex_ball (0 : ThreeSpace) (D+1)).isPreconnected
      exact isPreconnected_range hΦ.contMDiff.continuous
    have hscalarouter : ∀ y ∈ range Φ, metricScalarAt h y ≤ Cs := by
      rintro _ ⟨x, rfl⟩
      have hscal := scalar_abs_le_rm (L.base.metric θ) x
      have hdim : Module.finrank ℝ (TangentSpace ThreeModel x) = 3 := by
        change Module.finrank ℝ ThreeSpace = 3
        simp [ThreeSpace]
      rw [hdim] at hscal
      have hnorm : Real.sqrt (normSq0S (L.base.metric θ) x 4 (metricRm04At (L.base.metric θ) x)) ≤
          Real.sqrt K := Real.sqrt_le_sqrt (hRm θ ⟨hθ.le, le_rfl⟩ x)
      have heq := (curvature_of_injective_local_isometry (L.base.metric θ) h Φ hΦ hΦinj hmet x).1
      rw [← heq]
      dsimp only [Cs]
      norm_num only [Nat.cast_ofNat, show (3 : ℝ)^2=9 by norm_num] at hscal
      nlinarith [le_abs_self (metricScalarAt (L.base.metric θ) x)]
    have hdiam : ∀ x ∈ range Φ, ∀ y ∈ range Φ,
        riemannianEDistOf h x y ≤ ENNReal.ofReal (4 * (D+1)) := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      have hmapdist := edistOf_le_of_quad_of_localDiffeomorph (L.base.metric θ) h Φ hΦ
        (by norm_num : (0 : ℝ) < 1) (fun a v => by rw [← hmet]; simp only [one_mul]; rfl) x y
      have hlocaldist := hdist D _ θ hθdist (fun _ ht => ht) (fun _ ht => ht) L hL
        (fun x v => by rw [hLzero]; exact hupper x v) hcurv θ ⟨hθ.le, le_rfl⟩ x y
      have hx : ‖x.val‖ < D+1 := x.property
      have hy : ‖y.val‖ < D+1 := y.property
      simp only [Real.sqrt_one, ENNReal.ofReal_one, one_mul] at hmapdist
      exact hmapdist.trans (hlocaldist.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    have hcross := H.exists_regularCrossing_of_backwardSurvivor_initial_eq first last hle J i hf hl
      Ξ hbirth z endpoint Atrace hanchor
    have hscalarraw : ∀ y ∈ range Φ, metricScalarAt (H.event i).terminal.metric y ≤ Cs * q := by
      intro y hy
      have hh := hscalarouter y hy
      rw [metricScalarAt_scaleMetric, ← div_eq_inv_mul] at hh
      exact (div_le_iff₀ hq).mp hh
    have hKold := hprotect H i parameters (records i) (records i).old_eq_retained (hδ i hf hl)
      (range Φ) hconnected q hq hscalarraw hdiam (Φ tip) (mem_range_self tip) hRic
      (Φ z) (mem_range_self z) _ hcross
    obtain ⟨old, _, _, hcrossbad⟩ := (H.event i).exists_oldTerminal_eq_of_mem_interior_old
      (Φ xbad) (hKold (Φ xbad) (mem_range_self xbad))
    exact hbad ((H.event i).oldOutput old) hcrossbad
  have hF := H.backwardSurvivorMap_isSmoothEmbedding first last hle first le_rfl hle
  exact ⟨hF.lift J hsurvive, hF.isSmoothEmbedding_lift hJ (by simp) hsurvive,
    hF.comp_lift hsurvive⟩


theorem exists_uniform_cap_window_survival_time
    (D r eps C₀ : ℝ) (C : ℝ≥0) (hC₀ : 0 < C₀)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : StandardCap.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ η ε₀ δ₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      (∀ x : standardCapWindow D, ∀ v : TangentSpace ThreeModel x,
        w.windowMetric.inner x v v ≤ (3/2 : ℝ) * StandardCap.metric.inner x.val v v) →
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (J : standardCapWindow D → (H.stage first).Carrier),
      IsSmoothEmbedding ThreeModel ThreeModel ∞ J →
      ∀ (q q₀ a₀ : ℝ), 0 < q → 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (J x) (mfderiv ThreeModel ThreeModel J x v)
          (mfderiv ThreeModel ThreeModel J x z)) →
      (∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q) →
      ∀ (parameters : CutoffParameters) (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      q * (H.time last - H.time first) ≤ η →
      ∀ (z : standardCapWindow D) (endpoint : (H.stage last).Carrier)
        (A : BackwardPointTrace H first last hle endpoint), A.point first le_rfl hle = J z →
      ∃ Ψ : standardCapWindow D → H.backwardSurvivorDomain first last hle,
        IsSmoothEmbedding ThreeModel ThreeModel ∞ Ψ ∧
        ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ψ x) = J x := by
  have hinv : 1000 ≤ eps⁻¹ := by
    have hh := inv_anti₀ heps hepssmall
    norm_num at hh
    exact hh
  have hD : 65 ≤ D := by linarith [StandardCap.transitionEnd_pos]
  obtain ⟨η, ε₀, hη, hε₀, hεhalf, hsurvive⟩ :=
    exists_uniform_cap_window_survival_time_of_radius_lower_bound C₀ C hC₀
  obtain ⟨δ₀, hδ₀, hsurvive⟩ := hsurvive D hD
  refine ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hm
  have hceil : 2 ≤ ⌈eps⁻¹⌉₊ := by
    exact_mod_cast (show (2 : ℝ) ≤ (⌈eps⁻¹⌉₊ : ℝ) from
      (by linarith : (2 : ℝ) ≤ eps⁻¹).trans (Nat.le_ceil _))
  exact hsurvive w (by omega)


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory


noncomputable section
open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
universe u

theorem exists_uniform_incoming_cap_window_survival_time_of_radius_lower_bound
    (C₀ : ℝ) (C : ℝ≥0) (hC₀ : 0 < C₀) :
    ∃ η ε₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ D : ℝ, 65 ≤ D → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ),
      4 ≤ m → ζ ≤ ε₀ →
      (∀ x : standardCapWindow D, ∀ v : TangentSpace ThreeModel x,
        w.windowMetric.inner x v v ≤ (3/2 : ℝ) * StandardCap.metric.inner x.val v v) →
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s),
      G.flow.base.metric (H.time last) = H.initialMetric last →
      ∀ (J : standardCapWindow D → (H.stage first).Carrier),
      IsSmoothEmbedding ThreeModel ThreeModel ∞ J →
      ∀ (q q₀ a₀ : ℝ), 0 < q → 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (J x) (mfderiv ThreeModel ThreeModel J x v)
          (mfderiv ThreeModel ThreeModel J x z)) →
      (∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q) →
      ∀ (parameters : CutoffParameters) (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      q * (s - H.time first) ≤ η →
      ∀ (z : standardCapWindow D) (endpoint : (H.stage last).Carrier)
        (A : BackwardPointTrace H first last hle endpoint), A.point first le_rfl hle = J z →
      ∃ Ψ : standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G,
        IsSmoothEmbedding ThreeModel ThreeModel ∞ Ψ ∧
        ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ψ x).val = J x := by
  obtain ⟨η₀, ε₀, hη₀, hε₀, hεhalf, hsurvive⟩ :=
    exists_uniform_cap_window_survival_time_of_radius_lower_bound C₀ C hC₀
  let η := min η₀ (8 * C * C₀ + 1)⁻¹
  have hη : 0 < η := lt_min hη₀ (by positivity)
  refine ⟨η, ε₀, hη, hε₀, hεhalf, ?_⟩
  intro D hD
  obtain ⟨δ₀, hδ₀, hsurvive⟩ := hsurvive D hD
  refine ⟨δ₀, hδ₀, ?_⟩
  intro E H0 M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hm hζ hupper
    H first last hle s G hinit J hJ q q₀ a₀ hq hq₀ hq₀Q haq hzero hscalar parameters records
    hfixed hlower hδ hderiv hfinal htime z endpoint Atrace hanchor
  have hprior : q * (H.time last - H.time first) ≤ η₀ :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right G.lt.le _) hq.le).trans
      (htime.trans (min_le_left _ _))
  obtain ⟨Ψ, hΨ, hbirth⟩ := hsurvive w hm hζ hupper H first last hle J hJ
    q q₀ a₀ hq hq₀ hq₀Q haq hzero hscalar parameters records hfixed hlower hδ hderiv
    hprior z endpoint Atrace hanchor
  have htime8 : 8 * C * (s - H.time first) * (C₀ * q) ≤ 1 := by
    have hh := htime.trans (min_le_right _ _)
    have hden : 0 < 8 * (C : ℝ) * C₀ + 1 := by positivity
    have hm := (le_div_iff₀ hden).mp (show q * (s - H.time first) ≤
      1 / (8 * (C : ℝ) * C₀ + 1) from by simpa only [one_div] using hh)
    have ht0 := (H.time_strictMono.monotone hle).trans G.lt.le
    nlinarith [mul_nonneg hq.le (sub_nonneg.mpr ht0)]
  have hregular (x : standardCapWindow D) : (Ψ x).val ∈ G.terminalRegularRegion := by
    let B : BackwardPointTrace H first last hle (Ψ x).val := Classical.choice (Ψ x).property
    apply B.mem_incoming_terminalRegularRegion_of_initial_scalar_bound G hinit (Ψ x).val hq₀ hq₀Q
      (fun j hf hl => hderiv j hf hl _) isOpen_univ (mem_univ _)
      (fun y _ => hfinal y) ?_ htime8
    rw [← H.backwardSurvivorMap_eq_point first last hle first le_rfl hle (Ψ x) B, hbirth]
    exact hscalar x
  let Ξ : standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G :=
    fun x => ⟨Ψ x, hregular x⟩
  exact ⟨Ξ, DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen ThreeModel ThreeModel
    (H.backwardSurvivorIncomingDomain first last hle G) Ξ hΨ, hbirth⟩

theorem exists_uniform_incoming_cap_window_survival_time
    (D r eps C₀ : ℝ) (C : ℝ≥0) (hC₀ : 0 < C₀)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : StandardCap.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D) :
    ∃ η ε₀ δ₀ : ℝ, 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : StandardCap.CanonicalStaticInsertionWitness d A hA D m ζ),
      ⌈eps⁻¹⌉₊ + 2 ≤ m → ζ ≤ ε₀ →
      (∀ x : standardCapWindow D, ∀ v : TangentSpace ThreeModel x,
        w.windowMetric.inner x v v ≤ (3/2 : ℝ) * StandardCap.metric.inner x.val v v) →
      ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
        (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s),
      G.flow.base.metric (H.time last) = H.initialMetric last →
      ∀ (J : standardCapWindow D → (H.stage first).Carrier),
      IsSmoothEmbedding ThreeModel ThreeModel ∞ J →
      ∀ (q q₀ a₀ : ℝ), 0 < q → 0 < q₀ → q₀ ≤ C₀ * q → 1 ≤ a₀ * q →
      (∀ x (v z : TangentSpace ThreeModel x), w.windowMetric.inner x v z =
        q * (H.initialMetric first).inner (J x) (mfderiv ThreeModel ThreeModel J x v)
          (mfderiv ThreeModel ThreeModel J x z)) →
      (∀ x, metricScalarAt (H.initialMetric first) (J x) ≤ C₀ * q) →
      ∀ (parameters : CutoffParameters) (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters),
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last → ∀ b, (records j).delta b ≤ δ₀) →
      (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
        ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
          q₀ < (H.event j).incoming.flow.scalar t x →
          |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
            C * (H.event j).incoming.flow.scalar t x ^ 2) →
      (∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2) →
      q * (s - H.time first) ≤ η →
      ∀ (z : standardCapWindow D) (endpoint : (H.stage last).Carrier)
        (A : BackwardPointTrace H first last hle endpoint), A.point first le_rfl hle = J z →
      ∃ Ψ : standardCapWindow D → H.backwardSurvivorIncomingDomain first last hle G,
        IsSmoothEmbedding ThreeModel ThreeModel ∞ Ψ ∧
        ∀ x, H.backwardSurvivorMap first last hle first le_rfl hle (Ψ x).val = J x := by
  have hinv : 1000 ≤ eps⁻¹ := by
    have hh := inv_anti₀ heps hepssmall
    norm_num at hh
    exact hh
  have hD : 65 ≤ D := by linarith [StandardCap.transitionEnd_pos]
  obtain ⟨η, ε₀, hη, hε₀, hεhalf, hsurvive⟩ :=
    exists_uniform_incoming_cap_window_survival_time_of_radius_lower_bound C₀ C hC₀
  obtain ⟨δ₀, hδ₀, hsurvive⟩ := hsurvive D hD
  refine ⟨η, ε₀, δ₀, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hm
  have hceil : 2 ≤ ⌈eps⁻¹⌉₊ := by
    exact_mod_cast (show (2 : ℝ) ≤ (⌈eps⁻¹⌉₊ : ℝ) from
      (by linarith : (2 : ℝ) ≤ eps⁻¹).trans (Nat.le_ceil _))
  exact hsurvive w (by omega)


end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.ObservedHistory
end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CapWindowSurvival.lean ======
