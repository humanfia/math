-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessModelRecenter.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessStrictNorm.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessRecenterConstruction.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessOriginalError.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessOpennessPreparation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessStrictStability.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessSpatialBuffer
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CurvatureNormalization
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessMovingNorm
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessComparisonConstruction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessNormalizedTimeJets
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessClosedBallJets
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessLocalTimeRegularity
import Submission.DG.Analysis.Calculus.Cutoff.Compact

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessModelRecenter.lean ======
section



set_option autoImplicit false

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]


theorem eventually_scaled_closedBall_subset
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 ≤ R) {U : Set M} (hU : IsOpen U)
    (hsub : riemannianClosedBallOf g p R ⊆ U)
    (c : M → ℝ) (hc : ContinuousAt c p) (hcone : c p = 1) :
    ∀ᶠ z in 𝓝 p, ∃ hcz : 0 < c z,
      riemannianClosedBallOf (scaleMetric (c z) hcz g) z R ⊆ U := by
  obtain ⟨eta, heta, hroom⟩ :=
    exists_moving_riemannianClosedBall_subset g hcomplete p hR hU hsub
  have hcenter : ∀ᶠ z in 𝓝 p, z ∈ riemannianBallOf g p eta := by
    apply (isOpen_lt (continuous_riemannianEDist g p) continuous_const).mem_nhds
    change riemannianEDistOf g p p < ENNReal.ofReal eta
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr heta
  have hpositive : ∀ᶠ z in 𝓝 p, 0 < c z :=
    hc.eventually (Ioi_mem_nhds (by rw [hcone]; exact zero_lt_one))
  have hcontinuous : ContinuousAt (fun z => R / Real.sqrt (c z)) p :=
    continuousAt_const.div hc.sqrt (by rw [hcone, Real.sqrt_one]; exact one_ne_zero)
  have hradius : ∀ᶠ z in 𝓝 p, R / Real.sqrt (c z) < R + eta :=
    hcontinuous.eventually (Iio_mem_nhds (by
      change R / Real.sqrt (c p) < R + eta
      rw [hcone, Real.sqrt_one, div_one]
      linarith))
  filter_upwards [hcenter, hpositive, hradius] with z hz hcz hr
  refine ⟨hcz, ?_⟩
  have hscale := riemannianClosedBallOf_scaleMetric (c z) hcz g z
    (R / Real.sqrt (c z))
  have hcancel : Real.sqrt (c z) * (R / Real.sqrt (c z)) = R := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hcz)]
  rw [hcancel] at hscale
  rw [hscale]
  exact hroom z hz _ hr.le

end Metric

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] {D : RealTimeInterval}
  {S : SolutionOn (I := I3) (M := M) D}

private local instance witnessRecenterC1 : IsManifold I3 1 M :=
  IsManifold.of_le (I := I3) (M := M) (n := ∞) (by decide)


theorem WindowedModelWitness.eventually_recentered_model
    {eps kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness eps kappa S x t) :
    ∀ᶠ z in 𝓝 W.model.basepoint, ∃ hQ : 0 < W.model.S.scalar 0 z,
      let A := curvatureNormalizedFlow W.model W.model_ancient.carrier_eq
        W.model_ancient.regular_eq 0 (W.model.S.scalar 0 z) hQ
        (by change (0 : ℝ) ≤ 0; exact le_rfl) z
      IsAncientKappaSolution kappa A ∧ PointedFlowScalarAtBase A 1 ∧
        riemannianClosedBallOf (I := I3) (A.S.base.metric 0)
          A.basepoint (modelRadius eps + 1) ⊆ W.embedding.source := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hcomplete : RiemannianMetricComplete (I := I3) (W.model.S.base.metric 0) := by
    refine ⟨?_⟩
    exact MetricComplete.complete (W.model.atTime 0)
      (W.model_ancient.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
  have hscalar : ContinuousAt (fun z => W.model.S.scalar 0 z) W.model.basepoint := by
    exact (metricScalar_smooth (W.model.S.base.metric 0)).continuous.continuousAt
  have hbase : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  filter_upwards [eventually_scaled_closedBall_subset (W.model.S.base.metric 0)
    hcomplete W.model.basepoint (by unfold modelRadius; positivity)
    W.embedding.open_source W.buffered_ball (fun z => W.model.S.scalar 0 z)
    hscalar hbase] with z hz
  obtain ⟨hQ, hball⟩ := hz
  refine ⟨hQ,
    isAncientKappaSolution_curvatureNormalizedFlow W.model W.model_ancient
      0 _ hQ (by change (0 : ℝ) ≤ 0; exact le_rfl) z rfl,
    curvatureNormalizedFlow_scalar_base W.model W.model_ancient.carrier_eq
      W.model_ancient.regular_eq 0 _ hQ
      (by change (0 : ℝ) ≤ 0; exact le_rfl) z rfl, ?_⟩
  change riemannianClosedBallOf (I := I3)
    (rescaledMetric W.model.S 0 (W.model.S.scalar 0 z) hQ 0) z
    (modelRadius eps + 1) ⊆ W.embedding.source
  simpa only [rescaledMetric, parabolicTime_zero] using hball


theorem WindowedModelWitness.eventually_recentered_model_at_source [T2Space M]
    {eps kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness eps kappa S x t) :
    ∀ᶠ y in 𝓝 x, 0 < S.scalar t y ∧
      ∃ hQ : 0 < W.model.S.scalar 0 (W.embedding.symm y),
        let A := curvatureNormalizedFlow W.model W.model_ancient.carrier_eq
          W.model_ancient.regular_eq 0 (W.model.S.scalar 0 (W.embedding.symm y)) hQ
          (by change (0 : ℝ) ≤ 0; exact le_rfl) (W.embedding.symm y)
        IsAncientKappaSolution kappa A ∧ PointedFlowScalarAtBase A 1 ∧
          W.embedding A.basepoint = y ∧
          riemannianClosedBallOf (I := I3) (A.S.base.metric 0)
            A.basepoint (modelRadius eps + 1) ⊆ W.embedding.source := by
  have hp : W.model.basepoint ∈ W.embedding.source := by
    apply W.buffered_ball
    change riemannianEDistOf (W.model.S.base.metric 0) W.model.basepoint W.model.basepoint ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  have hx : x ∈ W.embedding.target := by
    simpa only [W.base_map] using W.embedding.map_source' hp
  have hinv : W.embedding.symm x = W.model.basepoint := by
    exact (congrArg (W.embedding.symm : M → W.model.M) W.base_map.symm).trans
      (W.embedding.left_inv' hp)
  have hcontinuous := W.embedding.symm.contMDiffOn_toFun.continuousOn.continuousAt
    (W.embedding.open_target.mem_nhds hx)
  have htend : Tendsto (W.embedding.symm : M → W.model.M) (𝓝 x) (𝓝 W.model.basepoint) := by
    simpa only [hinv] using hcontinuous.tendsto
  have hsourcePositive : ∀ᶠ y in 𝓝 x, 0 < S.scalar t y :=
    (metricScalar_smooth (S.base.metric t)).continuous.continuousAt.eventually
      (Ioi_mem_nhds W.scalar_pos)
  filter_upwards [htend.eventually W.eventually_recentered_model,
    W.embedding.open_target.mem_nhds hx, hsourcePositive] with y hy hyt hpos
  obtain ⟨hQ, hancient, hscalar, hball⟩ := hy
  exact ⟨hpos, hQ, hancient, hscalar, W.embedding.right_inv' hyt, hball⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessModelRecenter.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessStrictNorm.lean ======
section



set_option autoImplicit false
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

private local instance strictNormC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
private theorem scaled_closedBall_eq (g : SmoothRiemannianMetric I M)
    {c : ℝ} (hc : 0 < c) (p : M) (R : ℝ) :
    riemannianClosedBallOf (scaleMetric c hc g) p R =
      riemannianClosedBallOf g p (R / Real.sqrt c) := by
  have hh := riemannianClosedBallOf_scaleMetric c hc g p (R / Real.sqrt c)
  have hcancel : Real.sqrt c * (R / Real.sqrt c) = R := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hc)]
  rwa [hcancel] at hh

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace E] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem scaled_closedBall_mem_of_limit (g : SmoothRiemannianMetric I M)
    (center y : ℕ → M) {p y₀ : M}
    (hcenter : Tendsto center atTop (𝓝 p)) (hy : Tendsto y atTop (𝓝 y₀))
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hclim : Tendsto c atTop (𝓝 c₀)) (R : ℝ)
    (hball : ∀ n, y n ∈ riemannianClosedBallOf (scaleMetric (c n) (hc n) g) (center n) R) :
    y₀ ∈ riemannianClosedBallOf (scaleMetric c₀ hc₀ g) p R := by
  have hbound (n : ℕ) : riemannianEDistOf g p (y n) ≤
      riemannianEDistOf g p (center n) + ENNReal.ofReal (R / Real.sqrt (c n)) := by
    have hh := hball n
    rw [scaled_closedBall_eq] at hh
    change riemannianEDistOf g (center n) (y n) ≤ ENNReal.ofReal (R / Real.sqrt (c n)) at hh
    let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    exact (Manifold.riemannianEDist_triangle (I := I) (x := p) (y := center n) (z := y n)).trans
      (add_le_add le_rfl hh)
  have hleft : Tendsto (fun n => riemannianEDistOf g p (y n)) atTop
      (𝓝 (riemannianEDistOf g p y₀)) := (continuous_riemannianEDist g p).tendsto y₀ |>.comp hy
  have hcenter' : Tendsto (fun n => riemannianEDistOf g p (center n)) atTop
      (𝓝 (riemannianEDistOf g p p)) := (continuous_riemannianEDist g p).tendsto p |>.comp hcenter
  have hradius : Tendsto (fun n => ENNReal.ofReal (R / Real.sqrt (c n))) atTop
      (𝓝 (ENNReal.ofReal (R / Real.sqrt c₀))) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_const_nhds.div hclim.sqrt (ne_of_gt (Real.sqrt_pos.mpr hc₀)))
  have hle := le_of_tendsto_of_tendsto hleft (hcenter'.add hradius)
    (Filter.Eventually.of_forall hbound)
  rw [riemannianEDistOf_self, zero_add] at hle
  rw [scaled_closedBall_eq]
  exact hle


theorem eventually_strict_weighted_error_norm_on_scaled_ball
    (g : ℝ → SmoothRiemannianMetric I M)
    (A B : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (p : M) (R : ℝ) {K : Set M} (hK : IsCompact K)
    {J L : Set ℝ}
    (hregular : ∀ y ∈ K, ∃ V : Set E, IsOpen V ∧ extChartAt I y y ∈ V ∧
      V ⊆ (extChartAt I y).target ∧
      (∀ i j : Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
        (fun z : ℝ × E => chartGramOnE (I := I) (g z.1) y i j z.2) (L ×ˢ V)) ∧
      (∀ slots : Fin 2 → Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
        (fun z : ℝ × E => A z.1 ((extChartAt I y).symm z.2)
          (fun j => chartBasisVecFiber (I := I) y (slots j) ((extChartAt I y).symm z.2))) (J ×ˢ V)) ∧
      (∀ slots : Fin 2 → Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
        (fun z : ℝ × E => B z.1 ((extChartAt I y).symm z.2)
          (fun j => chartBasisVecFiber (I := I) y (slots j) ((extChartAt I y).symm z.2))) (L ×ˢ V)))
    (center : ℕ → M) (hcenter : Tendsto center atTop (𝓝 p))
    (t Q c alpha beta : ℕ → ℝ) {t₀ Q₀ c₀ alpha₀ beta₀ : ℝ}
    (hQ₀ : 0 < Q₀) (hc : ∀ n, 0 < c n) (hc₀ : 0 < c₀)
    (htlim : Tendsto t atTop (𝓝 t₀)) (hQlim : Tendsto Q atTop (𝓝 Q₀))
    (hclim : Tendsto c atTop (𝓝 c₀)) (halim : Tendsto alpha atTop (𝓝 alpha₀))
    (hblim : Tendsto beta atTop (𝓝 beta₀))
    {lo hi eps : ℝ} (order : ℕ)
    (hcontain : ∀ n, riemannianClosedBallOf (scaleMetric (c n) (hc n) (g 0)) (center n) R ⊆ K)
    (hsource : ∀ n s, s ∈ Icc lo hi → t n + s / Q n ∈ J)
    (hmodel : ∀ n s, s ∈ Icc lo hi → s / c n ∈ L)
    (hsource₀ : ∀ s ∈ Icc lo hi, t₀ + s / Q₀ ∈ J)
    (hmodel₀ : ∀ s ∈ Icc lo hi, s / c₀ ∈ L)
    (hstrict : ∀ s ∈ Icc lo hi,
      ∀ y ∈ riemannianClosedBallOf (scaleMetric c₀ hc₀ (g 0)) p R,
        tensor02CovDerivNormWith (I := I) order
          (alpha₀ • A (t₀ + s / Q₀) - beta₀ • B (s / c₀))
          (scaleMetric c₀ hc₀ (g (s / c₀))) (scaleMetric c₀ hc₀ (g (s / c₀))) y < eps) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc lo hi,
      ∀ y ∈ riemannianClosedBallOf (scaleMetric (c n) (hc n) (g 0)) (center n) R,
        tensor02CovDerivNormWith (I := I) order
          (alpha n • A (t n + s / Q n) - beta n • B (s / c n))
          (scaleMetric (c n) (hc n) (g (s / c n)))
          (scaleMetric (c n) (hc n) (g (s / c n))) y < eps := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let f (n : ℕ) (s : ℝ) (y : M) := tensor02CovDerivNormWith (I := I) order
    (alpha n • A (t n + s / Q n) - beta n • B (s / c n))
    (scaleMetric (c n) (hc n) (g (s / c n))) (scaleMetric (c n) (hc n) (g (s / c n))) y
  change ∀ᶠ n in atTop, ∀ s ∈ Icc lo hi,
    ∀ y ∈ riemannianClosedBallOf (scaleMetric (c n) (hc n) (g 0)) (center n) R, f n s y < eps
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ¬ (∀ s ∈ Icc lo hi,
      ∀ y ∈ riemannianClosedBallOf (scaleMetric (c n) (hc n) (g 0)) (center n) R,
        f n s y < eps) := by
    simpa only [Filter.Frequently, not_not] using hnot
  obtain ⟨ns, hns, hbad⟩ := Filter.exists_seq_forall_of_frequently hfreq
  have hbad' (n : ℕ) : ∃ s ∈ Icc lo hi,
      ∃ y ∈ riemannianClosedBallOf (scaleMetric (c (ns n)) (hc (ns n)) (g 0)) (center (ns n)) R,
        eps ≤ f (ns n) s y := by
    have hh := hbad n
    push Not at hh
    exact hh
  choose s hs y hy hbadnorm using hbad'
  obtain ⟨w, hw, phi, hphi, hwlim⟩ := (isCompact_Icc.prod hK).tendsto_subseq
    (x := fun n => (s n, y n)) (fun n => ⟨hs n, hcontain (ns n) (hy n)⟩)
  let pick := ns ∘ phi
  have hpick : Tendsto pick atTop atTop := hns.comp hphi.tendsto_atTop
  have hslim : Tendsto (fun n => s (phi n)) atTop (𝓝 w.1) :=
    (continuous_fst.tendsto w).comp hwlim
  have hylim : Tendsto (fun n => y (phi n)) atTop (𝓝 w.2) :=
    (continuous_snd.tendsto w).comp hwlim
  have hwball := scaled_closedBall_mem_of_limit (g 0) (fun n => center (pick n))
    (fun n => y (phi n)) (hcenter.comp hpick) hylim (fun n => c (pick n))
    (fun n => hc (pick n)) hc₀ (hclim.comp hpick) R (fun n => hy (phi n))
  obtain ⟨V, hV, hwV, hVt, hgram, hA, hB⟩ := hregular w.2 hw.2
  have hsourcelim : Tendsto (fun n => t (pick n) + s (phi n) / Q (pick n)) atTop
      (𝓝 (t₀ + w.1 / Q₀)) := (htlim.comp hpick).add (hslim.div (hQlim.comp hpick) hQ₀.ne')
  have hmodellim : Tendsto (fun n => s (phi n) / c (pick n)) atTop (𝓝 (w.1 / c₀)) :=
    hslim.div (hclim.comp hpick) hc₀.ne'
  have hnorm := weighted_error_covariant_norm_tendsto_at_point g A B w.2 hV hwV hVt
    hgram hA hB (fun n => t (pick n) + s (phi n) / Q (pick n))
    (fun n => s (phi n) / c (pick n))
    (fun n => hsource (pick n) (s (phi n)) (hs (phi n)))
    (fun n => hmodel (pick n) (s (phi n)) (hs (phi n)))
    (hsource₀ w.1 hw.1) (hmodel₀ w.1 hw.1) hsourcelim hmodellim
    (fun n => c (pick n)) (fun n => alpha (pick n)) (fun n => beta (pick n))
    (fun n => hc (pick n)) hc₀ (hclim.comp hpick) (halim.comp hpick) (hblim.comp hpick)
    (fun n => y (phi n)) hylim order
  have hge := ge_of_tendsto hnorm (Filter.Eventually.of_forall (fun n => hbadnorm (phi n)))
  exact (not_le_of_gt (hstrict w.1 hw.1 w.2 hwball)) hge

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessStrictNorm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessRecenterConstruction.lean ======
section



set_option autoImplicit false
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}

private local instance recenterConstructionC1 : IsManifold I3 1 M :=
  IsManifold.of_le (n := ∞) (by decide)


theorem WindowedModelWitness.exists_recentered_strict_of_time_towers
    {eps kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness eps kappa S x t)
    (z : W.model.M) (t' : ℝ)
    (hc : 0 < W.model.S.scalar 0 z) (hQ : 0 < S.scalar t' (W.embedding z))
    (ht' : t' ∈ D.carrier)
    (hwindow : Icc (t' - (eps * S.scalar t' (W.embedding z))⁻¹) t' ⊆ D.carrier)
    (U : Set W.model.M) (hU : U ⊆ W.embedding.source)
    (hbuffer : riemannianClosedBallOf
      (scaleMetric (W.model.S.scalar 0 z) hc (W.model.S.base.metric 0)) z
      (modelRadius eps + 1) ⊆ W.embedding.source)
    (hcompare : riemannianClosedBallOf
      (scaleMetric (W.model.S.scalar 0 z) hc (W.model.S.base.metric 0)) z
      (modelRadius eps) ⊆ U)
    (A B : ℕ → ℝ → Tensor0SField (I := I3) (M := W.model.M) (n := ∞) 2)
    (hA₀ : ∀ s, ∀ y ∈ U, ∀ v : Fin 2 → TangentSpace I3 y,
      A 0 s y v = (S.base.metric s).inner (W.embedding y)
        (mfderiv I3 I3 W.embedding y (v 0)) (mfderiv I3 I3 W.embedding y (v 1)))
    (hB₀ : ∀ s, B 0 s = metricTensorField (W.model.S.base.metric s))
    (J L : Set ℝ)
    (hA : ∀ q s, s ∈ J → ∀ y,
      HasDerivWithinAt (fun r => A q r y) (A (q + 1) s y) J s)
    (hB : ∀ q s, s ∈ L → ∀ y,
      HasDerivWithinAt (fun r => B q r y) (B (q + 1) s y) L s)
    (hsourceMap : MapsTo (parabolicTime t' (S.scalar t' (W.embedding z))) (Icc (-modelDepth eps) 0) J)
    (hmodelMap : MapsTo (parabolicTime 0 (W.model.S.scalar 0 z)) (Icc (-modelDepth eps) 0) L)
    (hstrict : ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf
        (scaleMetric (W.model.S.scalar 0 z) hc (W.model.S.base.metric 0)) z (modelRadius eps),
        tensor02CovDerivNormWith (I := I3) a
          (rescaledTensorTimeTower A t' (S.scalar t' (W.embedding z)) b s -
            rescaledTensorTimeTower B 0 (W.model.S.scalar 0 z) b s)
          (rescaledMetric W.model.S 0 (W.model.S.scalar 0 z) hc s)
          (rescaledMetric W.model.S 0 (W.model.S.scalar 0 z) hc s) y < eps) :
    ∃ W' : WindowedModelWitness eps kappa S (W.embedding z) t',
      ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
        ∀ y ∈ riemannianClosedBallOf (W'.model.S.base.metric 0) W'.model.basepoint (modelRadius eps),
          tensor02CovDerivNormWith (I := I3) a (W'.comparison.jet b s)
            (W'.model.S.base.metric s) (W'.model.S.base.metric s) y < eps := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let P := curvatureNormalizedFlow W.model W.model_ancient.carrier_eq
    W.model_ancient.regular_eq 0 (W.model.S.scalar 0 z) hc
    (by change (0 : ℝ) ≤ 0; exact le_rfl) z
  have hP : IsAncientKappaSolution kappa P :=
    isAncientKappaSolution_curvatureNormalizedFlow W.model W.model_ancient
      0 _ hc (by change (0 : ℝ) ≤ 0; exact le_rfl) z rfl
  have hPbase : PointedFlowScalarAtBase P 1 :=
    curvatureNormalizedFlow_scalar_base W.model W.model_ancient.carrier_eq
      W.model_ancient.regular_eq 0 _ hc (by change (0 : ℝ) ≤ 0; exact le_rfl) z rfl
  let h := rescaledMetric W.model.S 0 (W.model.S.scalar 0 z) hc
  let g := rescaledMetric S t' (S.scalar t' (W.embedding z)) hQ
  let A' := rescaledTensorTimeTower A t' (S.scalar t' (W.embedding z))
  let B' := rescaledTensorTimeTower B 0 (W.model.S.scalar 0 z)
  let V := riemannianClosedBallOf (h 0) z (modelRadius eps)
  have hVU : V ⊆ U := by
    simpa only [V, h, rescaledMetric, parabolicTime_zero] using hcompare
  have hbuff : riemannianClosedBallOf (h 0) z (modelRadius eps + 1) ⊆ W.embedding.source := by
    simpa only [h, rescaledMetric, parabolicTime_zero] using hbuffer
  have hA'₀ (s : ℝ) (y : W.model.M) (hy : y ∈ V) (v : Fin 2 → TangentSpace I3 y) :
      A' 0 s y v = (g s).inner (W.embedding y)
        (mfderiv I3 I3 W.embedding y (v 0)) (mfderiv I3 I3 W.embedding y (v 1)) := by
    simp only [A', rescaledTensorTimeTower, pow_zero, mul_one, ContMDiffSection.coe_smul,
      Pi.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul, hA₀ _ y (hVU hy) v,
      g, rescaledMetric, scaleMetric_inner]
  have hB'₀ (s : ℝ) (y : W.model.M) (v : Fin 2 → TangentSpace I3 y) :
      B' 0 s y v = (h s).inner y (v 0) (v 1) := by
    simp only [B', rescaledTensorTimeTower, pow_zero, mul_one, ContMDiffSection.coe_smul,
      Pi.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul, hB₀, metricTensorField_apply,
      h, rescaledMetric, scaleMetric_inner]
  have hA' (q : ℕ) (s : ℝ) (hs : s ∈ Icc (-modelDepth eps) 0) (y : W.model.M) :
      HasDerivWithinAt (fun r => A' q r y) (A' (q + 1) s y) (Icc (-modelDepth eps) 0) s :=
    hasDerivWithinAt_rescaledTensorTimeTower A t' _ hsourceMap hA q s hs y
  have hB' (q : ℕ) (s : ℝ) (hs : s ∈ Icc (-modelDepth eps) 0) (y : W.model.M) :
      HasDerivWithinAt (fun r => B' q r y) (B' (q + 1) s y) (Icc (-modelDepth eps) 0) s :=
    hasDerivWithinAt_rescaledTensorTimeTower B 0 _ hmodelMap hB q s hs y
  have hbound (a b : ℕ) (hab : a + 2 * b ≤ modelOrder eps)
      (s : ℝ) (hs : s ∈ Icc (-modelDepth eps) 0) (y : W.model.M) (hy : y ∈ V) :
      tensor02CovDerivNormWith a (A' b s - B' b s) (h s) (h s) y ≤ eps := by
    have hy' : y ∈ riemannianClosedBallOf
        (scaleMetric (W.model.S.scalar 0 z) hc (W.model.S.base.metric 0)) z (modelRadius eps) := by
      simpa only [V, h, rescaledMetric, parabolicTime_zero] using hy
    exact (hstrict a b hab s hs y hy').le
  let C := metricComparisonOnOfGenuineTimeTowers h g W.embedding V (Icc (-modelDepth eps) 0)
    (uniqueDiffOn_Icc (neg_lt_zero.mpr (inv_pos.mpr W.eps_pos))) (modelOrder eps) eps
    A' B' hA'₀ hB'₀ (fun q s hs y _hy => hA' q s hs y)
    (fun q s hs y _hy => hB' q s hs y) hbound
  have hcomplete : RiemannianMetricComplete (I := I3) (h 0) := by
    refine ⟨?_⟩
    exact MetricComplete.complete (P.atTime 0) (hP.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
  have htime : (0 : ℝ) ∈ Icc (-modelDepth eps) 0 :=
    ⟨neg_nonpos.mpr (inv_nonneg.mpr W.eps_pos.le), le_rfl⟩
  obtain ⟨eta, heta, hcapture⟩ := MetricComparisonOn.exists_source_capture_reserve h g W.embedding z
    htime W.eps_pos W.eps_lt_one C
    (RiemannianMetricComplete.closedEBall_isCompact hcomplete z (modelRadius eps)) (hVU.trans hU)
  let W' : WindowedModelWitness eps kappa S (W.embedding z) t' := {
    eps_pos := W.eps_pos
    eps_lt_one := W.eps_lt_one
    time_mem := ht'
    scalar_pos := hQ
    window_mem := hwindow
    model := P
    model_ancient := hP
    model_scalar_base := hPbase
    embedding := W.embedding
    buffered_ball := hbuff
    base_map := rfl
    comparison := C
    source_capture := by
      intro q hq
      have hq' : q ∈ riemannianClosedBallOf (g 0) (W.embedding z) (modelRadius eps - 1 + eta) := by
        change riemannianEDistOf (g 0) (W.embedding z) q ≤ ENNReal.ofReal (modelRadius eps - 1 + eta)
        exact (le_of_lt hq).trans (ENNReal.ofReal_le_ofReal (by linarith))
      obtain ⟨y, hy, hyq⟩ := hcapture hq'
      exact ⟨y, hU (hVU hy), hyq⟩ }
  refine ⟨W', ?_⟩
  intro a b hab s hs y hy
  change y ∈ V at hy
  have hy' : y ∈ riemannianClosedBallOf
      (scaleMetric (W.model.S.scalar 0 z) hc (W.model.S.base.metric 0)) z (modelRadius eps) := by
    simpa only [V, h, rescaledMetric, parabolicTime_zero] using hy
  exact hstrict a b hab s hs y hy'

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessRecenterConstruction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessOriginalError.lean ======
section



set_option autoImplicit false
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}

private local instance originalErrorC1 : IsManifold I3 1 M :=
  IsManifold.of_le (n := ∞) (by decide)


theorem WindowedModelWitness.strict_original_error_of_time_towers
    {eps kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness eps kappa S x t)
    (A B : ℕ → ℝ → Tensor0SField (I := I3) (M := W.model.M) (n := ∞) 2)
    (U : Set W.model.M)
    (hball : riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint (modelRadius eps) ⊆ U)
    (hA₀ : ∀ s, ∀ y ∈ U, ∀ v : Fin 2 → TangentSpace I3 y,
      A 0 s y v = (S.base.metric s).inner (W.embedding y)
        (mfderiv I3 I3 W.embedding y (v 0)) (mfderiv I3 I3 W.embedding y (v 1)))
    (hB₀ : ∀ s, B 0 s = metricTensorField (W.model.S.base.metric s))
    (J L : Set ℝ)
    (hA : ∀ q s, s ∈ J → ∀ y,
      HasDerivWithinAt (fun r => A q r y) (A (q + 1) s y) J s)
    (hB : ∀ q s, s ∈ L → ∀ y,
      HasDerivWithinAt (fun r => B q r y) (B (q + 1) s y) L s)
    (hsourceMap : MapsTo (parabolicTime t (S.scalar t x)) (Icc (-modelDepth eps) 0) J)
    (hmodelSub : Icc (-modelDepth eps) 0 ⊆ L)
    (hstrict : ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint (modelRadius eps),
        tensor02CovDerivNormWith a (W.comparison.jet b s)
          (W.model.S.base.metric s) (W.model.S.base.metric s) y < eps) :
    ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint (modelRadius eps),
        tensor02CovDerivNormWith a
          ((S.scalar t x * (S.scalar t x)⁻¹ ^ b) • A b (t + s / S.scalar t x) - B b s)
          (W.model.S.base.metric s) (W.model.S.base.metric s) y < eps := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let A' := rescaledTensorTimeTower A t (S.scalar t x)
  have hJ : UniqueDiffOn ℝ (Icc (-modelDepth eps) 0) :=
    uniqueDiffOn_Icc (neg_lt_zero.mpr (inv_pos.mpr W.eps_pos))
  have hA' (q : ℕ) (s : ℝ) (hs : s ∈ Icc (-modelDepth eps) 0) (y : W.model.M) :
      HasDerivWithinAt (fun r => A' q r y) (A' (q + 1) s y) (Icc (-modelDepth eps) 0) s :=
    hasDerivWithinAt_rescaledTensorTimeTower A t _ hsourceMap hA q s hs y
  have hB' (q : ℕ) (s : ℝ) (hs : s ∈ Icc (-modelDepth eps) 0) (y : W.model.M) :
      HasDerivWithinAt (fun r => B q r y) (B (q + 1) s y) (Icc (-modelDepth eps) 0) s :=
    (hB q s (hmodelSub hs) y).mono hmodelSub
  have hzero (s : ℝ) (_hs : s ∈ Icc (-modelDepth eps) 0) (y : W.model.M)
      (hy : y ∈ riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint (modelRadius eps))
      (v : Fin 2 → TangentSpace I3 y) :
      W.comparison.pullback s y v - (W.model.S.base.metric s).inner y (v 0) (v 1) =
        A' 0 s y v - B 0 s y v := by
    rw [W.comparison.pullback_eq s y hy v]
    simp only [A', rescaledTensorTimeTower, pow_zero, mul_one, ContMDiffSection.coe_smul,
      Pi.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul, hA₀ _ y (hball hy) v,
      hB₀, metricTensorField_apply, rescaledMetric, scaleMetric_inner]
  have hjet := W.comparison.jet_eq_of_genuine_towers hJ A' B
    (fun q s hs y _hy => hA' q s hs y) (fun q s hs y _hy => hB' q s hs y) hzero
  have hcomplete : RiemannianMetricComplete (I := I3) (W.model.S.base.metric 0) := by
    refine ⟨?_⟩
    exact MetricComplete.complete (W.model.atTime 0)
      (W.model_ancient.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
  intro a b hab s hs y hy
  have heq := tensor02CovDerivNormWith_eq_on_riemannianClosedBall
    (W.model.S.base.metric 0) hcomplete W.model.basepoint
    (inv_pos.mpr (Real.sqrt_pos.mpr W.eps_pos))
    (W.model.S.base.metric s) (W.model.S.base.metric s)
    (W.comparison.jet b s) (A' b s - B b s) (fun z hz => hjet b s hs z hz) a hy
  change tensor02CovDerivNormWith a (A' b s - B b s)
    (W.model.S.base.metric s) (W.model.S.base.metric s) y < eps
  rw [← heq]
  exact hstrict a b hab s hs y hy

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessOriginalError.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessOpennessPreparation.lean ======
section



set_option autoImplicit false
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}

private local instance opennessPreparationC1 : IsManifold I3 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

omit [T2Space M] [SigmaCompactSpace M] in
theorem WindowedModelWitness.exists_common_source_slab
    {eps kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness eps kappa S x t)
    (hwindow : Icc (t - (eps * S.scalar t x)⁻¹) t ⊆ D.regular) :
    ∃ a c b : ℝ, a < c ∧ c < t - (eps * S.scalar t x)⁻¹ ∧ t < b ∧
      Icc a b ⊆ D.carrier ∧ Ioo a b ⊆ D.regular := by
  let lo := t - (eps * S.scalar t x)⁻¹
  have hlot : lo < t := sub_lt_self _ (inv_pos.mpr (mul_pos W.eps_pos W.scalar_pos))
  obtain ⟨a, ar, hlo, ha⟩ := D.exists_Icc_regular (hwindow ⟨le_rfl, hlot.le⟩)
  obtain ⟨bl, b, ht, hb⟩ := D.exists_Icc_regular (hwindow ⟨hlot.le, le_rfl⟩)
  have hreg : Icc a b ⊆ D.regular := by
    intro r hr
    by_cases hrl : r < lo
    · exact ha ⟨hr.1, (hrl.trans hlo.2).le⟩
    · by_cases hrt : r ≤ t
      · exact hwindow ⟨le_of_not_gt hrl, hrt⟩
      · exact hb ⟨(ht.1.trans (lt_of_not_ge hrt)).le, hr.2⟩
  refine ⟨a, (a + lo) / 2, b, ?_, ?_, ht.2, hreg.trans D.regular_subset, ?_⟩
  · linarith [hlo.1]
  · change (a + lo) / 2 < lo
    linarith [hlo.1]
  · exact Ioo_subset_Icc_self.trans hreg


theorem WindowedModelWitness.exists_common_raw_time_towers
    (hS : IsSolutionOn S) {eps kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness eps kappa S x t)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) :
    ∃ (U : TopologicalSpace.Opens W.model.M)
      (A B : ℕ → ℝ → Tensor0SField (I := I3) (M := W.model.M) (n := ∞) 2),
      riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint
        (modelRadius eps + 1) ⊆ U ∧ (U : Set W.model.M) ⊆ W.embedding.source ∧
      (∀ s, ∀ y ∈ U, ∀ v : Fin 2 → TangentSpace I3 y,
        A 0 s y v = (S.base.metric s).inner (W.embedding y)
          (mfderiv I3 I3 W.embedding y (v 0)) (mfderiv I3 I3 W.embedding y (v 1))) ∧
      (∀ s, B 0 s = metricTensorField (W.model.S.base.metric s)) ∧
      (∀ q s, s ∈ Icc c b → ∀ y,
        HasDerivWithinAt (fun r => A q r y) (A (q + 1) s y) (Icc c b) s) ∧
      (∀ q s, s ∈ Icc (-2 * modelDepth eps - 1) 0 → ∀ y,
        HasDerivWithinAt (fun r => B q r y) (B (q + 1) s y)
          (Icc (-2 * modelDepth eps - 1) 0) s) := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hcomplete : RiemannianMetricComplete (I := I3) (W.model.S.base.metric 0) := by
    refine ⟨?_⟩
    exact MetricComplete.complete (W.model.atTime 0)
      (W.model_ancient.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
  let K := riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint (modelRadius eps + 1)
  have hK : IsCompact K := RiemannianMetricComplete.closedEBall_isCompact hcomplete _ _
  obtain ⟨chi, hchi, _hcompact, hchiOne, hsupp, _hrange⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := I3) hK W.embedding.open_source W.buffered_ball
  obtain ⟨V, hV, hKV, hVone⟩ := mem_nhdsSet_iff_exists.mp hchiOne
  let U : TopologicalSpace.Opens W.model.M := ⟨V ∩ W.embedding.source, hV.inter W.embedding.open_source⟩
  have hKU : K ⊆ U := fun y hy => ⟨hKV hy, W.buffered_ball hy⟩
  have hU : (U : Set W.model.M) ⊆ W.embedding.source := fun _ hy => hy.2
  have hOne (y : W.model.M) (hy : y ∈ U) : chi y = 1 := hVone hy.1
  obtain ⟨A, hA₀, _hout, hA⟩ := exists_closedWindow_pullback_metric_time_tower S hS
    hac hcb hslab hreg W.embedding chi hchi hsupp
  have hdepth : 0 < modelDepth eps := inv_pos.mpr W.eps_pos
  have hmodelSlab : Icc (-2 * modelDepth eps - 2) 0 ⊆ ancientTimeInterval.carrier := by
    intro r hr
    exact hr.2
  have hmodelReg : Ioo (-2 * modelDepth eps - 2) 0 ⊆ ancientTimeInterval.regular := by
    intro r hr
    exact hr.2
  obtain ⟨B, hB₀, hB⟩ := exists_closedWindow_metric_time_fields W.model.S W.model.isSolution
    (a := -2 * modelDepth eps - 2) (c := -2 * modelDepth eps - 1) (b := 0)
    (by linarith) (by linarith) hmodelSlab hmodelReg
  refine ⟨U, A, B, hKU, hU, ?_, hB₀, hA, fun q s hs y => (hB q s hs y).2⟩
  intro s y hy v
  simpa only [hOne y hy, one_mul] using hA₀ s y (hU hy) v

omit [SigmaCompactSpace M] in
theorem WindowedModelWitness.eventually_admissible_recentering
    (hS : IsSolutionOn S) {eps kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness eps kappa S x t)
    {a c b : ℝ} (hac : a < c) (hclo : c < t - (eps * S.scalar t x)⁻¹) (htb : t < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) :
    ∀ᶠ q : M × ℝ in 𝓝 (x, t), q.1 ∈ W.embedding.target ∧
      ∃ hc : 0 < W.model.S.scalar 0 (W.embedding.symm q.1),
      ∃ _hQ : 0 < S.scalar q.2 q.1,
        riemannianClosedBallOf
          (scaleMetric (W.model.S.scalar 0 (W.embedding.symm q.1)) hc (W.model.S.base.metric 0))
          (W.embedding.symm q.1) (modelRadius eps + 1) ⊆ W.embedding.source ∧
        riemannianClosedBallOf
          (scaleMetric (W.model.S.scalar 0 (W.embedding.symm q.1)) hc (W.model.S.base.metric 0))
          (W.embedding.symm q.1) (modelRadius eps) ⊆
            riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint (modelRadius eps + 1) ∧
        q.2 ∈ D.carrier ∧ Icc (q.2 - (eps * S.scalar q.2 q.1)⁻¹) q.2 ⊆ D.regular ∧
        MapsTo (parabolicTime q.2 (S.scalar q.2 q.1)) (Icc (-modelDepth eps) 0) (Icc c b) ∧
        MapsTo (parabolicTime 0 (W.model.S.scalar 0 (W.embedding.symm q.1))) (Icc (-modelDepth eps) 0)
          (Icc (-2 * modelDepth eps - 1) 0) := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hdepth : 0 < modelDepth eps := inv_pos.mpr W.eps_pos
  have hR : 0 < modelRadius eps := inv_pos.mpr (Real.sqrt_pos.mpr W.eps_pos)
  have hback : t - (eps * S.scalar t x)⁻¹ < t :=
    sub_lt_self _ (inv_pos.mpr (mul_pos W.eps_pos W.scalar_pos))
  have htreg : t ∈ D.regular := hreg ⟨(hac.trans hclo).trans hback, htb⟩
  have hcar : D.carrier ×ˢ (Set.univ : Set M) ∈ 𝓝 (t, x) :=
    Filter.mem_of_superset ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨htreg, mem_univ x⟩)
      (fun q hq => ⟨D.regular_subset hq.1, hq.2⟩)
  have hScalarAt : ContinuousAt (fun q : ℝ × M => S.scalar q.1 q.2) (t, x) :=
    (hS.scalarCont (t, x) ⟨W.time_mem, mem_univ x⟩).continuousAt hcar
  have hswap : Continuous (fun q : M × ℝ => (q.2, q.1)) :=
    continuous_snd.prodMk continuous_fst
  have hQlim : Tendsto (fun q : M × ℝ => S.scalar q.2 q.1) (𝓝 (x, t)) (𝓝 (S.scalar t x)) := by
    exact Filter.Tendsto.comp (g := fun q : ℝ × M => S.scalar q.1 q.2)
      (f := fun q : M × ℝ => (q.2, q.1)) hScalarAt (hswap.tendsto (x, t))
  have hLowLim : Tendsto (fun q : M × ℝ => q.2 - (eps * S.scalar q.2 q.1)⁻¹)
      (𝓝 (x, t)) (𝓝 (t - (eps * S.scalar t x)⁻¹)) :=
    (continuous_snd.tendsto (x, t)).sub
      ((tendsto_const_nhds.mul hQlim).inv₀ (mul_ne_zero W.eps_pos.ne' W.scalar_pos.ne'))
  have hp : W.model.basepoint ∈ W.embedding.source := by
    apply W.buffered_ball
    change riemannianEDistOf (W.model.S.base.metric 0) W.model.basepoint W.model.basepoint ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  have hx : x ∈ W.embedding.target := by
    simpa only [W.base_map] using W.embedding.map_source' hp
  have hinv : W.embedding.symm x = W.model.basepoint :=
    (congrArg (W.embedding.symm : M → W.model.M) W.base_map.symm).trans (W.embedding.left_inv' hp)
  have hInvLim : Tendsto (fun q : M × ℝ => W.embedding.symm q.1) (𝓝 (x, t)) (𝓝 W.model.basepoint) := by
    have hh := (W.embedding.symm.contMDiffOn_toFun.continuousOn.continuousAt
      (W.embedding.open_target.mem_nhds hx)).tendsto.comp (continuous_fst.tendsto (x, t))
    rw [hinv] at hh
    exact hh
  have hscalar : ContinuousAt (fun z => W.model.S.scalar 0 z) W.model.basepoint :=
    (metricScalar_smooth (W.model.S.base.metric 0)).continuous.continuousAt
  have hcone : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  have hcLim : Tendsto (fun q : M × ℝ => W.model.S.scalar 0 (W.embedding.symm q.1))
      (𝓝 (x, t)) (𝓝 (1 : ℝ)) := by
    have hh := hscalar.tendsto.comp hInvLim
    rw [hcone] at hh
    exact hh
  have hcomplete : RiemannianMetricComplete (I := I3) (W.model.S.base.metric 0) := by
    refine ⟨?_⟩
    exact MetricComplete.complete (W.model.atTime 0)
      (W.model_ancient.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
  have hBuff := eventually_scaled_closedBall_subset (W.model.S.base.metric 0) hcomplete
    W.model.basepoint (show 0 ≤ modelRadius eps + 1 by linarith) W.embedding.open_source
    W.buffered_ball (fun z => W.model.S.scalar 0 z) hscalar hcone
  have hOldSmall : riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint (modelRadius eps) ⊆
      riemannianBallOf (W.model.S.base.metric 0) W.model.basepoint (modelRadius eps + 1) := by
    intro y hy
    have hyR : riemannianEDistOf (W.model.S.base.metric 0) W.model.basepoint y ≤
        ENNReal.ofReal (modelRadius eps) := hy
    exact hyR.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < modelRadius eps + 1)).mpr
      (by linarith : modelRadius eps < modelRadius eps + 1))
  have hCmp := eventually_scaled_closedBall_subset (W.model.S.base.metric 0) hcomplete
    W.model.basepoint hR.le (isOpen_lt (continuous_riemannianEDist (W.model.S.base.metric 0)
      W.model.basepoint) continuous_const) hOldSmall (fun z => W.model.S.scalar 0 z) hscalar hcone
  filter_upwards [(continuous_fst.tendsto (x, t)).eventually (W.embedding.open_target.mem_nhds hx),
    hQlim.eventually (Ioi_mem_nhds W.scalar_pos), hLowLim.eventually (Ioi_mem_nhds hclo),
    (continuous_snd.tendsto (x, t)).eventually (Iio_mem_nhds htb),
    hcLim.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    hInvLim.eventually hBuff, hInvLim.eventually hCmp] with q hqt hqpos hlo hhi hcHalf hb hcball
  obtain ⟨hc, hbuff⟩ := hb
  obtain ⟨_hc', hcmp⟩ := hcball
  refine ⟨hqt, hc, hqpos, hbuff, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    change riemannianEDistOf (W.model.S.base.metric 0) W.model.basepoint y ≤ ENNReal.ofReal (modelRadius eps + 1)
    exact (hcmp hy).le
  · have hbackq := sub_lt_self q.2 (inv_pos.mpr (mul_pos W.eps_pos hqpos))
    exact hslab ⟨((hac.trans hlo).trans hbackq).le, hhi.le⟩
  · intro r hr
    exact hreg ⟨(hac.trans hlo).trans_le hr.1, hr.2.trans_lt hhi⟩
  · intro s hs
    have hl : q.2 - (eps * S.scalar q.2 q.1)⁻¹ ≤ parabolicTime q.2 (S.scalar q.2 q.1) s := by
      simpa only [parabolicTime, modelDepth, div_eq_mul_inv, mul_inv, neg_mul, sub_eq_add_neg, add_comm] using
        add_le_add_left (div_le_div_of_nonneg_right hs.1 hqpos.le) q.2
    have hu : parabolicTime q.2 (S.scalar q.2 q.1) s ≤ q.2 := by
      exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs.2 hqpos.le)
    exact ⟨hlo.le.trans hl, hu.trans hhi.le⟩
  · intro s hs
    simp only [parabolicTime, zero_add, mem_Icc]
    constructor
    · apply (le_div_iff₀ hc).mpr
      have hm := mul_le_mul_of_nonneg_left hcHalf.le (show 0 ≤ 2 * modelDepth eps + 1 by linarith)
      nlinarith [hs.1]
    · exact div_nonpos_of_nonpos_of_nonneg hs.2 hc.le

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessOpennessPreparation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessStrictStability.lean ======
section



set_option autoImplicit false
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := I3) (M := M) D}

private local instance strictStabilityC1 : IsManifold I3 1 M :=
  IsManifold.of_le (n := ∞) (by decide)


theorem WindowedModelWitness.eventually_strict_of_regular_window
    (hS : IsSolutionOn S) {eps kappa : ℝ} {x : M} {t : ℝ}
    (W : WindowedModelWitness eps kappa S x t)
    (hwindow : Icc (t - (eps * S.scalar t x)⁻¹) t ⊆ D.regular)
    (hstrict : ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
      ∀ y ∈ riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint (modelRadius eps),
        tensor02CovDerivNormWith a (W.comparison.jet b s)
          (W.model.S.base.metric s) (W.model.S.base.metric s) y < eps) :
    ∀ᶠ q : M × ℝ in 𝓝 (x, t),
      Icc (q.2 - (eps * S.scalar q.2 q.1)⁻¹) q.2 ⊆ D.regular ∧
      ∃ W' : WindowedModelWitness eps kappa S q.1 q.2,
        ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
          ∀ y ∈ riemannianClosedBallOf (W'.model.S.base.metric 0) W'.model.basepoint (modelRadius eps),
            tensor02CovDerivNormWith a (W'.comparison.jet b s)
              (W'.model.S.base.metric s) (W'.model.S.base.metric s) y < eps := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I3 M
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let Good (q : M × ℝ) : Prop :=
    Icc (q.2 - (eps * S.scalar q.2 q.1)⁻¹) q.2 ⊆ D.regular ∧
    ∃ W' : WindowedModelWitness eps kappa S q.1 q.2,
      ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
        ∀ y ∈ riemannianClosedBallOf (W'.model.S.base.metric 0) W'.model.basepoint (modelRadius eps),
          tensor02CovDerivNormWith a (W'.comparison.jet b s)
            (W'.model.S.base.metric s) (W'.model.S.base.metric s) y < eps
  change ∀ᶠ q in 𝓝 (x, t), Good q
  obtain ⟨a, c, b, hac, hclo, htb, hslab, hreg⟩ := W.exists_common_source_slab hwindow
  have hback : t - (eps * S.scalar t x)⁻¹ < t :=
    sub_lt_self _ (inv_pos.mpr (mul_pos W.eps_pos W.scalar_pos))
  have hcb : c < b := (hclo.trans hback).trans htb
  let J := Icc c b
  let L := Icc (-2 * modelDepth eps - 1) 0
  let K := riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint (modelRadius eps + 1)
  obtain ⟨U, A, B, hKU, hU, hA₀, hB₀, hA, hB⟩ :=
    W.exists_common_raw_time_towers hS hac hcb hslab hreg
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 U.isOpen)
  have hvalid := W.eventually_admissible_recentering hS hac hclo htb hslab hreg
  obtain ⟨hx, hc₀, _hQ₀, _hbuff₀, _hcmp₀, _ht₀, _hwin₀, hSource₀, hModel₀⟩ := hvalid.self_of_nhds
  have hp : W.model.basepoint ∈ W.embedding.source := by
    apply W.buffered_ball
    change riemannianEDistOf (W.model.S.base.metric 0) W.model.basepoint W.model.basepoint ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  have hinv : W.embedding.symm x = W.model.basepoint :=
    (congrArg (W.embedding.symm : M → W.model.M) W.base_map.symm).trans (W.embedding.left_inv' hp)
  have hcone : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  have hmodelSub : Icc (-modelDepth eps) 0 ⊆ L := by
    intro s hs
    simpa only [hinv, hcone, parabolicTime, zero_add, div_one] using hModel₀ hs
  have hsmallU : riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint (modelRadius eps) ⊆ U :=
    (riemannianClosedBallOf_mono _ _ (le_add_of_nonneg_right zero_le_one)).trans hKU
  have hOld := W.strict_original_error_of_time_towers A B U hsmallU hA₀ hB₀ J L
    hA hB hSource₀ hmodelSub hstrict
  have hcomplete : RiemannianMetricComplete (I := I3) (W.model.S.base.metric 0) := by
    refine ⟨?_⟩
    exact MetricComplete.complete (W.model.atTime 0)
      (W.model_ancient.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
  have hK : IsCompact K := RiemannianMetricComplete.closedEBall_isCompact hcomplete _ _
  have hdepth : 0 < modelDepth eps := inv_pos.mpr W.eps_pos
  have hmodelSlab : Icc (-2 * modelDepth eps - 2) 0 ⊆ ancientTimeInterval.carrier := fun _ hr => hr.2
  have hmodelReg : Ioo (-2 * modelDepth eps - 2) 0 ⊆ ancientTimeInterval.regular := fun _ hr => hr.2
  let F := PartialDiffeomorph.refl (I := I3) W.model.M
  have hBzero (s : ℝ) (y : W.model.M) (_hy : y ∈ U) (v : Fin 2 → TangentSpace I3 y) :
      B 0 s y v = (W.model.S.base.metric s).inner (F y)
        (mfderiv I3 I3 F y (v 0)) (mfderiv I3 I3 F y (v 1)) := by
    change B 0 s y v = (W.model.S.base.metric s).inner y
      (mfderiv I3 I3 (id : W.model.M → W.model.M) y (v 0))
      (mfderiv I3 I3 (id : W.model.M → W.model.M) y (v 1))
    simp only [hB₀, metricTensorField_apply, mfderiv_id, ContinuousLinearMap.id_apply]
  have hAreg := partial_pullback_time_tower_contDiffOn_closed S hS hac hcb hslab hreg
    W.embedding U hU A hA₀ (fun q s hs y _hy => hA q s hs y)
  have hBreg := partial_pullback_time_tower_contDiffOn_closed W.model.S W.model.isSolution
    (a := -2 * modelDepth eps - 2) (c := -2 * modelDepth eps - 1) (b := 0)
    (by linarith) (by linarith) hmodelSlab hmodelReg F U (Set.subset_univ _) B hBzero
    (fun q s hs y _hy => hB q s hs y)
  have hscaleOne (g : SmoothRiemannianMetric I3 W.model.M) : scaleMetric 1 zero_lt_one g = g :=
    SmoothRiemannianMetric.ext_inner (fun y v w => by simp only [scaleMetric_inner, one_mul])
  by_contra hnot
  have hfreq : ∃ᶠ q in 𝓝 (x, t), ¬ Good q := by
    simpa only [Filter.Frequently, not_not] using hnot
  obtain ⟨q, hq, hbad⟩ := Filter.exists_seq_forall_of_frequently (hfreq.and_eventually hvalid)
  choose hc hQ hbuff hcmp htime hwindow' hsourceMap hmodelMap using fun n => (hbad n).2.2
  let center (n : ℕ) := W.embedding.symm (q n).1
  let time (n : ℕ) := (q n).2
  let Q (n : ℕ) := S.scalar (q n).2 (q n).1
  let C (n : ℕ) := W.model.S.scalar 0 (center n)
  have htimeLim : Tendsto time atTop (𝓝 t) := (continuous_snd.tendsto (x, t)).comp hq
  have hcenterLim : Tendsto center atTop (𝓝 W.model.basepoint) := by
    have hh := (W.embedding.symm.contMDiffOn_toFun.continuousOn.continuousAt
      (W.embedding.open_target.mem_nhds hx)).tendsto.comp ((continuous_fst.tendsto (x, t)).comp hq)
    rw [hinv] at hh
    exact hh
  have hswap : Continuous (fun z : M × ℝ => (z.2, z.1)) :=
    continuous_snd.prodMk continuous_fst
  have hwithin : Tendsto (fun n => ((q n).2, (q n).1)) atTop
      (𝓝[D.carrier ×ˢ (Set.univ : Set M)] (t, x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hswap.tendsto (x, t)).comp hq,
      Filter.Eventually.of_forall (fun n => ⟨htime n, mem_univ _⟩)⟩
  have hQlim : Tendsto Q atTop (𝓝 (S.scalar t x)) :=
    Filter.Tendsto.comp (g := fun z : ℝ × M => S.scalar z.1 z.2)
      (f := fun n => ((q n).2, (q n).1))
      (hS.scalarCont (t, x) ⟨W.time_mem, mem_univ x⟩) hwithin
  have hClim : Tendsto C atTop (𝓝 (1 : ℝ)) := by
    have hscalar : ContinuousAt (fun z => W.model.S.scalar 0 z) W.model.basepoint :=
      (metricScalar_smooth (W.model.S.base.metric 0)).continuous.continuousAt
    have hh := hscalar.tendsto.comp hcenterLim
    rw [hcone] at hh
    exact hh
  have hpair (i j : ℕ) (hij : i + 2 * j ≤ modelOrder eps) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (-modelDepth eps) 0,
        ∀ y ∈ riemannianClosedBallOf (scaleMetric (C n) (hc n) (W.model.S.base.metric 0)) (center n) (modelRadius eps),
          tensor02CovDerivNormWith i
            (rescaledTensorTimeTower A (time n) (Q n) j s - rescaledTensorTimeTower B 0 (C n) j s)
            (rescaledMetric W.model.S 0 (C n) (hc n) s)
            (rescaledMetric W.model.S 0 (C n) (hc n) s) y < eps := by
    have hAlpha : Tendsto (fun n => Q n * (Q n)⁻¹ ^ j) atTop
        (𝓝 (S.scalar t x * (S.scalar t x)⁻¹ ^ j)) := hQlim.mul ((hQlim.inv₀ W.scalar_pos.ne').pow j)
    have hBeta : Tendsto (fun n => C n * (C n)⁻¹ ^ j) atTop (𝓝 (1 : ℝ)) := by
      simpa only [inv_one, one_pow, one_mul] using hClim.mul ((hClim.inv₀ one_ne_zero).pow j)
    have hh := eventually_strict_weighted_error_norm_on_scaled_ball
      (fun s => W.model.S.base.metric s) (A j) (B j) W.model.basepoint (modelRadius eps) hK
      (fun y hy => by
        obtain ⟨V₁, hV₁, hp₁, ht₁, hAc⟩ := hAreg (⟨y, hKU hy⟩ : U)
        obtain ⟨V₂, hV₂, hp₂, _ht₂, hBc⟩ := hBreg (⟨y, hKU hy⟩ : U)
        obtain ⟨V₃, hV₃, hp₃, _ht₃, hgc⟩ := solution_chartGram_contDiffOn_closed
          W.model.S W.model.isSolution (a := -2 * modelDepth eps - 2)
          (c := -2 * modelDepth eps - 1) (b := 0) (by linarith) (by linarith) hmodelSlab hmodelReg y
        refine ⟨V₁ ∩ (V₂ ∩ V₃), hV₁.inter (hV₂.inter hV₃), ⟨hp₁, hp₂, hp₃⟩,
          (fun z hz => ht₁ hz.1), ?_, ?_, ?_⟩
        · intro r s
          exact (hgc r s).mono (Set.prod_mono Subset.rfl (fun z hz => hz.2.2))
        · intro slots
          exact (hAc j slots).mono (Set.prod_mono Subset.rfl (fun z hz => hz.1))
        · intro slots
          exact (hBc j slots).mono (Set.prod_mono Subset.rfl (fun z hz => hz.2.1)))
      center hcenterLim time Q C (fun n => Q n * (Q n)⁻¹ ^ j) (fun n => C n * (C n)⁻¹ ^ j)
      W.scalar_pos hc zero_lt_one htimeLim hQlim hClim hAlpha hBeta i hcmp
      (fun n s hs => hsourceMap n hs)
      (fun n s hs => by simpa only [parabolicTime, zero_add] using hmodelMap n hs)
      (fun s hs => hSource₀ hs)
      (fun s hs => by simpa only [div_one] using hmodelSub hs)
      (fun s hs y hy => by
        have hy' : y ∈ riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint (modelRadius eps) := by
          simpa only [hscaleOne] using hy
        simpa only [div_one, one_smul, hscaleOne] using hOld i j hij s hs y hy')
    simpa only [rescaledTensorTimeTower, rescaledMetric, parabolicTime, zero_add] using hh
  have hfinite : {ij : ℕ × ℕ | ij.1 + 2 * ij.2 ≤ modelOrder eps}.Finite := by
    apply ((Finset.range (modelOrder eps + 1)).product (Finset.range (modelOrder eps + 1))).finite_toSet.subset
    intro ij hij
    change ij.1 + 2 * ij.2 ≤ modelOrder eps at hij
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hall := (Filter.eventually_all_finite hfinite).mpr (fun ij hij => hpair ij.1 ij.2 hij)
  obtain ⟨n, hn⟩ := hall.exists
  have hright : W.embedding (center n) = (q n).1 := W.embedding.right_inv' (hbad n).2.1
  have hnew := W.exists_recentered_strict_of_time_towers (center n) (time n) (hc n)
    (by simpa only [hright] using hQ n) (htime n)
    (by simpa only [hright] using (hwindow' n).trans D.regular_subset)
    U hU (hbuff n) ((hcmp n).trans hKU) A B hA₀ hB₀ J L hA hB
    (by simpa only [hright] using hsourceMap n) (hmodelMap n)
    (fun i j hij s hs y hy => by
      have hh := hn (i, j) hij s hs y hy
      simpa only [hright] using hh)
  apply (hbad n).1
  refine ⟨hwindow' n, ?_⟩
  rw [hright] at hnew
  exact hnew


theorem isOpen_setOf_regular_strict_model_witness (hS : IsSolutionOn S) (eps kappa : ℝ) :
    IsOpen {q : M × ℝ |
      Icc (q.2 - (eps * S.scalar q.2 q.1)⁻¹) q.2 ⊆ D.regular ∧
      ∃ W : WindowedModelWitness eps kappa S q.1 q.2,
        ∀ a b, a + 2 * b ≤ modelOrder eps → ∀ s ∈ Icc (-modelDepth eps) 0,
          ∀ y ∈ riemannianClosedBallOf (W.model.S.base.metric 0) W.model.basepoint (modelRadius eps),
            tensor02CovDerivNormWith a (W.comparison.jet b s)
              (W.model.S.base.metric s) (W.model.S.base.metric s) y < eps} := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  obtain ⟨hwindow, W, hstrict⟩ := hq
  exact W.eventually_strict_of_regular_window hS hwindow hstrict

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/WitnessStrictStability.lean ======
