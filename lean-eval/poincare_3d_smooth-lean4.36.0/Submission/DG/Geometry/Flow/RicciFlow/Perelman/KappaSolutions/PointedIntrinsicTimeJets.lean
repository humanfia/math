-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniformCovariantTensorNorm.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedUniformSpatialJets.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniformOrdinaryMetricJets.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/LocalExtensionUniformTimeJets.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedUniformTimeJets.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedIntrinsicTimeJets.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Metric.UniformTensorNorm
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedChartJetBounds
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedUniformMetricTime
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Metric.Endpoint.UniformCoordinateJets
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Metric.UniformTimeJetConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryMetricJetConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Restriction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OpenChartTimeJets
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.LocalPullback
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CompactPointedChartControl
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedMetricErrorJets

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniformCovariantTensorNorm.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

private local instance uniformCovTensorC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)


omit [BoundarylessManifold I M] in
theorem uniform_tensor02_covariant_norm_on_compact_closedWindow {D : RealTimeInterval}
    (L : SolutionOn (I := I) (M := M) D) (hL : IsSolutionOn L)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Icc c b)
    (A : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2) (p : M)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    (hcoord : ∀ slots : Fin 2 → CoordinateIdx (𝕜 := ℝ) E,
      ∀ K : Set E, IsCompact K → K ⊆ U → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ r (fun z => A n t ((extChartAt I p).symm z)
          (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y‖ ≤ ε)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      tensor02CovDerivNormWith (I := I) r (A n t) (L.base.metric t) (L.base.metric t)
        ((extChartAt I p).symm y) ≤ ε := by
  exact uniform_tensor02_covariant_norm_on_compact_time_of_closed_interval
    L hL hac hcb hslab hregular hJ hJb A p hU hUt hcoord hK hKU r

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniformCovariantTensorNorm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedUniformSpatialJets.lean ======
section



set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Tensor.Coordinates
open Bundle Filter Set
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance spatialUniformTopology {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
private local instance spatialUniformCharted {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
private local instance spatialUniformSmooth {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
private local instance spatialUniformC1 {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance spatialUniformT2 {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2
private local instance spatialUniformSigma {D : RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact

private local instance spatialUniformMetricTopology
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) : TopologicalSpace P.M := P.topology
private local instance spatialUniformMetricCharted
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) : ChartedSpace H P.M := P.charted
private local instance spatialUniformMetricSmooth
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I ∞ P.M := P.smooth

variable {X : PointedFlowSeq.{u, uE, uH} (I := I)}
  {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
  (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
  {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
  (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
  (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop,
    ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
    ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
      (G i t).inner x v w = ((X.term (phi i)).S.base.metric t).inner (Phi.map i x)
        (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w))
  {a : ℝ}
  (hconv : ∀ t ∈ Icc a 0,
    ∃ C : MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
      ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData
        (I := I) (Phi.atTime (L := L) t) k)

include hsource hG hconv


theorem pointed_extension_inner_uniform_on_closed_time
    (ha : a ≤ 0) (x : L.M) (v w : TangentSpace I x) :
    TendstoUniformlyOn (fun i t => (G i t).inner x v w)
      (fun t => (L.S.base.metric t).inner x v w) atTop (Icc a 0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let S : ℝ := (L.S.base.metric 0).inner x (v + w) (v + w) +
    (L.S.base.metric 0).inner x v v + (L.S.base.metric 0).inner x w w
  have hnonneg (z : TangentSpace I x) : 0 ≤ (L.S.base.metric 0).inner x z z := by
    by_cases hz : z = 0
    · subst z
      simp
    · exact ((L.S.base.metric 0).pos x z hz).le
  have hS : 0 ≤ S := add_nonneg (add_nonneg (hnonneg (v + w)) (hnonneg v)) (hnonneg w)
  let δ : ℝ := ε / (S + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsmall : δ * S < ε := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < S + 1)]
    nlinarith
  filter_upwards [pointed_metric_quadratic_uniform_on_closed_time
    Phi hsource ha {x} isCompact_singleton hconv δ hδ, hG {x} isCompact_singleton]
    with i hi hGi
  obtain ⟨U, _hU, hKU, _hUsource, hpair⟩ := hGi
  intro t ht
  have hquad (z : TangentSpace I x) :
      |(G i t).inner x z z - (L.S.base.metric t).inner x z z| ≤
        δ * (L.S.base.metric 0).inner x z z := by
    rw [hpair t x (hKU (mem_singleton x)) z z]
    exact hi.2 t ht x (mem_singleton x) z
  have huv := abs_le.mp (hquad (v + w))
  have hv := abs_le.mp (hquad v)
  have hw := abs_le.mp (hquad w)
  rw [metric_add_self (G i t) x v w, metric_add_self (L.S.base.metric t) x v w] at huv
  have hbound : |(G i t).inner x v w - (L.S.base.metric t).inner x v w| ≤ δ * S := by
    rw [abs_le]
    dsimp only [S]
    constructor <;> nlinarith [mul_nonneg hδ.le hS]
  simpa only [Real.dist_eq, abs_sub_comm] using hbound.trans_lt hsmall


theorem pointed_spatial_jets_uniform_on_closed_time
    (hdim : Module.finrank ℝ E = 3)
    (hnormalized : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (hcomplete : MetricComplete (I := I) (L.atTime (I := I) 0))
    (ha : a < 0) (A : ℝ) (hA : 0 ≤ A) (x₀ : L.M)
    (j k : Fin (Module.finrank ℝ E))
    {U : Set E} (hU : IsOpen U) (hchart : U ⊆ (extChartAt I x₀).target)
    (hball : ∀ y ∈ U, (extChartAt I x₀).symm y ∈
      riemannianClosedBallOf (I := I) (L.S.base.metric 0) L.basepoint A)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc a 0, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (chartGramOnE (I := I) (G i t) x₀ j k) y -
        iteratedFDeriv ℝ r (chartGramOnE (I := I) (L.S.base.metric t) x₀ j k) y‖ ≤ ε := by
  obtain ⟨C0, hc0⟩ := hconv 0 ⟨ha.le, le_rfl⟩
  obtain ⟨Ca, hca⟩ := hconv a ⟨le_rfl, ha.le⟩
  apply uniform_spatial_jets_on_compact_time_of_local_bounds hU isCompact_Icc
    (fun i t => chartGramOnE (I := I) (G i t) x₀ j k)
    (fun t => chartGramOnE (I := I) (L.S.base.metric t) x₀ j k)
    (fun i t _ => (chartGramOnE_contDiffOn (I := I) (G i t) x₀ j k).mono hchart)
    (fun t _ => (chartGramOnE_contDiffOn (I := I) (L.S.base.metric t) x₀ j k).mono hchart)
    ?_ ?_ ?_ hK hKU r
  · intro y _hy
    change ContinuousOn (fun t => (L.S.base.metric t).inner ((extChartAt I x₀).symm y)
      (chartBasisVecFiber (I := I) x₀ j ((extChartAt I x₀).symm y))
      (chartBasisVecFiber (I := I) x₀ k ((extChartAt I x₀).symm y))) (Icc a 0)
    apply (L.isSolution.smoothMetric.coeff_cont _ _ _).mono
    intro t ht
    rw [(hsource 0).carrier_eq]
    exact ht.2
  · intro q K' hK' hK'U
    let Kc : Set L.M := (extChartAt I x₀).symm '' K'
    have hKc : IsCompact Kc := hK'.image_of_continuousOn
      ((continuousOn_extChartAt_symm (I := I) x₀).mono (hK'U.trans hchart))
    have hKcChart : Kc ⊆ (chartAt H x₀).source := by
      rintro _ ⟨y, hy, rfl⟩
      have hs := (extChartAt I x₀).map_target (hchart (hK'U hy))
      rwa [extChartAt_source_eq_chartAt_source] at hs
    have hKcBall : Kc ⊆ riemannianClosedBallOf (I := I)
        (L.S.base.metric 0) L.basepoint A := by
      rintro _ ⟨y, hy, rfl⟩
      exact hball y (hK'U hy)
    obtain ⟨B, _hB, hbdd⟩ := exists_pointed_uniform_chart_jet_bound
      hdim Phi hsource hnormalized hcomplete G hG ha C0 hc0 Ca hca
      A hA x₀ hKc hKcChart hKcBall q
    refine ⟨B, ?_⟩
    filter_upwards [hbdd] with i hi
    intro t ht y hy
    have h := hi t ht ((extChartAt I x₀).symm y) (mem_image_of_mem _ hy) j k
    simpa only [(extChartAt I x₀).right_inv (hchart (hK'U hy))] using h
  · intro y _hy
    exact pointed_extension_inner_uniform_on_closed_time Phi hsource G hG hconv ha.le
      ((extChartAt I x₀).symm y)
      (chartBasisVecFiber (I := I) x₀ j ((extChartAt I x₀).symm y))
      (chartBasisVecFiber (I := I) x₀ k ((extChartAt I x₀).symm y))

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedUniformSpatialJets.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniformOrdinaryMetricJets.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

private local instance uniformOrdinaryC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)


omit [BoundarylessManifold I M] in
theorem uniform_metric_time_jets_on_compact_closedWindow
    {D : ℕ → RealTimeInterval} {D₀ : RealTimeInterval}
    (S : (n : ℕ) → SolutionOn (I := I) (M := M) (D n)) (hS : ∀ n, IsSolutionOn (S n))
    (S₀ : SolutionOn (I := I) (M := M) D₀) (hS₀ : IsSolutionOn S₀)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : ∀ n, Icc a b ⊆ (D n).carrier) (hregular : ∀ n, Ioo a b ⊆ (D n).regular)
    (hslab₀ : Icc a b ⊆ D₀.carrier) (hregular₀ : Ioo a b ⊆ D₀.regular)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Icc c b) (p : M)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), ∀ K : Set E, IsCompact K → K ⊆ U →
      ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ r (chartGramOnE (I := I) ((S n).base.metric t) p i j) y -
          iteratedFDeriv ℝ r (chartGramOnE (I := I) (S₀.base.metric t) p i j) y‖ ≤ ε)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q
            (fun s => metricTensorField ((S n).base.metric s) ((extChartAt I p).symm z)) (Icc c b) t)
            (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y -
        iteratedFDeriv ℝ r (fun z =>
          (iteratedDerivWithin q
            (fun s => metricTensorField (S₀.base.metric s) ((extChartAt I p).symm z)) (Icc c b) t)
            (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))) y‖ ≤ ε := by
  let D' := RealTimeInterval.closed a b (hac.trans hcb).le
  exact uniform_ordinary_metric_jets_on_compact_time_of_closed_interval
    (fun n => (S n).timeRestrict D')
    (fun n => isSolutionOn_timeRestrict (hS n) (hslab n) (hregular n))
    (S₀.timeRestrict D') (isSolutionOn_timeRestrict hS₀ hslab₀ hregular₀)
    hac hcb rfl Subset.rfl hJ hJb p hU hUt hgram hK hKU r q slots

end Geometry
end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/UniformOrdinaryMetricJets.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/LocalExtensionUniformTimeJets.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Tensor.Coordinates
open Bundle Filter Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

private local instance localExtensionC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
private local instance localExtensionC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
private theorem ambient_time_jet_eq_in_restricted_chart
    (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
    {D : RealTimeInterval} (T : SolutionOn (I := I) (M := V) D) (hT : IsSolutionOn T)
    {b t : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b) (ht : t ≤ b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hmetric : ∀ s, T.base.metric s = (g s).restrictOpen (I := I) V)
    (B : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hBzero : ∀ s, B 0 s = metricTensorField (g s))
    (hB : ∀ q s, s ≤ b → ∀ x : M,
      HasDerivWithinAt (fun u => B q u x) (B (q + 1) s x) (Iic b) s)
    (p : V) {y : E} (hy : y ∈ (extChartAt I p).target) (q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    B q t ((extChartAt I (p : M)).symm y)
      (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm y)) =
    (iteratedDerivWithin q
      (fun s => metricTensorField (T.base.metric s) ((extChartAt I p).symm y)) (Iic b) t)
      (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y)) := by
  let x : V := (extChartAt I p).symm y
  have hx : (x : M) ∈ (chartAt H (p : M)).source := by
    have hz := (extChartAt I p).map_target hy
    rw [extChartAt_source_eq_chartAt_source (I := I), TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source] at hz
    exact hz
  have hh := ambient_time_jet_chart_eq_local V T hT hcarrier hregular ht g hmetric B hBzero hB
    p x hx q slots
  have hval := extChartAt_opens_symm_coe V p hy
  have heq := congrArg (fun z : M => B q t z
    (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) z)) hval
  exact heq.symm.trans hh


theorem local_extensions_uniform_mixed_coordinate_jets
    (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
    {D : RealTimeInterval} (T : ℕ → SolutionOn (I := I) (M := V) D)
    (hT : ∀ n, IsSolutionOn (T n))
    (L : SolutionOn (I := I) (M := M) D) (hL : IsSolutionOn L)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M)
    (hmetric : ∀ n s, (T n).base.metric s = (G n s).restrictOpen (I := I) V)
    (B : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (C : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hBzero : ∀ n s, B n 0 s = metricTensorField (G n s))
    (hCzero : ∀ s, C 0 s = metricTensorField (L.base.metric s))
    (hB : ∀ n q s, s ≤ b → ∀ x : M,
      HasDerivWithinAt (fun u => B n q u x) (B n (q + 1) s x) (Iic b) s)
    (hC : ∀ q s, s ≤ b → ∀ x : M,
      HasDerivWithinAt (fun u => C q u x) (C (q + 1) s x) (Iic b) s)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Iic b) (p : V)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), ∀ K : Set E, IsCompact K → K ⊆ U →
      ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ r (chartGramOnE (I := I) (G n t) (p : M) i j) y -
          iteratedFDeriv ℝ r (chartGramOnE (I := I) (L.base.metric t) (p : M) i j) y‖ ≤ ε)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z => B n q t ((extChartAt I (p : M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm z))) y -
        iteratedFDeriv ℝ r (fun z => C q t ((extChartAt I (p : M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm z))) y‖ ≤ ε := by
  let L₀ := solutionOnRestrictOpen (I := I) L V
  have hL₀ : IsSolutionOn L₀ := isSolutionOn_restrictOpen L hL V
  have hgramEq (g : SmoothRiemannianMetric I M) (m : ℕ)
      (i' j' : Fin (Module.finrank ℝ E)) {y : E} (hy : y ∈ U) :
      iteratedFDeriv ℝ m (chartGramOnE (I := I) (g.restrictOpen (I := I) V) p i' j') y =
        iteratedFDeriv ℝ m (chartGramOnE (I := I) g (p : M) i' j') y := by
    have hh : chartGramOnE (I := I) (g.restrictOpen (I := I) V) p i' j' =ᶠ[𝓝 y]
        chartGramOnE (I := I) g (p : M) i' j' :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hy)
        (fun z hz => chartGramOnE_restrictOpen_on_target g V p (hUt hz) i' j')
    exact (hh.iteratedFDeriv ℝ m).self_of_nhds
  have hlocalGram (i j : Fin (Module.finrank ℝ E)) (Q : Set E) (hQ : IsCompact Q)
      (hQU : Q ⊆ U) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ Q,
        ‖iteratedFDeriv ℝ m (chartGramOnE (I := I) ((T n).base.metric t) p i j) y -
          iteratedFDeriv ℝ m (chartGramOnE (I := I) (L₀.base.metric t) p i j) y‖ ≤ ε := by
    obtain ⟨N, hN⟩ := hgram i j Q hQ hQU m ε hε
    refine ⟨N, fun n hn t ht y hy => ?_⟩
    rw [hmetric n t]
    change ‖iteratedFDeriv ℝ m (chartGramOnE (I := I) ((G n t).restrictOpen (I := I) V) p i j) y -
      iteratedFDeriv ℝ m (chartGramOnE (I := I) ((L.base.metric t).restrictOpen (I := I) V) p i j) y‖ ≤ ε
    rw [hgramEq (G n t) m i j (hQU hy), hgramEq (L.base.metric t) m i j (hQU hy)]
    exact hN n hn t ht y hy
  let coords (A : Tensor0SField (I := I) (M := M) (n := ∞) 2) (z : E) : ℝ :=
    A ((extChartAt I (p : M)).symm z)
      (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm z))
  let actual (R : SolutionOn (I := I) (M := V) D) (s : ℝ) (z : E) : ℝ :=
    (iteratedDerivWithin q
      (fun t => metricTensorField (R.base.metric t) ((extChartAt I p).symm z)) (Iic b) s)
      (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))
  have hjetEq (R : SolutionOn (I := I) (M := V) D) (hR : IsSolutionOn R)
      (g : ℝ → SmoothRiemannianMetric I M)
      (hg : ∀ s, R.base.metric s = (g s).restrictOpen (I := I) V)
      (A : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
      (hA₀ : ∀ s, A 0 s = metricTensorField (g s))
      (hA : ∀ k s, s ≤ b → ∀ x : M,
        HasDerivWithinAt (fun u => A k u x) (A (k + 1) s x) (Iic b) s)
      {s : ℝ} (hs : s ≤ b) {y : E} (hy : y ∈ U) :
      iteratedFDeriv ℝ r (coords (A q s)) y = iteratedFDeriv ℝ r (actual R s) y := by
    have hh : coords (A q s) =ᶠ[𝓝 y] actual R s :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hy) (fun z hz =>
        ambient_time_jet_eq_in_restricted_chart V R hR hcarrier hregular hs g hg A hA₀ hA
          p (hUt hz) q slots)
    exact (hh.iteratedFDeriv ℝ r).self_of_nhds
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_ordinary_metric_jets_on_compact_time T hT L₀ hL₀
    hcarrier hregular hJ hJb p hU hUt hlocalGram hK hKU r q slots ε hε
  refine ⟨N, fun n hn t ht y hy => ?_⟩
  change ‖iteratedFDeriv ℝ r (coords (B n q t)) y - iteratedFDeriv ℝ r (coords (C q t)) y‖ ≤ ε
  rw [hjetEq (T n) (hT n) (G n) (hmetric n) (B n) (hBzero n) (hB n) (hJb ht) (hKU hy),
    hjetEq L₀ hL₀ L.base.metric (fun _ => rfl) C hCzero hC (hJb ht) (hKU hy)]
  exact hN n hn t ht y hy

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
private theorem ambient_time_jet_eq_in_restricted_chart_on_closedWindow
    (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
    {D : RealTimeInterval} (T : SolutionOn (I := I) (M := V) D) (hT : IsSolutionOn T)
    {a c b t : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (ht : t ∈ Icc c b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hmetric : ∀ s, T.base.metric s = (g s).restrictOpen (I := I) V)
    (B : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hBzero : ∀ s, B 0 s = metricTensorField (g s))
    (hB : ∀ q s, s ∈ Icc c b → ∀ x : M,
      HasDerivWithinAt (fun u => B q u x) (B (q + 1) s x) (Icc c b) s)
    (p : V) {y : E} (hy : y ∈ (extChartAt I p).target) (q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    B q t ((extChartAt I (p : M)).symm y)
      (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm y)) =
    (iteratedDerivWithin q
      (fun s => metricTensorField (T.base.metric s) ((extChartAt I p).symm y)) (Icc c b) t)
      (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm y)) := by
  let x : V := (extChartAt I p).symm y
  have hx : (x : M) ∈ (chartAt H (p : M)).source := by
    have hz := (extChartAt I p).map_target hy
    rw [extChartAt_source_eq_chartAt_source (I := I), TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source] at hz
    exact hz
  have hh := ambient_time_jet_chart_eq_local_on_closedWindow V T hT hac hcb hslab hregular ht g hmetric B hBzero hB
    p x hx q slots
  have hval := extChartAt_opens_symm_coe V p hy
  have heq := congrArg (fun z : M => B q t z
    (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) z)) hval
  exact heq.symm.trans hh


theorem local_extensions_uniform_mixed_coordinate_jets_on_closedWindow
    (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
    {D : ℕ → RealTimeInterval} {D₀ : RealTimeInterval}
    (T : (n : ℕ) → SolutionOn (I := I) (M := V) (D n))
    (hT : ∀ n, IsSolutionOn (T n))
    (L : SolutionOn (I := I) (M := M) D₀) (hL : IsSolutionOn L)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : ∀ n, Icc a b ⊆ (D n).carrier) (hregular : ∀ n, Ioo a b ⊆ (D n).regular)
    (hslab₀ : Icc a b ⊆ D₀.carrier) (hregular₀ : Ioo a b ⊆ D₀.regular)
    (G : ℕ → ℝ → SmoothRiemannianMetric I M)
    (hmetric : ∀ n s, (T n).base.metric s = (G n s).restrictOpen (I := I) V)
    (B : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (C : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hBzero : ∀ n s, B n 0 s = metricTensorField (G n s))
    (hCzero : ∀ s, C 0 s = metricTensorField (L.base.metric s))
    (hB : ∀ n q s, s ∈ Icc c b → ∀ x : M,
      HasDerivWithinAt (fun u => B n q u x) (B n (q + 1) s x) (Icc c b) s)
    (hC : ∀ q s, s ∈ Icc c b → ∀ x : M,
      HasDerivWithinAt (fun u => C q u x) (C (q + 1) s x) (Icc c b) s)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Icc c b) (p : V)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    (hgram : ∀ i j : Fin (Module.finrank ℝ E), ∀ K : Set E, IsCompact K → K ⊆ U →
      ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ r (chartGramOnE (I := I) (G n t) (p : M) i j) y -
          iteratedFDeriv ℝ r (chartGramOnE (I := I) (L.base.metric t) (p : M) i j) y‖ ≤ ε)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z => B n q t ((extChartAt I (p : M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm z))) y -
        iteratedFDeriv ℝ r (fun z => C q t ((extChartAt I (p : M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm z))) y‖ ≤ ε := by
  let L₀ := solutionOnRestrictOpen (I := I) L V
  have hL₀ : IsSolutionOn L₀ := isSolutionOn_restrictOpen L hL V
  have hgramEq (g : SmoothRiemannianMetric I M) (m : ℕ)
      (i' j' : Fin (Module.finrank ℝ E)) {y : E} (hy : y ∈ U) :
      iteratedFDeriv ℝ m (chartGramOnE (I := I) (g.restrictOpen (I := I) V) p i' j') y =
        iteratedFDeriv ℝ m (chartGramOnE (I := I) g (p : M) i' j') y := by
    have hh : chartGramOnE (I := I) (g.restrictOpen (I := I) V) p i' j' =ᶠ[𝓝 y]
        chartGramOnE (I := I) g (p : M) i' j' :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hy)
        (fun z hz => chartGramOnE_restrictOpen_on_target g V p (hUt hz) i' j')
    exact (hh.iteratedFDeriv ℝ m).self_of_nhds
  have hlocalGram (i j : Fin (Module.finrank ℝ E)) (Q : Set E) (hQ : IsCompact Q)
      (hQU : Q ⊆ U) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ Q,
        ‖iteratedFDeriv ℝ m (chartGramOnE (I := I) ((T n).base.metric t) p i j) y -
          iteratedFDeriv ℝ m (chartGramOnE (I := I) (L₀.base.metric t) p i j) y‖ ≤ ε := by
    obtain ⟨N, hN⟩ := hgram i j Q hQ hQU m ε hε
    refine ⟨N, fun n hn t ht y hy => ?_⟩
    rw [hmetric n t]
    change ‖iteratedFDeriv ℝ m (chartGramOnE (I := I) ((G n t).restrictOpen (I := I) V) p i j) y -
      iteratedFDeriv ℝ m (chartGramOnE (I := I) ((L.base.metric t).restrictOpen (I := I) V) p i j) y‖ ≤ ε
    rw [hgramEq (G n t) m i j (hQU hy), hgramEq (L.base.metric t) m i j (hQU hy)]
    exact hN n hn t ht y hy
  let coords (A : Tensor0SField (I := I) (M := M) (n := ∞) 2) (z : E) : ℝ :=
    A ((extChartAt I (p : M)).symm z)
      (fun j => chartBasisVecFiber (I := I) (p : M) (slots j) ((extChartAt I (p : M)).symm z))
  let actual {D' : RealTimeInterval} (R : SolutionOn (I := I) (M := V) D') (s : ℝ) (z : E) : ℝ :=
    (iteratedDerivWithin q
      (fun t => metricTensorField (R.base.metric t) ((extChartAt I p).symm z)) (Icc c b) s)
      (fun j => chartBasisVecFiber (I := I) p (slots j) ((extChartAt I p).symm z))
  have hjetEq {D' : RealTimeInterval} (R : SolutionOn (I := I) (M := V) D')
      (hR : IsSolutionOn R) (hcarR : Icc a b ⊆ D'.carrier) (hregR : Ioo a b ⊆ D'.regular)
      (g : ℝ → SmoothRiemannianMetric I M)
      (hg : ∀ s, R.base.metric s = (g s).restrictOpen (I := I) V)
      (A : ℕ → ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
      (hA₀ : ∀ s, A 0 s = metricTensorField (g s))
      (hA : ∀ k s, s ∈ Icc c b → ∀ x : M,
        HasDerivWithinAt (fun u => A k u x) (A (k + 1) s x) (Icc c b) s)
      {s : ℝ} (hs : s ∈ Icc c b) {y : E} (hy : y ∈ U) :
      iteratedFDeriv ℝ r (coords (A q s)) y = iteratedFDeriv ℝ r (actual R s) y := by
    have hh : coords (A q s) =ᶠ[𝓝 y] actual R s :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hy) (fun z hz =>
        ambient_time_jet_eq_in_restricted_chart_on_closedWindow V R hR hac hcb hcarR hregR hs g hg A hA₀ hA
          p (hUt hz) q slots)
    exact (hh.iteratedFDeriv ℝ r).self_of_nhds
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_metric_time_jets_on_compact_closedWindow T hT L₀ hL₀
    hac hcb hslab hregular hslab₀ hregular₀ hJ hJb p hU hUt hlocalGram hK hKU r q slots ε hε
  refine ⟨N, fun n hn t ht y hy => ?_⟩
  change ‖iteratedFDeriv ℝ r (coords (B n q t)) y - iteratedFDeriv ℝ r (coords (C q t)) y‖ ≤ ε
  rw [hjetEq (T n) (hT n) (hslab n) (hregular n) (G n) (hmetric n) (B n) (hBzero n) (hB n) (hJb ht) (hKU hy),
    hjetEq L₀ hL₀ hslab₀ hregular₀ L.base.metric (fun _ => rfl) C hCzero hC (hJb ht) (hKU hy)]
  exact hN n hn t ht y hy

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/LocalExtensionUniformTimeJets.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedUniformTimeJets.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Tensor.Coordinates
open Bundle Filter Set
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private local instance pointedUniformTimeC1 {D : RealTimeInterval}
    (L : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 L.M :=
  IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)


theorem pointed_time_jets_uniform_on_closed_time
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (hdim : Module.finrank ℝ E = 3)
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {κ : ℝ} (hsource : ∀ i, KLim (I := I) κ (X.term i))
    (hnormalized : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (hcomplete : MetricComplete (I := I) (L.atTime (I := I) 0))
    (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
      ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
        (G i t).inner x v w = ((X.term (phi i)).S.base.metric t).inner (Phi.map i x)
          (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w))
    (B : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2)
    (C : ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2)
    (hBzero : ∀ n s, B n 0 s = metricTensorField (G n s))
    (hCzero : ∀ s, C 0 s = metricTensorField (L.S.base.metric s))
    (hB : ∀ n q s, s ≤ 0 → ∀ x : L.M,
      HasDerivWithinAt (fun t => B n q t x) (B n (q + 1) s x) (Iic 0) s)
    (hC : ∀ q s, s ≤ 0 → ∀ x : L.M,
      HasDerivWithinAt (fun t => C q t x) (C (q + 1) s x) (Iic 0) s)
    {a : ℝ} (ha : a < 0)
    (hconv : ∀ t ∈ Icc a 0,
      ∃ D : MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
        ∀ k, D.domain k = CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (L := L) t) k)
    (V : TopologicalSpace.Opens L.M) (hV : IsCompact (closure (V : Set L.M)))
    (p : V) (A : ℝ) (hA : 0 ≤ A)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    (hball : ∀ y ∈ U, (extChartAt I (p : L.M)).symm y ∈
      riemannianClosedBallOf (I := I) (L.S.base.metric 0) L.basepoint A)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a 0, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z => B n q t ((extChartAt I (p : L.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : L.M) (slots j)
            ((extChartAt I (p : L.M)).symm z))) y -
        iteratedFDeriv ℝ r (fun z => C q t ((extChartAt I (p : L.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : L.M) (slots j)
            ((extChartAt I (p : L.M)).symm z))) y‖ ≤ ε := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hG (closure (V : Set L.M)) hV)
  let G' : ℕ → ℝ → SmoothRiemannianMetric I L.M := fun n => G (n + N₀)
  have hVsource (n : ℕ) : (V : Set L.M) ⊆ Phi.source (n + N₀) := by
    obtain ⟨W, _hW, hVW, hWs, _hpair⟩ := hN₀ (n + N₀) (by omega)
    exact subset_closure.trans (hVW.trans hWs)
  have hpair (n : ℕ) (t : ℝ) (x : L.M) (hx : x ∈ V) (v w : TangentSpace I x) :
      (G' n t).inner x v w = ((X.term (phi (n + N₀))).S.base.metric t).inner
        (Phi.map (n + N₀) x) (mfderiv I I (Phi.map (n + N₀)) x v)
        (mfderiv I I (Phi.map (n + N₀)) x w) := by
    obtain ⟨W, _hW, hVW, _hWs, hp⟩ := hN₀ (n + N₀) (by omega)
    exact hp t x (hVW (subset_closure hx)) v w
  have hflow (n : ℕ) : ∃ T : SolutionOn (I := I) (M := V) X.D,
      IsSolutionOn T ∧ ∀ t, T.base.metric t = (G' n t).restrictOpen (I := I) V :=
    @exists_local_solution_of_pullback E _ _ _ _ H _ I _
      L.M L.topology L.charted L.smooth L.t2 (X.term (phi (n + N₀))).M
      (X.term (phi (n + N₀))).topology (X.term (phi (n + N₀))).charted
      (X.term (phi (n + N₀))).smooth (X.term (phi (n + N₀))).t2
      (X.term (phi (n + N₀))).sigmaCompact X.D (X.term (phi (n + N₀))).S
      (X.term (phi (n + N₀))).isSolution (Phi.partialDiffeomorph (n + N₀)) V
      inferInstance (hVsource n) (G' n) (hpair n)
  choose T hT hmetric using hflow
  have hgram (i j : Fin (Module.finrank ℝ E)) (Q : Set E) (hQ : IsCompact Q)
      (hQU : Q ⊆ U) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a 0, ∀ y ∈ Q,
        ‖iteratedFDeriv ℝ m (chartGramOnE (I := I) (G' n t) (p : L.M) i j) y -
          iteratedFDeriv ℝ m (chartGramOnE (I := I) (L.S.base.metric t) (p : L.M) i j) y‖ ≤ ε := by
    obtain ⟨N, hN⟩ := pointed_spatial_jets_uniform_on_closed_time Phi hsource G hG hconv
      hdim hnormalized hcomplete ha A hA (p : L.M) i j hU
      (hUt.trans (extChartAt_opens_target_subset V p)) hball hQ hQU m ε hε
    exact ⟨N, fun n hn t ht y hy => hN (n + N₀) (by omega) t ht y hy⟩
  intro ε hε
  obtain ⟨N, hN⟩ := local_extensions_uniform_mixed_coordinate_jets V T hT L.S L.isSolution
    (hsource 0).carrier_eq (hsource 0).regular_eq G' hmetric
    (fun n => B (n + N₀)) C (fun n => hBzero (n + N₀)) hCzero
    (fun n => hB (n + N₀)) hC isCompact_Icc (fun _ ht => ht.2) p hU hUt hgram
    hK hKU r q slots ε hε
  refine ⟨N + N₀, fun n hn t ht y hy => ?_⟩
  have hh := hN (n - N₀) (by omega) t ht y hy
  simpa only [Nat.sub_add_cancel (by omega : N₀ ≤ n)] using hh

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem pointed_time_jets_uniform_on_compact_closedWindow
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X P phi)
    {D₀ : RealTimeInterval} (L : SolutionOn (I := I) (M := P.M) D₀) (hL : IsSolutionOn L)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ X.D.carrier) (hregular : Ioo a b ⊆ X.D.regular)
    (hslab₀ : Icc a b ⊆ D₀.carrier) (hregular₀ : Ioo a b ⊆ D₀.regular)
    (G : ℕ → ℝ → SmoothRiemannianMetric I P.M)
    (hG : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
      ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
        (G i t).inner x v w = ((X.term (phi i)).S.base.metric t).inner (Phi.map i x)
          (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w))
    (B : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := P.M) (n := ∞) 2)
    (C : ℕ → ℝ → Tensor0SField (I := I) (M := P.M) (n := ∞) 2)
    (hBzero : ∀ n s, B n 0 s = metricTensorField (G n s))
    (hCzero : ∀ s, C 0 s = metricTensorField (L.base.metric s))
    (hB : ∀ n q s, s ∈ Icc c b → ∀ x : P.M,
      HasDerivWithinAt (fun t => B n q t x) (B n (q + 1) s x) (Icc c b) s)
    (hC : ∀ q s, s ∈ Icc c b → ∀ x : P.M,
      HasDerivWithinAt (fun t => C q t x) (C (q + 1) s x) (Icc c b) s)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Icc c b)
    (hgram : ∀ (p : P.M) (i j : Fin (Module.finrank ℝ E)), ∀ Q : Set E,
      IsCompact Q → Q ⊆ (extChartAt I p).target → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ Q,
        ‖iteratedFDeriv ℝ r (chartGramOnE (I := I) (G n t) p i j) y -
          iteratedFDeriv ℝ r (chartGramOnE (I := I) (L.base.metric t) p i j) y‖ ≤ ε)
    (V : TopologicalSpace.Opens P.M) (hV : IsCompact (closure (V : Set P.M)))
    (p : V) {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I p).target)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) (r q : ℕ)
    (slots : Fin 2 → Fin (Module.finrank ℝ E)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ r (fun z => B n q t ((extChartAt I (p : P.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : P.M) (slots j)
            ((extChartAt I (p : P.M)).symm z))) y -
        iteratedFDeriv ℝ r (fun z => C q t ((extChartAt I (p : P.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : P.M) (slots j)
            ((extChartAt I (p : P.M)).symm z))) y‖ ≤ ε := by
  classical
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hG (closure (V : Set P.M)) hV)
  let G' : ℕ → ℝ → SmoothRiemannianMetric I P.M := fun n => G (n + N₀)
  have hVsource (n : ℕ) : (V : Set P.M) ⊆ Phi.source (n + N₀) := by
    obtain ⟨W, _hW, hVW, hWs, _hpair⟩ := hN₀ (n + N₀) (by omega)
    exact subset_closure.trans (hVW.trans hWs)
  have hpair (n : ℕ) (t : ℝ) (x : P.M) (hx : x ∈ V) (v w : TangentSpace I x) :
      (G' n t).inner x v w = ((X.term (phi (n + N₀))).S.base.metric t).inner
        (Phi.map (n + N₀) x) (mfderiv I I (Phi.map (n + N₀)) x v)
        (mfderiv I I (Phi.map (n + N₀)) x w) := by
    obtain ⟨W, _hW, hVW, _hWs, hp⟩ := hN₀ (n + N₀) (by omega)
    exact hp t x (hVW (subset_closure hx)) v w
  have hflow (n : ℕ) : ∃ T : SolutionOn (I := I) (M := V) X.D,
      IsSolutionOn T ∧ ∀ t, T.base.metric t = (G' n t).restrictOpen (I := I) V :=
    @exists_local_solution_of_pullback E _ _ _ _ H _ I _
      P.M P.topology P.charted P.smooth P.t2 (X.term (phi (n + N₀))).M
      (X.term (phi (n + N₀))).topology (X.term (phi (n + N₀))).charted
      (X.term (phi (n + N₀))).smooth (X.term (phi (n + N₀))).t2
      (X.term (phi (n + N₀))).sigmaCompact X.D (X.term (phi (n + N₀))).S
      (X.term (phi (n + N₀))).isSolution (Phi.partialDiffeomorph (n + N₀)) V
      inferInstance (hVsource n) (G' n) (hpair n)
  choose T hT hmetric using hflow
  have hgram' (i j : Fin (Module.finrank ℝ E)) (Q : Set E) (hQ : IsCompact Q)
      (hQU : Q ⊆ U) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ Q,
        ‖iteratedFDeriv ℝ m (chartGramOnE (I := I) (G' n t) (p : P.M) i j) y -
          iteratedFDeriv ℝ m (chartGramOnE (I := I) (L.base.metric t) (p : P.M) i j) y‖ ≤ ε := by
    obtain ⟨N, hN⟩ := hgram p i j Q hQ
      (hQU.trans (hUt.trans (extChartAt_opens_target_subset V p))) m ε hε
    exact ⟨N, fun n hn t ht y hy => hN (n + N₀) (by omega) t ht y hy⟩
  intro ε hε
  obtain ⟨N, hN⟩ := local_extensions_uniform_mixed_coordinate_jets_on_closedWindow V T hT L hL
    hac hcb (fun _ => hslab) (fun _ => hregular) hslab₀ hregular₀ G' hmetric
    (fun n => B (n + N₀)) C (fun n => hBzero (n + N₀)) hCzero
    (fun n => hB (n + N₀)) hC hJ hJb p hU hUt hgram' hK hKU r q slots ε hε
  refine ⟨N + N₀, fun n hn t ht y hy => ?_⟩
  have hh := hN (n - N₀) (by omega) t ht y hy
  simpa only [Nat.sub_add_cancel (by omega : N₀ ≤ n)] using hh

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedUniformTimeJets.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedIntrinsicTimeJets.lean ======
section



set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Tensor.Coordinates
open Bundle Filter Set
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private local instance pointedIntrinsicTimeC1 {D : RealTimeInterval}
    (L : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 L.M :=
  IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)


theorem pointed_error_jets_uniform_on_compacts
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (hdim : Module.finrank ℝ E = 3)
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {κ : ℝ} (hsource : ∀ i, KLim (I := I) κ (X.term i))
    (hnormalized : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (hcomplete : MetricComplete (I := I) (L.atTime (I := I) 0))
    (hconnected : ConnectedSpace L.M)
    (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
      ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
        (G i t).inner x v w = ((X.term (phi i)).S.base.metric t).inner (Phi.map i x)
          (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w))
    (B : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2)
    (C : ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2)
    (hBzero : ∀ n s, B n 0 s = metricTensorField (G n s))
    (hCzero : ∀ s, C 0 s = metricTensorField (L.S.base.metric s))
    (hB : ∀ n q s, s ≤ 0 → ∀ x : L.M,
      HasDerivWithinAt (fun t => B n q t x) (B n (q + 1) s x) (Iic 0) s)
    (hC : ∀ q s, s ≤ 0 → ∀ x : L.M,
      HasDerivWithinAt (fun t => C q t x) (C (q + 1) s x) (Iic 0) s)
    {a : ℝ} (ha : a < 0)
    (hconv : ∀ t ∈ Icc a 0,
      ∃ D : MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
        ∀ k, D.domain k = CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (L := L) t) k)
    (K : Set L.M) (hK : IsCompact K) (r q : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a 0, ∀ x ∈ K,
      tensor02CovDerivNormWith (I := I) r (B n q t - C q t)
        (L.S.base.metric t) (L.S.base.metric t) x ≤ ε := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ConnectedSpace L.M := hconnected
  have hc : RiemannianMetricComplete (I := I) (L.S.base.metric 0) :=
    ⟨MetricComplete.complete (I := I) (L.atTime (I := I) 0) hcomplete⟩
  obtain ⟨V, hKV, hV, A, hA, hVA⟩ :=
    exists_precompact_bounded_comparison_open (L.S.base.metric 0) hc L.basepoint hK
  let F : ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2 :=
    fun n t => B n q t - C q t
  apply uniform_on_compact_of_restricted_chart_bounds (I := I) V hK hKV
    (fun n t x => tensor02CovDerivNormWith (I := I) r (F n t)
      (L.S.base.metric t) (L.S.base.metric t) x) (Icc a 0)
  intro p Q hQ hQt
  have hU := isOpen_extChartAt_target (I := I) p
  have hUt := extChartAt_opens_target_subset (I := I) V p
  have hball : ∀ y ∈ (extChartAt I p).target, (extChartAt I (p : L.M)).symm y ∈
      riemannianClosedBallOf (I := I) (L.S.base.metric 0) L.basepoint A := by
    intro y hy
    rw [← extChartAt_opens_symm_coe (I := I) V p hy]
    exact hVA ((extChartAt I p).symm y).property
  have hcoord (slots : Fin 2 → Fin (Module.finrank ℝ E))
      (Q' : Set E) (hQ' : IsCompact Q') (hQ't : Q' ⊆ (extChartAt I p).target)
      (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a 0, ∀ y ∈ Q',
        ‖iteratedFDeriv ℝ m (fun z => F n t ((extChartAt I (p : L.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : L.M) (slots j)
            ((extChartAt I (p : L.M)).symm z))) y‖ ≤ ε := by
    obtain ⟨N, hN⟩ := pointed_time_jets_uniform_on_closed_time hdim Phi hsource hnormalized
      hcomplete G hG B C hBzero hCzero hB hC ha hconv V hV p A hA.le hU
      (fun _ hy => hy) hball hQ' hQ't m q slots ε hε
    refine ⟨N, fun n hn t ht y hy => ?_⟩
    have hBc := tensor_field_chart_components_contDiffOn (B n q t) (p : L.M) hUt slots
    have hCc := tensor_field_chart_components_contDiffOn (C q t) (p : L.M) hUt slots
    have heq : (fun z => F n t ((extChartAt I (p : L.M)).symm z)
        (fun j => chartBasisVecFiber (I := I) (p : L.M) (slots j)
          ((extChartAt I (p : L.M)).symm z))) =
        (fun z => B n q t ((extChartAt I (p : L.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : L.M) (slots j)
            ((extChartAt I (p : L.M)).symm z)) -
        C q t ((extChartAt I (p : L.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : L.M) (slots j)
            ((extChartAt I (p : L.M)).symm z))) := by
      funext z
      rfl
    have hsub := iteratedFDeriv_sub_apply (i := m)
      ((hBc.contDiffAt (hU.mem_nhds (hQ't hy))).of_le (by exact_mod_cast le_top))
      ((hCc.contDiffAt (hU.mem_nhds (hQ't hy))).of_le (by exact_mod_cast le_top))
    rw [heq]
    have hh := hN n hn t ht y hy
    rw [← hsub] at hh
    exact hh
  exact uniform_tensor02_covariant_norm_on_compact_time L.S L.isSolution
    (hsource 0).carrier_eq (hsource 0).regular_eq isCompact_Icc
    (fun _ ht => ht.2) F (p : L.M) hU hUt hcoord hQ hQt r


theorem exists_pointed_uniform_error_jets
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (hdim : Module.finrank ℝ E = 3)
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {κ : ℝ} (hsource : ∀ i, KLim (I := I) κ (X.term i))
    (hnormalized : ∀ i, (X.term i).S.scalar 0 (X.term i).basepoint = 1)
    (hlimit : KLim (I := I) κ L)
    (hconv : ∀ t : ℝ, t ≤ 0 →
      ∃ D : MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
        ∀ k, D.domain k = CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (L := L) t) k) :
    ∃ G : ℕ → ℝ → SmoothRiemannianMetric I L.M,
    ∃ J : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2,
      (∀ i t, J i 0 t = metricTensorField (G i t) - metricTensorField (L.S.base.metric t)) ∧
      (∀ i q t, t ≤ 0 → ∀ x : L.M,
        HasDerivWithinAt (fun s => J i q s x) (J i (q + 1) t x) (Iic 0) t) ∧
      (∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop,
        ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
          ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
            (G i t).inner x v w = ((X.term (phi i)).S.base.metric t).inner (Phi.map i x)
              (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w)) ∧
      ∀ a : ℝ, a < 0 → ∀ K : Set L.M, IsCompact K → ∀ r q : ℕ,
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc a 0, ∀ x ∈ K,
          tensor02CovDerivNormWith (I := I) r (J i q t)
            (L.S.base.metric t) (L.S.base.metric t) x ≤ ε := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨G, B, hBzero, hBderiv, hG⟩ :=
    exists_pointed_extension_time_jets Phi hlimit.carrier_eq hlimit.regular_eq
  obtain ⟨C, hCzero, hCderiv⟩ :=
    exists_ancient_ordinary_metric_time_jets L.S L.isSolution hlimit.carrier_eq hlimit.regular_eq
  let B' : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2 := B
  let C' : ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2 := C
  let J : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := L.M) (n := ∞) 2 :=
    fun i q t => B' i q t - C' q t
  refine ⟨G, J, ?_, ?_, hG, ?_⟩
  · intro i t
    change B' i 0 t - C' 0 t = _
    exact congrArg₂ (fun A C : Tensor0SField (I := I) (M := L.M) (n := ∞) 2 => A - C)
      (hBzero i t) (hCzero t)
  · intro i q t ht x
    change HasDerivWithinAt (fun s => B' i q s x - C' q s x)
      (B' i (q + 1) t x - C' (q + 1) t x) (Iic 0) t
    exact (hBderiv i q t ht x).sub (hCderiv q t ht x).2
  · intro a ha K hK r q
    exact pointed_error_jets_uniform_on_compacts hdim Phi hsource hnormalized
      (hlimit.complete 0 (by rw [hlimit.carrier_eq]; exact (le_rfl : (0 : ℝ) ≤ 0)))
      hlimit.connected G hG
      B' C' hBzero hCzero hBderiv (fun q t ht x => (hCderiv q t ht x).2)
      ha (fun t ht => hconv t ht.2) K hK r q

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem pointed_error_jets_uniform_on_compact_closedWindow
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X P phi)
    {D₀ : RealTimeInterval} (L : SolutionOn (I := I) (M := P.M) D₀) (hL : IsSolutionOn L)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ X.D.carrier) (hregular : Ioo a b ⊆ X.D.regular)
    (hslab₀ : Icc a b ⊆ D₀.carrier) (hregular₀ : Ioo a b ⊆ D₀.regular)
    (G : ℕ → ℝ → SmoothRiemannianMetric I P.M)
    (hG : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
      ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
        (G i t).inner x v w = ((X.term (phi i)).S.base.metric t).inner (Phi.map i x)
          (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w))
    (B : ℕ → ℕ → ℝ → Tensor0SField (I := I) (M := P.M) (n := ∞) 2)
    (C : ℕ → ℝ → Tensor0SField (I := I) (M := P.M) (n := ∞) 2)
    (hBzero : ∀ n s, B n 0 s = metricTensorField (G n s))
    (hCzero : ∀ s, C 0 s = metricTensorField (L.base.metric s))
    (hB : ∀ n q s, s ∈ Icc c b → ∀ x : P.M,
      HasDerivWithinAt (fun t => B n q t x) (B n (q + 1) s x) (Icc c b) s)
    (hC : ∀ q s, s ∈ Icc c b → ∀ x : P.M,
      HasDerivWithinAt (fun t => C q t x) (C (q + 1) s x) (Icc c b) s)
    {J : Set ℝ} (hJ : IsCompact J) (hJb : J ⊆ Icc c b)
    (hgram : ∀ (p : P.M) (i j : Fin (Module.finrank ℝ E)), ∀ Q : Set E,
      IsCompact Q → Q ⊆ (extChartAt I p).target → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ Q,
        ‖iteratedFDeriv ℝ r (chartGramOnE (I := I) (G n t) p i j) y -
          iteratedFDeriv ℝ r (chartGramOnE (I := I) (L.base.metric t) p i j) y‖ ≤ ε)
    (K : Set P.M) (hK : IsCompact K) (r q : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ x ∈ K,
      tensor02CovDerivNormWith (I := I) r (B n q t - C q t)
        (L.base.metric t) (L.base.metric t) x ≤ ε := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace H P.M
  obtain ⟨W, hW, hKW, _hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ K)
  let V : TopologicalSpace.Opens P.M := ⟨W, hW⟩
  let F : ℕ → ℝ → Tensor0SField (I := I) (M := P.M) (n := ∞) 2 :=
    fun n t => B n q t - C q t
  apply uniform_on_compact_of_restricted_chart_bounds (I := I) V hK hKW
    (fun n t x => tensor02CovDerivNormWith (I := I) r (F n t)
      (L.base.metric t) (L.base.metric t) x) J
  intro p Q hQ hQt
  have hU := isOpen_extChartAt_target (I := I) p
  have hUt := extChartAt_opens_target_subset (I := I) V p
  have hcoord (slots : Fin 2 → Fin (Module.finrank ℝ E))
      (Q' : Set E) (hQ' : IsCompact Q') (hQ't : Q' ⊆ (extChartAt I p).target)
      (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ J, ∀ y ∈ Q',
        ‖iteratedFDeriv ℝ m (fun z => F n t ((extChartAt I (p : P.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : P.M) (slots j)
            ((extChartAt I (p : P.M)).symm z))) y‖ ≤ ε := by
    obtain ⟨N, hN⟩ := pointed_time_jets_uniform_on_compact_closedWindow Phi L hL
      hac hcb hslab hregular hslab₀ hregular₀ G hG B C hBzero hCzero hB hC
      hJ hJb hgram V hWc p hU Subset.rfl hQ' hQ't m q slots ε hε
    refine ⟨N, fun n hn t ht y hy => ?_⟩
    have hBc := tensor_field_chart_components_contDiffOn (B n q t) (p : P.M) hUt slots
    have hCc := tensor_field_chart_components_contDiffOn (C q t) (p : P.M) hUt slots
    have heq : (fun z => F n t ((extChartAt I (p : P.M)).symm z)
        (fun j => chartBasisVecFiber (I := I) (p : P.M) (slots j)
          ((extChartAt I (p : P.M)).symm z))) =
        (fun z => B n q t ((extChartAt I (p : P.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : P.M) (slots j)
            ((extChartAt I (p : P.M)).symm z)) -
        C q t ((extChartAt I (p : P.M)).symm z)
          (fun j => chartBasisVecFiber (I := I) (p : P.M) (slots j)
            ((extChartAt I (p : P.M)).symm z))) := by
      funext z
      rfl
    have hsub := iteratedFDeriv_sub_apply (i := m)
      ((hBc.contDiffAt (hU.mem_nhds (hQ't hy))).of_le (by exact_mod_cast le_top))
      ((hCc.contDiffAt (hU.mem_nhds (hQ't hy))).of_le (by exact_mod_cast le_top))
    rw [heq]
    have hh := hN n hn t ht y hy
    rw [← hsub] at hh
    exact hh
  exact uniform_tensor02_covariant_norm_on_compact_closedWindow L hL
    hac hcb hslab₀ hregular₀ hJ hJb F (p : P.M) hU hUt hcoord hQ hQt r

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/PointedIntrinsicTimeJets.lean ======
