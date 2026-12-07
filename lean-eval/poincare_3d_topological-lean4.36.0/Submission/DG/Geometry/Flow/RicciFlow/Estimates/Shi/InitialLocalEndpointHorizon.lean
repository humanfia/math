-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/InitialConnectionClosedSlab.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/InitialFirstDerivative.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/InitialLocalBoundsHorizon.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/InitialLocalCutoffHorizon.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/InitialLocalEndpointHorizon.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Connection.TimeIntegrability
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.InitialDistanceSupWeight
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.EndpointRiemannNorm
import Submission.DG.Geometry.Connection.LeviCivita.DifferenceContinuity
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.ConstantMonotonicity
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.BernsteinMaximum
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.HigherDerivativeReaction
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.LaplacianInputRegularWindow
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.LocalAllOrdersScaled
import Submission.DG.Geometry.Flow.RicciFlow.Scaling.DerivativeNorm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/InitialConnectionClosedSlab.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem continuousOn_nablaKRm04NormSqIntrinsic_of_metric_regular
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {T : ℝ} (hT : 0 < T)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (m : ℕ) (x : M) :
    ContinuousOn (fun s => nablaKRm04NormSqIntrinsic S m s x) (Icc 0 T) := by
  have hn : ContinuousOn
      (fun p : ℝ × M => nablaKRm04NormSqIntrinsic S m p.1 p.2)
      (Icc 0 T ×ˢ univ) := by
    have hh := (covariantRiemannNormSq_contMDiffOn S.base.metric (Icc 0 T)
      (uniqueDiffOn_Icc hT) hgram m).continuousOn
    apply hh.congr
    intro p _
    dsimp only
    unfold nablaKRm04NormSqIntrinsic
    rw [nablaKRm_eq_iterCov]
    rfl
  exact hn.comp (f := fun s : ℝ => (s, x)) (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht, mem_univ x⟩)

private theorem continuousWithinAt_initial_connection_pairing_of_metric_regular
    (g : ℝ → SmoothRiemannianMetric I M) {T : ℝ} (hT : 0 < T)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x₀ p.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (x : M) (u w v : TangentSpace I x) :
    ContinuousWithinAt
      (fun r => (g 0).inner x (CovariantDerivative.difference
        (LeviCivita (g r)) (LeviCivita (g 0)) x u w) v) (Icc 0 T) 0 := by
  have hx : extChartAt I x x ∈ interior (extChartAt I x).target :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior
      (self_mem_chartLeviCivitaGoodSet (I := I) x)
  have hconn : ∀ i j k : Fin (Module.finrank ℝ E),
      Tendsto (fun t => chartChristoffel (g t) x i j k (extChartAt I x x))
        (𝓝[Icc 0 T] 0) (𝓝 (chartChristoffel (g 0) x i j k (extChartAt I x x))) := by
    intro i j k
    have hc := (chartChristoffel_contDiffOn g (Icc 0 T)
      (uniqueDiffOn_Icc hT) hgram x i j k).continuousOn
    exact (hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht, hx⟩)) 0 ⟨le_rfl, hT.le⟩
  have hlim := tendsto_leviCivita_difference_pairing_zero_of_chartChristoffel
    g (g 0) (g 0) x hconn u w v
  have hzero : CovariantDerivative.difference
      (LeviCivita (g 0)) (LeviCivita (g 0)) x u w = 0 := by
    have h := congrFun (DifferentialGeometry.PDE.DeTurck.connectionDifference_self
      (I := I) (g 0)) x
    exact congrArg (fun A : TangentSpace I x →L[ℝ]
      TangentSpace I x →L[ℝ] TangentSpace I x => A u w) h
  change Tendsto _ _ _
  simpa only [hzero, map_zero, zero_apply] using hlim

theorem initialConnectionDifferenceBound_of_metric_regular
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {T K : ℝ} {B : Set M} (hT : 0 < T)
    (hcarrier : Icc (0 : ℝ) T ⊆ D.carrier)
    (hregular : Ioc (0 : ℝ) T ⊆ D.regular)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (S.base.metric p.1) x₀ p.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hcurv : ∀ s ∈ Icc (0 : ℝ) T, ∀ y ∈ B,
      nablaKRm04NormSqIntrinsic S 0 s y ≤ K) :
    InitialConnectionDifferenceBound S T B
      (3 * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) *
        Real.exp (3 * ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt K) * T))
      (nablaRmTimeIntegral S) := by
  have hn (m : ℕ) (x : M) :=
    continuousOn_nablaKRm04NormSqIntrinsic_of_metric_regular S hT hgram m x
  have hint (x : M) : IntervalIntegrable
      (fun s => Real.sqrt (nablaKRm04NormSqIntrinsic S 1 s x))
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT.le]
    exact (hn 1 x).sqrt
  have hspeed (x : M) (u w v : TangentSpace I x) :
      IntervalIntegrable
        (fun s => (S.base.metric 0).inner x (connectionVariationSpeed S s x u w) v)
        MeasureTheory.volume 0 T := by
    obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr hT.le) (hn 0 x)
    exact intervalIntegrable_connectionVariationSpeed_pairing_of_curvature_bound
      S hS hT.le hcarrier hregular x u w v hs (hint x)
  have hrep := connectionDifferenceTimeIntegralOn_of_initial_continuity S hS
    hcarrier hregular
    (continuousWithinAt_initial_connection_pairing_of_metric_regular
      S.base.metric hT hgram) hspeed
  apply initialConnectionDifferenceBound_of_connectionVariation S hS hT hcarrier hregular
    hcurv (Real.sqrt_nonneg _) (connectionVariationKoszulOn_connectionVariationSpeed S T)
    (nablaRicciNormBoundOn_nablaRicci S T) hrep
  intro t ht x
  exact (hint x).mono_set (by
    rw [uIcc_of_le ht.1.le, uIcc_of_le hT.le]
    exact Icc_subset_Icc le_rfl ht.2)


theorem initialDistanceFlowLaplacianBound_of_metric_regular
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {T K Ksec r₁ : ℝ} {B : Set M} (p : M)
    (hT : 0 < T) (hcarrier : Icc (0 : ℝ) T ⊆ D.carrier)
    (hregular : Ioc (0 : ℝ) T ⊆ D.regular)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => chartGramMatrix (S.base.metric q.1) x₀ q.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hcurv : ∀ s ∈ Icc (0 : ℝ) T, ∀ y ∈ B,
      nablaKRm04NormSqIntrinsic S 0 s y ≤ K) (hr₁ : 0 < r₁) :
    InitialDistanceFlowLaplacianBound S T p B r₁ Ksec
      ((Module.finrank ℝ E : ℝ) *
        Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt K) * T) *
        (2 / r₁ + Real.sqrt (-Ksec)))
      ((Module.finrank ℝ E : ℝ) *
        Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt K) * T) *
        (3 * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) *
          Real.exp (3 * ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt K) * T)))
      (nablaRmSupWeight S) := by
  have hCconn : 0 ≤ 3 * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) *
      Real.exp (3 * ((Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt K) * T) := by
    positivity
  have hcont : ∀ t ∈ Ioc (0 : ℝ) T, ∀ y : M,
      ContinuousOn (fun s => nablaKRm04NormSqIntrinsic S 1 s y) (Icc 0 t) := by
    intro t ht y
    exact (continuousOn_nablaKRm04NormSqIntrinsic_of_metric_regular S hT hgram 1 y).mono
      (Icc_subset_Icc le_rfl ht.2)
  exact initialDistanceFlowLaplacianBoundOn_of_solution_nablaRmSupWeight S hS hT
    hcarrier hregular hcurv hr₁ hCconn
    (initialConnectionDifferenceBound_nablaRmSupWeight_of_nablaRmTimeIntegral
      (initialConnectionDifferenceBound_of_metric_regular S hS hT hcarrier hregular
        hgram hcurv) hCconn hcont) p

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/InitialConnectionClosedSlab.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/InitialFirstDerivative.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

variable [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem closed_slab_curvature_norm_continuous
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {T : ℝ} (hT : 0 < T)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
          (S.base.metric q.1) x₀ q.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) (k : ℕ) :
    ContinuousOn (fun q : ℝ × M => nablaKRm04NormSqIntrinsic S k q.1 q.2)
      (Icc 0 T ×ˢ univ) := by
  have hh := (covariantRiemannNormSq_contMDiffOn S.base.metric (Icc 0 T)
    (uniqueDiffOn_Icc hT) hgram k).continuousOn
  apply hh.congr
  intro q _
  dsimp only
  unfold nablaKRm04NormSqIntrinsic
  rw [nablaKRm_eq_iterCov]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem closed_slab_bernstein_continuous
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {T : ℝ} (hT : 0 < T)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
          (S.base.metric q.1) x₀ q.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) (a : ℝ) :
    ContinuousOn (fun q : ℝ × M => shiFirstBernsteinTimeQuantity S a q.1 q.2)
      (spacetimeSlab (M := M) T) := by
  exact continuous_fst.continuousOn.mul
    ((continuousOn_const.add (closed_slab_curvature_norm_continuous S hT hgram 0)).mul
      (closed_slab_curvature_norm_continuous S hT hgram 1))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem closed_slab_weight_attained
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {T : ℝ} (hT : 0 < T)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
          (S.base.metric q.1) x₀ q.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∀ t ∈ Ioc 0 T, ∀ x : M, ∃ s ∈ Icc 0 t,
      nablaRmSupWeight S t x ≤
        2 * Real.sqrt T * Real.sqrt (s * nablaKRm04NormSqIntrinsic S 1 s x) := by
  have hc (x : M) : ContinuousOn
      (fun s : ℝ => nablaKRm04NormSqIntrinsic S 1 s x) (Icc 0 T) := by
    have hj := closed_slab_curvature_norm_continuous (I := I) S hT hgram 1
    have hm : MapsTo (fun t : ℝ => (t,x)) (Icc 0 T) (Icc 0 T ×ˢ (univ : Set M)) :=
      fun t ht => ⟨ht,mem_univ x⟩
    have hp : ContinuousOn (fun t : ℝ => (t,x)) (Icc 0 T) :=
      (continuous_id.prodMk continuous_const).continuousOn
    exact ContinuousOn.comp
      (g := fun q : ℝ × M => nablaKRm04NormSqIntrinsic S 1 q.1 q.2)
      (f := fun t : ℝ => (t,x)) hj hp hm
  intro t ht x
  have hct : ContinuousOn (fun s : ℝ => nablaKRm04NormSqIntrinsic S 1 s x) (Icc 0 t) :=
    (hc x).mono (Icc_subset_Icc le_rfl ht.2)
  exact exists_mem_Icc_nablaRmSupWeight_le (I := I) (M := M) S (t := t) (T := T) ht.1.le ht.2 x hct


theorem shiFirstDerivative_local_nablaRmSupWeight_of_closed_slab
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T a Ksec R r₁ r₂ Clap Cconn : ℝ} (p : M)
    (hT : 0 < T) (ha : 32 ≤ a)
    (hslab : Icc 0 T ⊆ D.carrier) (hreg : Ioc 0 T ⊆ D.regular)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
          (S.base.metric q.1) x₀ q.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hball : IsCompact {y : M |
      riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal R})
    (hKsec : Ksec ≤ 0)
    (hsec : ∀ y : M, riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal R →
      Geometry.Riemannian.SectionalBoundedBelowAt (S.base.metric 0) y Ksec)
    (hu : ∀ s ∈ Icc 0 T, ∀ y : M,
      riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal R →
        nablaKRm04NormSqIntrinsic S 0 s y ≤ 1)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ ≤ R)
    (hClap : 0 ≤ Clap) (hCconn : 0 ≤ Cconn)
    (hlap : InitialDistanceFlowLaplacianBound S T p
      {y : M | riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal R}
      r₁ Ksec Clap Cconn (nablaRmSupWeight S)) :
    ∀ t ∈ Ioc 0 T, ∀ x : M,
      riemannianEDistOf (S.base.metric 0) p x ≤ ENNReal.ofReal r₁ →
        Real.sqrt (nablaKRm04NormSqIntrinsic S 1 t x) ≤
          shiFirstDerivativeLocalConst (Module.finrank ℝ E) a T r₁ r₂ Clap Cconn
            (2 * Real.sqrt T) / Real.sqrt t := by
  obtain ⟨cut⟩ := nonempty_shiInitialDistanceCutoff_of_solution S hS (K := 1) p hT
    hslab hreg hball hKsec hsec hu hr₁ hr₁₂ hr₂R hClap hCconn
    (fun t y => nablaRmSupWeight_nonneg S t y) hlap
  refine shiFirstDerivative_local_of_cutoff_of_positive_time_regular S hS cut hT ha
    (shiInitialCutoffA_nonneg _ _ _ _ _)
    (shiInitialCutoffB_nonneg _ hr₁₂.le hClap)
    (shiInitialCutoffD_nonneg hr₁₂.le hCconn) (by positivity) hreg
    ?_ (closed_slab_bernstein_continuous S hT hgram a)
    (fun t ht x _ => closed_slab_weight_attained S hT hgram t ht x)
  · intro s hs y hy
    apply hu s hs y
    have hmem : y ∈ cut.support := by
      by_contra hn
      rw [cut.support_zero y hn] at hy
      exact lt_irrefl 0 hy
    exact (cut.support_subset_ball hmem).le.trans (ENNReal.ofReal_le_ofReal hr₂R)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/InitialFirstDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/InitialLocalBoundsHorizon.lean ======
section


set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic
open Set Bundle
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem shifted_curvature_norm {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (a t : ℝ) (k : ℕ) (x : M) :
    nablaKRm04NormSqIntrinsic (S.timeShift a) k t x =
      nablaKRm04NormSqIntrinsic S k (t + a) x := by
  unfold nablaKRm04NormSqIntrinsic
  rw [nablaKRm_eq_iterCov, nablaKRm_eq_iterCov]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private theorem shifted_parabolic_operator {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (F : ℝ → M → ℝ)
    {T η t : ℝ} (hT : 0 < T) (hη : 0 ≤ η) (ht : t ∈ Ioc 0 T)
    (hF : ∀ x : M, DifferentiableAt ℝ (fun s => F s x) (t + η)) (x : M) :
    parabolicOperatorWithDrift (flowG S) T (fun _ _ => 0)
        (fun s y => F (s + η) y) t x =
      parabolicOperatorWithDrift (flowG (S.timeShift (-η))) (T + η)
        (fun _ _ => 0) F (t + η) x := by
  have hTf : 0 < T + η := add_pos_of_pos_of_nonneg hT hη
  have htc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
  have htη : t + η ∈ Icc 0 (T + η) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd := (hF x).hasDerivAt.comp t ((hasDerivAt_id t).add_const η)
  have hd' : HasDerivAt (fun s => F (s + η) x) (deriv (fun s => F s x) (t + η)) t := by
    simpa only [mul_one, id_eq, Function.comp_def] using hd
  rw [parabolicOperatorWithDrift_eq, parabolicOperatorWithDrift_eq,
    hd'.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hT) t htc),
    (hF x).hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hTf) (t + η) htη)]
  refine congrArg (fun z : ℝ => deriv (fun s => F s x) (t + η) - z) ?_
  simp only [heatOperatorWithDrift, laplacianAt, driftTerm, flowG,
    SolutionOn.timeShift, SolutionFamily.timeShift, SolutionFamily.connection,
    add_neg_cancel_right, map_zero, zero_apply, add_zero]

private theorem shifted_bernstein_reaction
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T η Astar : ℝ} (hT : 0 < T) (hη : 0 ≤ η) (hAstar : 1 ≤ Astar)
    (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 T) (hreg : t ∈ D.regular) (x : M)
    (hu0 : nablaKRm04NormSqIntrinsic S 0 t x ≤ 1)
    (hIH : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      (t + η) ^ j * nablaKRm04NormSqIntrinsic S j t x ≤ Astar ^ 2) :
    let F := fun s y =>
      shiHigherBernsteinQuantity (S.timeShift (-η)) m (shiHigherShift Astar) (s + η) y
    parabolicOperatorWithDrift (flowG S) T (fun _ _ => 0) F t x ≤
      -(shiHigherBernsteinCoeff Astar / (t + η)) * F t x ^ 2 +
        shiHigherBernsteinConst (Module.finrank ℝ E) m (T + η) Astar / (t + η) := by
  have hreg' : t + η ∈ (D.timeShift (-η)).regular := by
    change t + η + -η ∈ D.regular
    simpa only [add_neg_cancel_right] using hreg
  let F := shiHigherBernsteinQuantity (S.timeShift (-η)) m (shiHigherShift Astar)
  have hd : ∀ y : M, DifferentiableAt ℝ (fun s => F s y) (t + η) :=
    fun y => differentiableAt_shiHigherBernsteinQuantity (S.timeShift (-η))
      (isSolutionOn_timeShift hS (-η)) m (shiHigherShift Astar) hreg' y
  dsimp only
  rw [shifted_parabolic_operator S F hT hη ht hd x]
  apply parabolicOperatorWithDrift_shiHigherBernsteinQuantity_sq_le
    (S.timeShift (-η)) (isSolutionOn_timeShift hS (-η))
    (add_pos_of_pos_of_nonneg hT hη) hAstar m
    (show t + η ∈ Icc 0 (T + η) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (by linarith [ht.1]) hreg' x
  · simpa only [shifted_curvature_norm, add_neg_cancel_right] using hu0
  · intro j hj hjm
    simpa only [shifted_curvature_norm, add_neg_cancel_right] using hIH j hj hjm

private theorem shifted_tpow_curvature_derivative_bound_of_fixedCutoff
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T η Astar eps A : ℝ} (hT : 0 < T) (hη : 0 < η) (hAstar : 1 ≤ Astar)
    (m : ℕ) (cut : ShiFixedCutoff (flowG S) T eps)
    (hreg : Ioc 0 T ⊆ D.regular)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
          (S.base.metric p.1) x₀ p.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {Ω Ω' : Set M} (hsupp : cut.support ⊆ Ω)
    (hone : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω', cut.chi t x = 1)
    (hu0 : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, nablaKRm04NormSqIntrinsic S 0 t x ≤ 1)
    (hIH : ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
      (t + η) ^ j * nablaKRm04NormSqIntrinsic S j t x ≤ Astar ^ 2)
    (hinit : ∀ x ∈ Ω, η ^ (m + 1) * nablaKRm04NormSqIntrinsic S (m + 1) 0 x ≤ A)
    (hA : 0 ≤ A) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Ω',
      (t + η) ^ (m + 1) * nablaKRm04NormSqIntrinsic S (m + 1) t x ≤
      max ((shiHigherShift Astar + Astar ^ 2) * A)
        (bernsteinMaximumBound (shiHigherBernsteinCoeff Astar)
          (shiHigherBernsteinConst (Module.finrank ℝ E) m (T + η) Astar) eps (T + η)) /
        shiHigherShift Astar := by
  let a := shiHigherShift Astar
  let F := fun t y => shiHigherBernsteinQuantity (S.timeShift (-η)) m a (t + η) y
  have hF (t : ℝ) (x : M) : F t x =
      (a + (t + η) ^ m * nablaKRm04NormSqIntrinsic S m t x) *
        ((t + η) ^ (m + 1) * nablaKRm04NormSqIntrinsic S (m + 1) t x) := by
    simp only [F, shiHigherBernsteinQuantity, shiWeightedNormSq,
      shifted_curvature_norm, add_neg_cancel_right]
  have hnonneg : ∀ t ∈ Icc 0 T, ∀ x : M, 0 ≤ F t x := by
    intro t ht x
    exact shiHigherBernsteinQuantity_nonneg (S.timeShift (-η)) m
      (shiHigherShift_pos Astar).le (by linarith [ht.1]) x
  have hmem : ∀ t ∈ Icc 0 T, ∀ x : M, 0 < cut.chi t x → x ∈ Ω := by
    intro t ht x hx
    by_contra h
    have hz := cut.support_zero t ht x (fun hx' => h (hsupp hx'))
    rw [hz] at hx
    exact lt_irrefl 0 hx
  have hinitF : ∀ x : M, cut.chi 0 x * F 0 x ≤ (a + Astar ^ 2) * A := by
    intro x
    have hchi := cut.range 0 ⟨le_rfl, hT.le⟩ x
    by_cases hx : 0 < cut.chi 0 x
    · have hxΩ := hmem 0 ⟨le_rfl, hT.le⟩ x hx
      have hX : η ^ m * nablaKRm04NormSqIntrinsic S m 0 x ≤ Astar ^ 2 := by
        by_cases hm : m = 0
        · subst m
          simp only [pow_zero, one_mul]
          nlinarith [hu0 0 ⟨le_rfl, hT.le⟩ x hxΩ]
        · exact (by simpa only [zero_add] using hIH m (by omega) le_rfl 0 ⟨le_rfl, hT.le⟩ x hxΩ)
      have hY := hinit x hxΩ
      have hX0 := nablaKRm04NormSqIntrinsic_nonneg S m 0 x
      have hY0 := mul_nonneg (pow_pos hη (m+1)).le (nablaKRm04NormSqIntrinsic_nonneg S (m+1) 0 x)
      have hbound : F 0 x ≤ (a + Astar ^ 2) * A := by
        rw [hF, zero_add]
        exact mul_le_mul (by linarith : a + _ ≤ a + Astar ^ 2) hY hY0
          (add_nonneg (shiHigherShift_pos Astar).le (sq_nonneg Astar))
      exact (mul_le_of_le_one_left (hnonneg 0 ⟨le_rfl, hT.le⟩ x) hchi.2).trans hbound
    · have hz : cut.chi 0 x = 0 := le_antisymm (le_of_not_gt hx) hchi.1
      rw [hz, zero_mul]
      exact mul_nonneg (add_nonneg (shiHigherShift_pos Astar).le (sq_nonneg Astar)) hA
  have hcont : ContinuousOn (fun p : ℝ × M => F p.1 p.2) (spacetimeSlab (M := M) T) := by
    have hn (j : ℕ) : ContinuousOn (fun p : ℝ × M => nablaKRm04NormSqIntrinsic S j p.1 p.2)
        (Icc 0 T ×ˢ univ) := by
      have hh := (covariantRiemannNormSq_contMDiffOn S.base.metric (Icc 0 T)
        (uniqueDiffOn_Icc hT) hgram j).continuousOn
      apply hh.congr
      intro p _
      dsimp only
      unfold nablaKRm04NormSqIntrinsic
      rw [nablaKRm_eq_iterCov]
      rfl
    have hw : ContinuousOn (fun p : ℝ × M => p.1 + η) (Icc 0 T ×ˢ univ) :=
      continuous_fst.continuousOn.add continuousOn_const
    have hh := ((continuousOn_const (c := a)).add ((hw.pow m).mul (hn m))).mul
      ((hw.pow (m+1)).mul (hn (m+1)))
    exact hh.congr (fun p _ => hF p.1 p.2)
  have hd : ∀ t ∈ Icc 0 T, 0 < t → ∀ x : M,
      DifferentiableWithinAt ℝ (fun s => F s x) (Icc 0 T) t := by
    intro t ht hp x
    have hreg' : t + η ∈ (D.timeShift (-η)).regular := by
      change t + η + -η ∈ D.regular
      simpa only [add_neg_cancel_right] using hreg ⟨hp, ht.2⟩
    exact ((differentiableAt_shiHigherBernsteinQuantity (S.timeShift (-η))
      (isSolutionOn_timeShift hS (-η)) m a hreg' x).comp t
        (differentiableAt_id.add_const η)).differentiableWithinAt
  have hspace (t : ℝ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (F t) :=
    contMDiff_shiHigherBernsteinQuantity (S.timeShift (-η)) m a (t + η)
  have hbound := bernstein_maximum_of_fixed_cutoff_of_initial_bound cut F hT
    (shiHigherBernsteinCoeff_pos Astar)
    (shiHigherBernsteinConst_nonneg (add_pos_of_pos_of_nonneg hT hη.le).le
      (zero_le_one.trans hAstar) (Module.finrank ℝ E) m) hη.le
    hnonneg hinitF hcont hd
    (fun t _ _ x => (hspace t).contMDiffAt.mdifferentiableAt (by simp))
    (fun t _ _ x => gradientFun_mdiffAt ((flowG S).metric t) (hspace t) x)
    (fun t ht hp x hx => shifted_bernstein_reaction S hS hT hη.le hAstar m
      ⟨hp, ht.2⟩ (hreg ⟨hp, ht.2⟩) x (hu0 t ht x (hmem t ht x hx))
      (fun j hj hjm => hIH j hj hjm t ht x (hmem t ht x hx)))
  intro t ht x hx
  have hb := hbound t ht x
  rw [hone t ht x hx, one_mul, hF] at hb
  have hx0 := nablaKRm04NormSqIntrinsic_nonneg S m t x
  have hx1 := nablaKRm04NormSqIntrinsic_nonneg S (m+1) t x
  have htη : 0 ≤ t + η := add_nonneg ht.1 hη.le
  apply (le_div_iff₀ (shiHigherShift_pos Astar)).mpr
  have hsecond : a * ((t+η) ^ (m+1) * nablaKRm04NormSqIntrinsic S (m+1) t x) ≤
      (a + (t+η)^m * nablaKRm04NormSqIntrinsic S m t x) *
        ((t+η) ^ (m+1) * nablaKRm04NormSqIntrinsic S (m+1) t x) := by
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg (pow_nonneg htη m) hx0))
      (mul_nonneg (pow_nonneg htη (m+1)) hx1)
  nlinarith [hsecond.trans hb]

universe u

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] in
theorem exists_uniform_curvature_derivative_bound_of_bounded_horizon_fixedCutoffs
    (N : ℕ) (T : ℝ) (eps : Fin N → ℝ) (A : ℕ → ℝ)
    (hA : ∀ j, 1 ≤ j → j ≤ N → 0 ≤ A j) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace H X]
      [IsManifold I ∞ X] [T2Space X], ∀ (D : RealTimeInterval)
      (S : SolutionOn (I := I) (M := X) D), ∀ θ : ℝ, 0 < θ → θ ≤ T → IsSolutionOn S →
      Ioc 0 θ ⊆ D.regular →
      (∀ (x₀ : X) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × X => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
            (S.base.metric p.1) x₀ p.2 i j)
          (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
      ∀ (Ω : ℕ → Set X) (fc : ∀ k : Fin N, ShiFixedCutoff (flowG S) θ (eps k)),
      (∀ k, k < N → Ω (k + 1) ⊆ Ω k) →
      (∀ k : Fin N, (fc k).support ⊆ Ω k.val) →
      (∀ k : Fin N, ∀ t ∈ Icc 0 θ, ∀ x ∈ Ω (k.val + 1), (fc k).chi t x = 1) →
      (∀ t ∈ Icc 0 θ, ∀ x ∈ Ω 0, nablaKRm04NormSqIntrinsic S 0 t x ≤ 1) →
      (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Ω 0, nablaKRm04NormSqIntrinsic S k 0 x ≤ A k) →
      ∀ k ≤ N, ∀ t ∈ Icc 0 θ, ∀ x ∈ Ω N,
        nablaKRm04NormSqIntrinsic S k t x ≤ B := by
  classical
  let Good := fun (X : Type u) [TopologicalSpace X] [ChartedSpace H X]
      [IsManifold I ∞ X] [T2Space X] (D : RealTimeInterval)
      (S : SolutionOn (I := I) (M := X) D) (θ : ℝ)
      (Ω : ℕ → Set X) (fc : ∀ k : Fin N, ShiFixedCutoff (flowG S) θ (eps k)) =>
    IsSolutionOn S ∧ Ioc 0 θ ⊆ D.regular ∧
      (∀ (x₀ : X) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × X => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
            (S.base.metric p.1) x₀ p.2 i j)
          (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ k, k < N → Ω (k + 1) ⊆ Ω k) ∧
      (∀ k : Fin N, (fc k).support ⊆ Ω k.val) ∧
      (∀ k : Fin N, ∀ t ∈ Icc 0 θ, ∀ x ∈ Ω (k.val + 1), (fc k).chi t x = 1) ∧
      (∀ t ∈ Icc 0 θ, ∀ x ∈ Ω 0, nablaKRm04NormSqIntrinsic S 0 t x ≤ 1) ∧
      (∀ k, 1 ≤ k → k ≤ N → ∀ x ∈ Ω 0, nablaKRm04NormSqIntrinsic S k 0 x ≤ A k)
  have hb : ∀ m : ℕ, m ≤ N → ∃ B : ℝ, 1 ≤ B ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace H X]
      [IsManifold I ∞ X] [T2Space X], ∀ (D : RealTimeInterval) (S : SolutionOn (I := I) (M := X) D)
        (θ : ℝ) (Ω : ℕ → Set X) (fc : ∀ k : Fin N, ShiFixedCutoff (flowG S) θ (eps k)),
      0 < θ → θ ≤ T → Good X D S θ Ω fc → ∀ k ≤ m, ∀ t ∈ Icc 0 θ, ∀ x ∈ Ω m,
        (t + 1) ^ k * nablaKRm04NormSqIntrinsic S k t x ≤ B ^ 2 := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨1, le_rfl, ?_⟩
      intro X _ _ _ _ D S θ Ω fc hθ hθT h k hk t ht x hx
      have he : k = 0 := by omega
      subst k
      simpa only [pow_zero, one_mul, one_pow] using h.2.2.2.2.2.2.1 t ht x hx
    | succ m ih =>
      intro hm
      obtain ⟨B, hB, hbound⟩ := ih (by omega)
      let step := max ((shiHigherShift B + B ^ 2) * A (m+1))
        (bernsteinMaximumBound (shiHigherBernsteinCoeff B)
          (shiHigherBernsteinConst (Module.finrank ℝ E) m (T+1) B) (eps ⟨m, by omega⟩) (T+1)) /
          shiHigherShift B
      have hstep0 : 0 ≤ step := div_nonneg
        ((zero_le_one.trans (one_le_bernsteinMaximumBound _ _ _ _)).trans (le_max_right _ _))
        (shiHigherShift_pos B).le
      refine ⟨max B (Real.sqrt step), hB.trans (le_max_left _ _), ?_⟩
      intro X _ _ _ _ D S θ Ω fc hθ hθT h k hk t ht x hx
      obtain ⟨hS, hreg, hgram, hnest, hsupp, hone, hu0, hinit⟩ := h
      have hΩ0 : ∀ r, r ≤ N → Ω r ⊆ Ω 0 := by
        intro r
        induction r with
        | zero => exact fun _ => Subset.rfl
        | succ r ih => exact fun hr => (hnest r (by omega)).trans (ih (by omega))
      have hprev : ∀ j ≤ m, ∀ s ∈ Icc 0 θ, ∀ y ∈ Ω m,
          (s+1)^j * nablaKRm04NormSqIntrinsic S j s y ≤ B^2 :=
        hbound X D S θ Ω fc hθ hθT ⟨hS, hreg, hgram, hnest, hsupp, hone, hu0, hinit⟩
      by_cases hkm : k ≤ m
      · exact (hprev k hkm t ht x (hnest m (by omega) hx)).trans
          (pow_le_pow_left₀ (zero_le_one.trans hB) (le_max_left _ _) 2)
      · have he : k = m+1 := by omega
        subst k
        have hlocal := shifted_tpow_curvature_derivative_bound_of_fixedCutoff S hS hθ
          (η := 1) zero_lt_one hB m (fc ⟨m, by omega⟩) hreg hgram (hsupp ⟨m, by omega⟩)
          (hone ⟨m, by omega⟩)
          (fun s hs y hy => hu0 s hs y (hΩ0 m (by omega) hy))
          (fun j _ hj => hprev j hj)
          (fun y hy => by
            simpa only [one_pow, one_mul] using
              (hinit (m+1) (by omega) hm y (hΩ0 m (by omega) hy)))
          (hA (m+1) (by omega) hm)
        have hnumeric :
            bernsteinMaximumBound (shiHigherBernsteinCoeff B)
              (shiHigherBernsteinConst (Module.finrank ℝ E) m (θ + 1) B)
              (eps ⟨m, by omega⟩) (θ + 1) ≤
            bernsteinMaximumBound (shiHigherBernsteinCoeff B)
              (shiHigherBernsteinConst (Module.finrank ℝ E) m (T + 1) B)
              (eps ⟨m, by omega⟩) (T + 1) := by
          apply bernsteinMaximumBound_mono (shiHigherBernsteinCoeff_pos B)
            ((shiHigherBernsteinConst_mono_time _ _ B (zero_le_one.trans hB))
              (show θ+1 ∈ Ici 0 by change 0 ≤ θ+1; linarith)
              (show T + 1 ∈ Ici 0 by change 0 ≤ T + 1; linarith)
              (by linarith))
            (by positivity) (by linarith)
            (fc ⟨m,by omega⟩).err_nonneg le_rfl
        have hval : (t+1)^(m+1) * nablaKRm04NormSqIntrinsic S (m+1) t x ≤ step :=
          (hlocal t ht x hx).trans
            (div_le_div_of_nonneg_right (max_le_max le_rfl hnumeric) (shiHigherShift_pos B).le)
        have hsqrt : step ≤ (max B (Real.sqrt step))^2 := by
          have hh := pow_le_pow_left₀ (Real.sqrt_nonneg step)
            (le_max_right B (Real.sqrt step)) 2
          rwa [Real.sq_sqrt hstep0] at hh
        exact hval.trans hsqrt
  obtain ⟨B, hB, hbound⟩ := hb N le_rfl
  refine ⟨B^2, by nlinarith, ?_⟩
  intro X _ _ _ _ D S θ hθ hθT hS hreg hgram Ω fc hnest hsupp hone hu0 hinit k hk t ht x hx
  have hh := hbound X D S θ Ω fc hθ hθT
    ⟨hS, hreg, hgram, hnest, hsupp, hone, hu0, hinit⟩ k hk t ht x hx
  have hw : 1 ≤ (t+1)^k := one_le_pow₀ (by linarith [ht.1])
  exact (le_mul_of_one_le_left (nablaKRm04NormSqIntrinsic_nonneg S k t x) hw).trans hh

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/InitialLocalBoundsHorizon.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/InitialLocalCutoffHorizon.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem curvature_norm_continuous
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {T : ℝ} (hT : 0 < T)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
          (S.base.metric q.1) x₀ q.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) (k : ℕ) (x : M) :
    ContinuousOn (fun t => nablaKRm04NormSqIntrinsic S k t x) (Icc 0 T) := by
  have hn : ContinuousOn
      (fun q : ℝ × M => nablaKRm04NormSqIntrinsic S k q.1 q.2) (Icc 0 T ×ˢ univ) := by
    have hh := (covariantRiemannNormSq_contMDiffOn S.base.metric (Icc 0 T)
      (uniqueDiffOn_Icc hT) hgram k).continuousOn
    apply hh.congr
    intro q _
    dsimp only
    unfold nablaKRm04NormSqIntrinsic
    rw [nablaKRm_eq_iterCov]
    rfl
  exact ContinuousOn.comp
    (g := fun q : ℝ × M => nablaKRm04NormSqIntrinsic S k q.1 q.2)
    (f := fun t : ℝ => (t,x)) hn (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht,mem_univ x⟩)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem initial_laplacian_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hslab : Icc 0 T ⊆ D.carrier) (hreg : Ioc 0 T ⊆ D.regular)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
          (S.base.metric q.1) x₀ q.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (p : M)
    (hu : ∀ t ∈ Icc 0 T, ∀ y : M,
      riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal R →
        nablaKRm04NormSqIntrinsic S 0 t y ≤ 1) :
    ∀ r ∈ Ioc (R/2) R,
      InitialDistanceFlowLaplacianBound S T p
        {y : M | riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal R}
        r (-1) (shiLocalClap (Module.finrank ℝ E) T R)
        (shiLocalCconn (Module.finrank ℝ E) T) (nablaRmSupWeight S) := by
  have hlap := initialDistanceFlowLaplacianBound_of_metric_regular (Ksec := -1) S hS p hT
    hslab hreg hgram (B := {y : M | riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal R}) hu (show 0 < R/2 by positivity)
  intro r hr
  rw [← shiLocalClap_eq (Module.finrank ℝ E) T R (show Real.sqrt (-(-1:ℝ)) = 1 by norm_num),
    ← shiLocalCconn_eq (Module.finrank ℝ E) T]
  exact hlap.mono_radius hr.1.le

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private def cutoffMonoError {G : MetricConnectionFamily (I := I) (M := M) ℝ}
    {T e e' : ℝ} (cut : ShiFixedCutoff G T e) (hee : e ≤ e') : ShiFixedCutoff G T e' where
  chi := cut.chi
  support := cut.support
  err_nonneg := cut.err_nonneg.trans hee
  support_compact := cut.support_compact
  support_zero := cut.support_zero
  range := cut.range
  joint_cont := cut.joint_cont
  lower_support := by
    intro t ht htpos x hx
    obtain ⟨low⟩ := cut.lower_support t ht htpos x hx
    refine ⟨{ low with grad_sq_le := ?_, parabolic_le := low.parabolic_le.trans hee }⟩
    have hn : 0 ≤ low.phi t x := low.eq_at.symm ▸ (cut.range t ht x).1
    exact low.grad_sq_le.trans (mul_le_mul_of_nonneg_right hee hn)

universe u
omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
private theorem initial_curvature_derivative_bound_of_unit_curvature_bounded_horizon
    (N : ℕ) (T R : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : ∀ j, 1 ≤ j → j ≤ N → 0 ≤ A j) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace H X]
      [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X],
      ∀ (D : RealTimeInterval) (S : SolutionOn (I := I) (M := X) D),
      ∀ θ : ℝ, 0 < θ → θ ≤ T → IsSolutionOn S →
      Icc 0 θ ⊆ D.carrier → Ioc 0 θ ⊆ D.regular →
      (∀ (x₀ : X) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × X => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
            (S.base.metric q.1) x₀ q.2 i j)
          (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
      ∀ p : X,
      IsCompact {x : X | riemannianEDistOf (S.base.metric 0) p x ≤ ENNReal.ofReal R} →
      (∀ t ∈ Icc 0 θ, ∀ x : X,
        riemannianEDistOf (S.base.metric 0) p x ≤ ENNReal.ofReal R →
          nablaKRm04NormSqIntrinsic S 0 t x ≤ 1) →
      (∀ j, 1 ≤ j → j ≤ N → ∀ x : X,
        riemannianEDistOf (S.base.metric 0) p x ≤ ENNReal.ofReal R →
          nablaKRm04NormSqIntrinsic S j 0 x ≤ A j) →
      ∀ j ≤ N, ∀ t ∈ Icc 0 θ, ∀ x : X,
        riemannianEDistOf (S.base.metric 0) p x ≤ ENNReal.ofReal (R/2) →
          nablaKRm04NormSqIntrinsic S j t x ≤ B := by
  classical
  let Clap := shiLocalClap (Module.finrank ℝ E) T R
  let Cconn := shiLocalCconn (Module.finrank ℝ E) T
  let Hb := shiLocalFirstDerivativeConst (Module.finrank ℝ E) T R Clap Cconn
  let eps := fun k : Fin N =>
    shiLocalCutoffError (Module.finrank ℝ E) T R Clap Cconn Hb k.val
  obtain ⟨B,hB,hbound⟩ :=
    exists_uniform_curvature_derivative_bound_of_bounded_horizon_fixedCutoffs
    (I := I) N T eps A hA
  refine ⟨B,hB,?_⟩
  intro X _ _ _ _ _ D S θ hθ hθT hS hslab hreg hgram p hball hu hinit
  let Clapθ := shiLocalClap (Module.finrank ℝ E) θ R
  let Cconnθ := shiLocalCconn (Module.finrank ℝ E) θ
  let Hbθ := shiLocalFirstDerivativeConst (Module.finrank ℝ E) θ R Clapθ Cconnθ
  have hClap : 0 ≤ Clapθ := shiLocalClap_nonneg _ _ hR
  have hCconn : 0 ≤ Cconnθ := shiLocalCconn_nonneg _ _
  have hHb0 : 0 ≤ Hbθ := shiLocalFirstDerivativeConst_nonneg _ _ _ _ _
  have hsec : ∀ y : X, riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal R →
      Geometry.Riemannian.SectionalBoundedBelowAt (S.base.metric 0) y (-1) := by
    intro y hy
    apply sectionalBoundedBelowAt_of_curvature_bound S zero_le_one y
    simpa only [one_pow] using hu 0 ⟨le_rfl,hθ.le⟩ y hy
  have hlap := initial_laplacian_bound S hS hθ hR hslab hreg hgram p hu
  have hHb := shiFirstDerivative_local_nablaRmSupWeight_of_closed_slab S hS
    (a := 32) (r₁ := 3*R/4) (r₂ := R) p hθ le_rfl hslab hreg hgram hball
    (by norm_num) hsec hu (by positivity) (by linarith) le_rfl hClap hCconn
    (hlap (3*R/4) ⟨by linarith,by linarith⟩)
  have hcut : ∀ k : Fin N, ∃ fc : ShiFixedCutoff (flowG S) θ (eps k),
      (∀ t : ℝ, ∀ x : X, riemannianEDistOf (S.base.metric 0) p x ≤
        ENNReal.ofReal (shiLocalRadius R (k.val+1)) → fc.chi t x = 1) ∧
      fc.support ⊆ {x : X | riemannianEDistOf (S.base.metric 0) p x <
        ENNReal.ofReal (shiLocalRadius R k.val)} := by
    intro k
    obtain ⟨fc,hone,hsupp⟩ := exists_shiFixedCutoff_ball_error_of_curvature_continuousOn
      S hS p hθ hslab hreg (curvature_norm_continuous S hθ hgram 1) hball (by norm_num) hsec hu
      (shiLocalRadius_pos hR _) (shiLocalRadius_succ_lt hR _) (shiLocalRadius_le hR _)
      hClap hCconn
      (hlap (shiLocalRadius R (k.val+1))
        ⟨half_lt_shiLocalRadius hR _,shiLocalRadius_le hR _⟩) hHb0
      (fun t ht x hx => hHb t ht x (hx.trans (ENNReal.ofReal_le_ofReal (by
        have hb := shiLocalRadius_antitone hR (Nat.zero_le k.val)
        rwa [shiLocalRadius_zero] at hb))))
    have hClapT : Clapθ ≤ Clap := shiLocalClap_mono _ hR hθT
    have hCconnT : Cconnθ ≤ Cconn := shiLocalCconn_mono _ hθT
    have hHbT : Hbθ ≤ Hb := shiLocalFirstDerivativeConst_mono _ hR hθ.le hθT
      hClap hClapT hCconn hCconnT
    have he : shiLocalCutoffError (Module.finrank ℝ E) θ R Clapθ Cconnθ Hbθ k.val ≤ eps k :=
      shiLocalCutoffError_mono _ hR hθT hClapT hCconn hCconnT hHb0 hHbT k.val
    exact ⟨cutoffMonoError fc he,hone,fun y hy => hsupp hy⟩
  choose fc hone hsupp using hcut
  let Ω := fun k : ℕ => {x : X | riemannianEDistOf (S.base.metric 0) p x ≤
    ENNReal.ofReal (shiLocalRadius R k)}
  have houter (x : X) (hx : x ∈ Ω 0) :
      riemannianEDistOf (S.base.metric 0) p x ≤ ENNReal.ofReal R :=
    hx.trans (ENNReal.ofReal_le_ofReal (shiLocalRadius_le hR _))
  intro j hj t ht x hx
  apply hbound X D S θ hθ hθT hS hreg hgram Ω fc
    (fun k _ x hx => hx.trans (ENNReal.ofReal_le_ofReal
      (shiLocalRadius_antitone hR (Nat.le_succ k))))
    (fun k x hx => show riemannianEDistOf (S.base.metric 0) p x ≤
      ENNReal.ofReal (shiLocalRadius R k.val) from (hsupp k hx).le)
    (fun k t _ x hx => hone k t x hx)
    (fun t ht x hx => hu t ht x (houter x hx))
    (fun k hk hkN y hy => hinit k hk hkN y (houter y hy)) j hj t ht x
  exact hx.trans (ENNReal.ofReal_le_ofReal (half_lt_shiLocalRadius hR N).le)

end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.PDE.RicciFlow
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

universe u

theorem exists_uniform_initial_curvature_derivative_bound_on_compact_ball_bounded_horizon
    (N : ℕ) (T R K : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : ∀ j, 1 ≤ j → j ≤ N → 0 ≤ A j) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace H X]
      [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X],
      ∀ (D : RealTimeInterval)
      (S : SolutionOn (I := I) (M := X) D), ∀ θ : ℝ, 0 < θ → θ ≤ T → IsSolutionOn S →
      Icc 0 θ ⊆ D.carrier → Ioc 0 θ ⊆ D.regular →
      (∀ (x₀ : X) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × X => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
            (S.base.metric p.1) x₀ p.2 i j)
          (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
      ∀ p : X,
      IsCompact {x : X | riemannianEDistOf (S.base.metric 0) p x ≤ ENNReal.ofReal R} →
      (∀ t ∈ Icc 0 θ, ∀ x : X,
        riemannianEDistOf (S.base.metric 0) p x ≤ ENNReal.ofReal R →
          nablaKRm04NormSqIntrinsic S 0 t x ≤ K) →
      (∀ k, 1 ≤ k → k ≤ N → ∀ x : X,
        riemannianEDistOf (S.base.metric 0) p x ≤ ENNReal.ofReal R →
          nablaKRm04NormSqIntrinsic S k 0 x ≤ A k) →
      ∀ k ≤ N, ∀ t ∈ Icc 0 θ, ∀ x : X,
        riemannianEDistOf (S.base.metric 0) p x ≤ ENNReal.ofReal (R / 2) →
          nablaKRm04NormSqIntrinsic S k t x ≤ B := by
  let c : ℝ := max 1 K
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc : 0 < c := zero_lt_one.trans_le hc1
  let A' := fun k => c⁻¹ ^ (2 + k) * A k
  have hA' : ∀ j, 1 ≤ j → j ≤ N → 0 ≤ A' j := by
    intro j hj hjN
    exact mul_nonneg (pow_nonneg (inv_pos.mpr hc).le _) (hA j hj hjN)
  obtain ⟨B, hB, hbound⟩ :=
    initial_curvature_derivative_bound_of_unit_curvature_bounded_horizon
      (I := I) N (c*T) (Real.sqrt c * R)
    (mul_pos (Real.sqrt_pos.mpr hc) hR) A' hA'
  refine ⟨c^(2+N)*B, ?_, ?_⟩
  · have hp : 1 ≤ c^(2+N) := one_le_pow₀ hc1
    nlinarith
  · intro X _ _ _ _ _ D S θ hθ hθT hS hslab hreg hgram p hcompact hcurv hinit k hk t ht x hx
    have hzero : (0 : ℝ) ∈ D.carrier := hslab ⟨le_rfl, hθ.le⟩
    let P := parabolicSolution S 0 c hc hzero
    have hP : IsSolutionOn P := parabolicSolution_isSolutionOn S hS 0 c hc hzero
    have htime : ∀ s ∈ Icc 0 (c*θ), s / c ∈ Icc 0 θ := by
      intro s hs
      refine ⟨div_nonneg hs.1 hc.le, (div_le_iff₀ hc).mpr ?_⟩
      simpa only [mul_comm] using hs.2
    have hpslab : Icc 0 (c*θ) ⊆ (parabolicInterval D 0 c hzero).carrier := by
      intro s hs
      change parabolicTime 0 c s ∈ D.carrier
      simpa only [parabolicTime, zero_add] using hslab (htime s hs)
    have hpreg : Ioc 0 (c*θ) ⊆ (parabolicInterval D 0 c hzero).regular := by
      intro s hs
      change parabolicTime 0 c s ∈ D.regular
      simpa only [parabolicTime, zero_add] using
        hreg ⟨div_pos hs.1 hc, (htime s ⟨hs.1.le,hs.2⟩).2⟩
    have hmetric0 : P.base.metric 0 = scaleMetric c hc (S.base.metric 0) := by
      simp only [P, parabolicSolution, parabolicFamily, parabolicTime, zero_div, zero_add]
    have hpgram : ∀ (x₀ : X) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × X => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
            (P.base.metric q.1) x₀ q.2 i j)
          (Icc 0 (c*θ) ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
      intro x₀ i j
      have hm : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
          (fun q : ℝ × X => (q.1/c,q.2)) :=
        (contMDiff_fst.div_const c).prodMk contMDiff_snd
      have hmap : MapsTo (fun q : ℝ × X => (q.1/c,q.2))
          (Icc 0 (c*θ) ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)
          (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
        fun q hq => ⟨htime q.1 hq.1,hq.2⟩
      have hh := (contMDiffOn_const (c := c)).mul
        ((hgram x₀ i j).comp hm.contMDiffOn hmap)
      apply hh.congr
      intro q _
      simp only [Function.comp_def, P, parabolicSolution, parabolicFamily,
        parabolicTime, zero_add, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply,
        scaleMetric_inner, Pi.mul_apply]
    have hball (r : ℝ) : {y : X | riemannianEDistOf (P.base.metric 0) p y ≤
        ENNReal.ofReal (Real.sqrt c*r)} =
      {y : X | riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal r} := by
      rw [hmetric0]
      exact closedBall_scaleMetric_eq (S.base.metric 0) c hc p r
    have hpcompact : IsCompact {y : X | riemannianEDistOf (P.base.metric 0) p y ≤
        ENNReal.ofReal (Real.sqrt c*R)} := by
      rw [hball R]
      exact hcompact
    have hpcurv : ∀ s ∈ Icc 0 (c*θ), ∀ y : X,
        riemannianEDistOf (P.base.metric 0) p y ≤ ENNReal.ofReal (Real.sqrt c*R) →
          nablaKRm04NormSqIntrinsic P 0 s y ≤ 1 := by
      intro s hs y hy
      have hy' : riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal R := by
        change y ∈ {y : X | riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal R}
        rw [← hball R]
        exact hy
      rw [parabolicNablaKRmNormSq S 0 c hc hzero]
      have hraw := hcurv (s/c) (htime s hs) y hy'
      have hK : K ≤ c^2 := by
        have hKc : K ≤ c := le_max_right _ _
        nlinarith
      have heq : c⁻¹^2 * c^2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hc.ne', one_pow]
      simpa only [parabolicTime, zero_add, heq] using
        mul_le_mul_of_nonneg_left (hraw.trans hK) (sq_nonneg c⁻¹)
    have hpinit : ∀ j, 1 ≤ j → j ≤ N → ∀ y : X,
        riemannianEDistOf (P.base.metric 0) p y ≤ ENNReal.ofReal (Real.sqrt c*R) →
          nablaKRm04NormSqIntrinsic P j 0 y ≤ A' j := by
      intro j hj hjN y hy
      have hy' : riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal R := by
        change y ∈ {y : X | riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal R}
        rw [← hball R]
        exact hy
      rw [parabolicNablaKRmNormSq S 0 c hc hzero]
      simpa only [A',parabolicTime,zero_div,zero_add] using
        mul_le_mul_of_nonneg_left (hinit j hj hjN y hy') (pow_nonneg (inv_pos.mpr hc).le _)
    have hpt : c*t ∈ Icc 0 (c*θ) :=
      ⟨mul_nonneg hc.le ht.1,mul_le_mul_of_nonneg_left ht.2 hc.le⟩
    have hpx : riemannianEDistOf (P.base.metric 0) p x ≤
        ENNReal.ofReal (Real.sqrt c*R/2) := by
      have hx' : x ∈ {y : X | riemannianEDistOf (P.base.metric 0) p y ≤
          ENNReal.ofReal (Real.sqrt c*(R/2))} := by rw [hball];exact hx
      simpa only [Set.mem_ofPred_eq, mul_div_assoc] using hx'
    have hb := hbound X _ P (c*θ) (mul_pos hc hθ) (mul_le_mul_of_nonneg_left hθT hc.le)
      hP hpslab hpreg hpgram p hpcompact hpcurv hpinit k hk (c*t) hpt x hpx
    rw [parabolicNablaKRmNormSq S 0 c hc hzero] at hb
    simp only [parabolicTime,zero_add,mul_div_cancel_left₀ t hc.ne'] at hb
    have hmul := mul_le_mul_of_nonneg_left hb (pow_pos hc (2+k)).le
    have heq : c^(2+k) * (c⁻¹^(2+k) * nablaKRm04NormSqIntrinsic S k t x) =
        nablaKRm04NormSqIntrinsic S k t x := by
      rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ hc.ne',one_pow,one_mul]
    rw [heq] at hmul
    have hp : c^(2+k) ≤ c^(2+N) := pow_le_pow_right₀ hc1 (by omega)
    exact hmul.trans (mul_le_mul_of_nonneg_right hp (zero_le_one.trans hB))

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/InitialLocalCutoffHorizon.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/InitialLocalEndpointHorizon.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u
theorem exists_uniform_initial_curvature_derivative_bound_on_compact_ball_of_open_regular_interval
    (N : ℕ) (T R K : ℝ) (hR : 0 < R) (A : ℕ → ℝ)
    (hA : ∀ j, 1 ≤ j → j ≤ N → 0 ≤ A j) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace H X]
      [IsManifold I ∞ X] [T2Space X] [SigmaCompactSpace X],
      ∀ (D : RealTimeInterval)
      (S : SolutionOn (I := I) (M := X) D), ∀ θ : ℝ, 0 < θ → θ ≤ T → IsSolutionOn S →
      Icc 0 θ ⊆ D.carrier → Ioo 0 θ ⊆ D.regular →
      (∀ (x₀ : X) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × X => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
            (S.base.metric p.1) x₀ p.2 i j)
          (Icc 0 θ ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) →
      ∀ p : X,
      IsCompact {x : X | riemannianEDistOf (S.base.metric 0) p x ≤ ENNReal.ofReal R} →
      (∀ t ∈ Icc 0 θ, ∀ x : X,
        riemannianEDistOf (S.base.metric 0) p x ≤ ENNReal.ofReal R →
          nablaKRm04NormSqIntrinsic S 0 t x ≤ K) →
      (∀ k, 1 ≤ k → k ≤ N → ∀ x : X,
        riemannianEDistOf (S.base.metric 0) p x ≤ ENNReal.ofReal R →
          nablaKRm04NormSqIntrinsic S k 0 x ≤ A k) →
      ∀ k ≤ N, ∀ t ∈ Icc 0 θ, ∀ x : X,
        riemannianEDistOf (S.base.metric 0) p x ≤ ENNReal.ofReal (R / 2) →
          nablaKRm04NormSqIntrinsic S k t x ≤ B := by
  obtain ⟨B, hB, hbound⟩ :=
    exists_uniform_initial_curvature_derivative_bound_on_compact_ball_bounded_horizon
    (I := I) N T R K hR A hA
  refine ⟨B,hB,?_⟩
  intro X _ _ _ _ _ D S θ hθ hθT hS hslab hreg hgram p hcompact hu hinit j hj t ht x hx
  have hc : ContinuousOn (fun t : ℝ => nablaKRm04NormSqIntrinsic S j t x) (Icc 0 θ) := by
    have hn : ContinuousOn
        (fun q : ℝ × X => nablaKRm04NormSqIntrinsic S j q.1 q.2) (Icc 0 θ ×ˢ univ) := by
      have hh := (covariantRiemannNormSq_contMDiffOn S.base.metric (Icc 0 θ)
        (uniqueDiffOn_Icc hθ) hgram j).continuousOn
      apply hh.congr
      intro q _
      dsimp only
      unfold nablaKRm04NormSqIntrinsic
      rw [nablaKRm_eq_iterCov]
      rfl
    exact ContinuousOn.comp
      (g := fun q : ℝ × X => nablaKRm04NormSqIntrinsic S j q.1 q.2)
      (f := fun s : ℝ => (s,x)) hn (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs,mem_univ x⟩)
  have hshort : ∀ s ∈ Ioo 0 θ, nablaKRm04NormSqIntrinsic S j s x ≤ B := by
    intro s hs
    apply hbound X D S s hs.1 (hs.2.le.trans hθT) hS
      (fun r hr => hslab ⟨hr.1,hr.2.trans hs.2.le⟩)
      (fun r hr => hreg ⟨hr.1,hr.2.trans_lt hs.2⟩)
      (fun y i k => (hgram y i k).mono
        (prod_mono (Icc_subset_Icc le_rfl hs.2.le) subset_rfl)) p hcompact
      (fun r hr => hu r ⟨hr.1,hr.2.trans hs.2.le⟩) hinit j hj s ⟨hs.1.le,le_rfl⟩ x hx
  have hcl : closure (Ioo (0 : ℝ) θ) = Icc 0 θ :=
    closure_Ioo (by linarith : (0 : ℝ) ≠ θ)
  exact le_on_closure hshort (hcl.symm ▸ hc) continuousOn_const (hcl.symm ▸ ht)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Shi/InitialLocalEndpointHorizon.lean ======
