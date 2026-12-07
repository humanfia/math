-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Convergence/Metric/PullbackParameter.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DiffeomorphComparison.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Family.DistanceContinuity
import Submission.DG.Geometry.Metric.Family.JointSmoothness
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Arity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactTimeComparison
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedRegularity
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
import Submission.DG.Topology.SigmaCompactOpen

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Convergence/Metric/PullbackParameter.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem metricDerivNormSupOn_pullback_continuousOn [I.Boundaryless]
    (g : P → SmoothRiemannianMetric I M) (A : Set P)
    (hg : ContMDiffOn (𝓘(ℝ, P).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : P × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (A ×ˢ (Set.univ : Set M)))
    (Y : P → M ≃ₘ⟮I, I⟯ M)
    (hY : ContMDiff (𝓘(ℝ, P).prod I) I ∞ (fun p : P × M => Y p.1 p.2))
    (R : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) (r : ℕ) :
    ContinuousOn (fun q => metricDerivNormSupOn K r
      (Diffeomorph.pullbackMetricCross (g q) (Y q)) (g q) R) A := by
  apply metricDerivNormSupOn_continuousOn
    (fun q => Diffeomorph.pullbackMetricCross (g q) (Y q)) g (fun _ => R)
    (U := univ) _ hK (subset_univ K) r
  intro x _
  refine ⟨(extChartAt I x).target, isOpen_extChartAt_target x,
    (extChartAt I x).map_source (mem_extChartAt_source x), Subset.rfl, ?_⟩
  intro i j
  refine ⟨?_, chartGramOnE_joint_contDiffOn g A hg x i j, ?_⟩
  · exact chartGramOnE_pullback_joint_contDiffOn g A hg Y (by simpa using hY) x i j
  · exact (chartGramOnE_contDiffOn R x i j).comp contDiffOn_snd (fun q hq => hq.2)

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem metricDerivNormSupOn_pullback_tendstoUniformlyOn [I.Boundaryless]
    (g : Q → SmoothRiemannianMetric I M) {J : Set Q} (hJ : IsCompact J)
    (hg : ContMDiffOn (𝓘(ℝ, Q).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : Q × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M)))
    (Y : P → M ≃ₘ⟮I, I⟯ M)
    (hY : ContMDiff (𝓘(ℝ, P).prod I) I ∞ (fun p : P × M => Y p.1 p.2))
    {p₀ : P} (hY₀ : Y p₀ = _root_.Diffeomorph.refl I M ∞)
    (R : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K) (r : ℕ) :
    TendstoUniformlyOn (fun p t => metricDerivNormSupOn K r
      (Diffeomorph.pullbackMetricCross (g t) (Y p)) (g t) R)
      (fun _ => 0) (𝓝 p₀) J := by
  have htime : ContMDiff (𝓘(ℝ, P × Q).prod I) (𝓘(ℝ, Q).prod I) ∞
      (fun p : (P × Q) × M => (p.1.2, p.2)) :=
    ((contDiff_snd.contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
  have hparam : ContMDiff (𝓘(ℝ, P × Q).prod I) (𝓘(ℝ, P).prod I) ∞
      (fun p : (P × Q) × M => (p.1.1, p.2)) :=
    ((contDiff_fst.contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
  have hg' : ContMDiffOn (𝓘(ℝ, P × Q).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : (P × Q) × M => (⟨p.2, (g p.1.2).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      ((univ ×ˢ J) ×ˢ (univ : Set M)) :=
    hg.comp htime.contMDiffOn (fun p hp => ⟨hp.1.2, mem_univ _⟩)
  have hc := metricDerivNormSupOn_pullback_continuousOn
    (fun q : P × Q => g q.2) (univ ×ˢ J) hg'
    (fun q : P × Q => Y q.1) (hY.comp hparam) R hK r
  have hzero (t : Q) : metricDerivNormSupOn K r
      (Diffeomorph.pullbackMetricCross (g t) (Y p₀)) (g t) R = 0 := by
    rw [hY₀, Diffeomorph.pullbackMetricCross_refl, metricDerivNormSupOn_self]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨W, hW, hsmall⟩ := hJ.mem_uniformity_of_prod
    (f := fun p t => metricDerivNormSupOn K r
      (Diffeomorph.pullbackMetricCross (g t) (Y p)) (g t) R)
    hc (mem_univ p₀) (Metric.dist_mem_uniformity hε)
  rw [nhdsWithin_univ] at hW
  filter_upwards [hW] with p hp
  intro t ht
  have hh : dist (metricDerivNormSupOn K r
      (Diffeomorph.pullbackMetricCross (g t) (Y p)) (g t) R)
      (metricDerivNormSupOn K r (Diffeomorph.pullbackMetricCross (g t) (Y p₀)) (g t) R) < ε :=
    hsmall p hp t ht
  rw [hzero] at hh
  simpa only [dist_comm] using hh

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Convergence/Metric/PullbackParameter.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DiffeomorphComparison.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem eventually_metricComparisonOn_of_diffeomorph_tendsto
    {D : RealTimeInterval} (S : SolutionOn (I := I3) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hregular : Ioo a b ⊆ D.regular)
    (Y : P → M ≃ₘ⟮I3, I3⟯ M)
    (hY : ContMDiff (𝓘(ℝ, P).prod I3) I3 ∞ (fun p : P × M => Y p.1 p.2))
    {p₀ : P} (hY₀ : Y p₀ = _root_.Diffeomorph.refl I3 M ∞)
    (τ : ℕ → P) (hτ : Tendsto τ atTop (𝓝 p₀))
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hJsub : J ⊆ Icc c b)
    {K : Set M} (hK : IsCompact K) (order : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ n in atTop, Nonempty (MetricComparisonOn S.base.metric S.base.metric
      (Y (τ n)) K J order epsilon) := by
  let U : TopologicalSpace.Opens M := ⊤
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 U.isOpen)
  let T (n : ℕ) := solutionOnRestrictOpen (S.pullback (Y (τ n))) U
  have hT (n : ℕ) : IsSolutionOn (T n) :=
    isSolutionOn_restrictOpen _ (IsSolutionOn.pullback S hS (Y (τ n))) U
  let R := S.base.metric c
  have hclosed := solution_metricCLMSection_contMDiffOn_closed
    S hS hac hcb (by rw [hcarrier]) hregular
  have hconv : ∀ L : Set U, IsCompact L → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn L r ((T n).base.metric t)
          ((S.base.metric t).restrictOpen U) (R.restrictOpen U) < ε := by
    intro L hL r ε hε
    have hu := metricDerivNormSupOn_pullback_tendstoUniformlyOn
      S.base.metric isCompact_Icc hclosed Y hY hY₀ R (hL.image continuous_subtype_val) r
    have hh := (Metric.tendstoUniformlyOn_iff.mp hu) ε hε
    have hn := hτ.eventually hh
    apply eventually_atTop.mp
    filter_upwards [hn] with n hn
    intro t ht
    change metricDerivNormSupOn L r
      ((Diffeomorph.pullbackMetricCross (S.base.metric t) (Y (τ n))).restrictOpen U)
      ((S.base.metric t).restrictOpen U) (R.restrictOpen U) < ε
    rw [metricDerivNormSupOn_restrictOpen]
    have hb := hn t ht
    simp only [Real.dist_eq, zero_sub, abs_neg] at hb
    exact (le_abs_self _).trans_lt hb
  apply eventually_metricComparisonOn_of_local_flow_convergence U T hT S hS hac hcb
    hcarrier hregular (R.restrictOpen U) hconv (fun _ => S.base.metric)
    (fun n => Y (τ n)) _ hJ hJsub hK (subset_univ K) order hepsilon
  intro n t x v w
  change ((Diffeomorph.pullbackMetricCross (S.base.metric t) (Y (τ n))).restrictOpen U).inner
    x v w = _
  rw [SmoothRiemannianMetric.restrictOpen_inner]
  exact Diffeomorph.pullbackMetricCross_inner (S.base.metric t) (Y (τ n)) (x : M) v w

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/DiffeomorphComparison.lean ======
