-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Source/TerminalScalarCurvature.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/ScalarTerminalBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalScalarAncientLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/AncientPointedFlowLimitCurvature.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckScalarTime
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.LocalCompact
import Submission.DG.Analysis.Calculus.Derivative.SuperlevelMonotonicity
import Submission.DG.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RmNormFromEigenvalues
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalCommonExtraction
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MetricPinchingLimit
import Submission.DG.Geometry.Curvature.CurvatureOperator.Restriction
import Submission.DG.Geometry.Curvature.Bounds.RicciUpper
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.ParabolicOfSpatialAncient
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Limits.FlowOfMetric
import Submission.DG.Geometry.Curvature.Naturality.Pullback.CurvatureOperator
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Source/TerminalScalarCurvature.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem exists_eventually_scalar_bound_of_terminal_convergence_of_deriv_nonneg_above
    {D : ℕ → RealTimeInterval} (S : ∀ n, SolutionOn (I := I) (M := M) (D n))
    (hS : ∀ n, IsSolutionOn (S n)) (R Rref : SmoothRiemannianMetric I M)
    {a b q0 : ℝ} {q : ℕ → ℝ} {K : Set M} (hK : IsCompact K)
    (hslab : ∀ᶠ n in atTop, Icc a b ⊆ (D n).carrier)
    (hterminal : MetricCPConvergenceOn K 2 (fun n => (S n).base.metric b) R Rref)
    (hq : ∀ᶠ n in atTop, q n ≤ q0)
    (hbound : ∀ᶠ n in atTop, ∀ x ∈ K, ∀ t ∈ Ioo a b,
      q n < (S n).scalar t x →
      0 ≤ derivWithin (fun r => (S n).scalar r x) (Iic t) t) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n in atTop,
      ∀ t ∈ Icc a b, ∀ x ∈ K, (S n).scalar t x ≤ B := by
  obtain ⟨A, hA⟩ := (hK.image (metricScalar_smooth R).continuous).bddAbove
  let B := max 1 (max q0 (A + 1))
  refine ⟨B, le_max_left _ _, ?_⟩
  have hconv := hterminal.tendstoUniformlyOn_metricScalarAt hK
  have hclose := Metric.tendstoUniformlyOn_iff.mp hconv 1 zero_lt_one
  filter_upwards [hslab, hq, hbound, hclose] with n hnslab hnq hnbound hnclose
  intro t ht x hx
  have hterminalBound : (S n).scalar b x ≤ A + 1 := by
    have he := hnclose x hx
    rw [Real.dist_eq] at he
    have hA' : metricScalarAt R x ≤ A := hA (mem_image_of_mem _ hx)
    have hd := (abs_lt.mp he).1
    change metricScalarAt R x - (S n).scalar b x > -1 at hd
    linarith
  have hh := DifferentialGeometry.Analysis.le_max_endpoint_of_deriv_nonneg_above
    (q := q n) (fun r hr => ((hS n).scalarTime hr hnslab x).continuousWithinAt) (fun r hr hh => by
      have hd := ((hS n).scalarTime hr (Ioo_subset_Icc_self.trans hnslab) x).differentiableAt
        (Ioo_mem_nhds hr.1 hr.2)
      refine ⟨hd, ?_⟩
      simpa only [hd.derivWithin (uniqueDiffWithinAt_Iic r)] using hnbound x hx r hr hh) ht
  exact hh.trans (max_le (hnq.trans ((le_max_left q0 (A + 1)).trans (le_max_right _ _)))
    (hterminalBound.trans ((le_max_right q0 (A + 1)).trans (le_max_right _ _))))

theorem exists_eventually_riemannNorm_bound_of_terminal_convergence_of_deriv_nonneg_above
    {D : ℕ → RealTimeInterval} (S : ∀ n, SolutionOn (I := I) (M := M) (D n))
    (hS : ∀ n, IsSolutionOn (S n)) (R Rref : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3)
    {a b q0 : ℝ} {q scale : ℕ → ℝ} {K : Set M} (hK : IsCompact K)
    (hslab : ∀ᶠ n in atTop, Icc a b ⊆ (D n).carrier)
    (hterminal : MetricCPConvergenceOn K 2 (fun n => (S n).base.metric b) R Rref)
    (hq : ∀ᶠ n in atTop, q n ≤ q0)
    (hbound : ∀ᶠ n in atTop, ∀ x ∈ K, ∀ t ∈ Ioo a b,
      q n < (S n).scalar t x →
      0 ≤ derivWithin (fun r => (S n).scalar r x) (Iic t) t)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hscale : Tendsto scale atTop atTop)
    (hpinch : ∀ᶠ n in atTop, PhiAlmostNonnegative (S n) (Icc a b)
      (rescalePinchingFunction (scale n) Phi)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      ∀ t ∈ Icc a b, ∀ x ∈ K,
        Real.sqrt (FlowMetricBall.rmNormSq (S n) t x) ≤ C := by
  obtain ⟨B, hB, hscalar⟩ :=
    exists_eventually_scalar_bound_of_terminal_convergence_of_deriv_nonneg_above
      S hS R Rref hK hslab hterminal hq hbound
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  refine ⟨4 * Real.sqrt 3 * (B + 2), by positivity, ?_⟩
  obtain ⟨Q0, hQ0, hsmall⟩ := exists_forall_rescalePinchingFunction_le hPhi
    (B := 4 * B) (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hscalar, hpinch, hscale.eventually (eventually_ge_atTop Q0)] with n hn hnpi hnscale
  intro t ht x hx
  have hscalePos : 0 < scale n := hQ0.trans_le hnscale
  have hbridge : RmNormBoundOn (S n) (2 * Real.sqrt 3) :=
    fun t y basis horth _ ha =>
      sqrt_rmNormSq_le_of_abs_orderedSectionalCurvaturesAt_le (S n) t y basis horth ha
  have hsc : (S n).scalar t x ≤ 4 * B := (hn t ht x hx).trans (by linarith)
  have hh := sqrt_rmNormSq_le_of_scalar_le (by positivity : 0 ≤ 2 * Real.sqrt 3)
    hbridge (hPhi.rescale hscalePos) hnpi hdim ht x hBpos hsc
  have hzero := hsmall (scale n) hnscale 0 ⟨le_rfl,by positivity⟩
  have hfour := hsmall (scale n) hnscale (4 * B) ⟨by positivity,le_rfl⟩
  apply hh.trans
  nlinarith [Real.sqrt_nonneg (3 : ℝ)]

theorem exists_eventually_curvDerivNorm_bound_of_terminal_convergence_of_deriv_nonneg_above
    {D : ℕ → RealTimeInterval} (S : ∀ n, SolutionOn (I := I) (M := M) (D n))
    (hS : ∀ n, IsSolutionOn (S n)) (R : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 3)
    {a b q0 : ℝ} {q scale : ℕ → ℝ} (hab : a < b)
    (hslab : ∀ᶠ n in atTop, Icc a b ⊆ (D n).carrier)
    (hregular : ∀ᶠ n in atTop, Ioo a b ⊆ (D n).regular)
    (hterminal : ∀ K : Set M, IsCompact K →
      MetricCPConvergenceOn K 2 (fun n => (S n).base.metric b) R R)
    (hq : ∀ᶠ n in atTop, q n ≤ q0)
    (hbound : ∀ K : Set M, IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ t ∈ Ioo a b,
      q n < (S n).scalar t x →
      0 ≤ derivWithin (fun r => (S n).scalar r x) (Iic t) t)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hscale : Tendsto scale atTop atTop)
    (hpinch : ∀ᶠ n in atTop, PhiAlmostNonnegative (S n) (Icc a b)
      (rescalePinchingFunction (scale n) Phi))
    (K : Set M) (hK : IsCompact K) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ᶠ n in atTop,
      ∀ m : ℕ, ∀ t ∈ Icc ((a + b) / 2) b, ∀ x ∈ K,
        curvDerivNorm m ((S n).base.metric t) x ≤ C m := by
  apply exists_eventually_curvDerivNorm_on_compact_of_eventual_interval S hS R hab hslab hregular
    ?_ ?_ K hK
  · intro L hL ε hε
    obtain ⟨n0, hn0⟩ := hterminal L hL (ε / 2) (by positivity)
    refine ⟨n0, fun n hn => ?_⟩
    apply lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall L 0
      ((S n).base.metric b) R R (ε / 2) (by positivity) ?_) (by linarith)
    intro m hm x hx
    exact ((derivNorm_le_sup hL (by omega : m ≤ 2)
      ((S n).base.metric b) R R hx).trans_lt (hn0 n hn)).le
  · intro L hL
    obtain ⟨C, hC, hbnd⟩ :=
      exists_eventually_riemannNorm_bound_of_terminal_convergence_of_deriv_nonneg_above
        S hS R R hdim hL hslab (hterminal L hL) hq (hbound L hL) hPhi hscale hpinch
    refine ⟨C ^ 2, hbnd.mono fun n hn t ht x hx => ?_⟩
    exact (Real.sqrt_le_iff.mp (hn t ht x hx)).2

theorem exists_eventually_curvDerivNorm_bound_of_terminal_convergence_of_strongNeck
    {M0 : Type*} [TopologicalSpace M0] [ChartedSpace Surgery.Topology.ThreeSpace M0]
    [IsManifold Surgery.Topology.ThreeModel ∞ M0] [T2Space M0] [SigmaCompactSpace M0]
    {D : ℕ → RealTimeInterval}
    (S : ∀ n, SolutionOn (I := Surgery.Topology.ThreeModel) (M := M0) (D n))
    (hS : ∀ n, IsSolutionOn (S n)) (R : SmoothRiemannianMetric Surgery.Topology.ThreeModel M0)
    {a b q0 : ℝ} {q scale : ℕ → ℝ} (hab : a < b)
    (hslab : ∀ᶠ n in atTop, Icc a b ⊆ (D n).carrier)
    (hregular : ∀ᶠ n in atTop, Ioo a b ⊆ (D n).regular)
    (hterminal : ∀ K : Set M0, IsCompact K →
      MetricCPConvergenceOn K 2 (fun n => (S n).base.metric b) R R)
    (hq : ∀ᶠ n in atTop, q n ≤ q0)
    (hneck : ∀ K : Set M0, IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ t ∈ Ioo a b,
      q n < (S n).scalar t x →
        ∃ eps : ℝ, Nonempty (FiniteHorn.StrongNeck (S n) eps x t))
    (hneckRegular : ∀ K : Set M0, IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K, ∀ t ∈ Ioo a b,
      q n < (S n).scalar t x → ∀ s ∈ Ioo (-1 : ℝ) 0,
        parabolicTime t ((S n).scalar t x) s ∈ (D n).regular)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hscale : Tendsto scale atTop atTop)
    (hpinch : ∀ᶠ n in atTop, PhiAlmostNonnegative (S n) (Icc a b)
      (rescalePinchingFunction (scale n) Phi))
    (K : Set M0) (hK : IsCompact K) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ᶠ n in atTop,
      ∀ m : ℕ, ∀ t ∈ Icc ((a + b) / 2) b, ∀ x ∈ K,
        curvDerivNorm m ((S n).base.metric t) x ≤ C m := by
  apply exists_eventually_curvDerivNorm_bound_of_terminal_convergence_of_deriv_nonneg_above
    S hS R (by simp [Surgery.Topology.ThreeSpace]) hab hslab hregular hterminal hq ?_
    hPhi hscale hpinch K hK
  intro L hL
  filter_upwards [hneck L hL, hneckRegular L hL] with n hn hnr
  intro x hx t ht hh
  obtain ⟨eps, ⟨nk⟩⟩ := hn x hx t ht hh
  exact (nk.scalar_derivWithin_pos (hS n) (hnr x hx t ht hh)).le

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Bounds/Source/TerminalScalarCurvature.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/ScalarTerminalBound.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

theorem metricScalarAt_le_max_terminal_of_deriv_nonneg_above
    {D : ℕ → RealTimeInterval} (S : ∀ n, SolutionOn (I := I) (M := M) (D n))
    (g r gRef rRef : SmoothRiemannianMetric I M) (x : M) {a b t q0 : ℝ}
    (ht : t ∈ Icc a b) (q : ℕ → ℝ)
    (hS : ∀ᶠ n in atTop, IsSolutionOn (S n))
    (hslab : ∀ᶠ n in atTop, Icc a b ⊆ (D n).carrier)
    (hq : ∀ᶠ n in atTop, q n ≤ q0)
    (hderiv : ∀ᶠ n in atTop, ∀ s ∈ Ioo a b, q n < (S n).scalar s x →
      0 ≤ deriv (fun u => (S n).scalar u x) s)
    (hconv : MetricCPConvergenceOn {x} 2 (fun n => (S n).base.metric t) g gRef)
    (hterminal : MetricCPConvergenceOn {x} 2 (fun n => (S n).base.metric b) r rRef) :
    metricScalarAt g x ≤ max q0 (metricScalarAt r x) := by
  have hleft :=
    (hconv.tendstoUniformlyOn_metricScalarAt isCompact_singleton).tendsto_at (mem_singleton x)
  have hright :=
    (hterminal.tendstoUniformlyOn_metricScalarAt isCompact_singleton).tendsto_at
      (mem_singleton x)
  apply le_of_tendsto_of_tendsto hleft (tendsto_const_nhds.max hright)
  filter_upwards [hS, hslab, hq, hderiv] with n hn hslabn hqn hderivn
  have hbound : (S n).scalar t x ≤ max (q n) ((S n).scalar b x) := by
    apply DifferentialGeometry.Analysis.le_max_endpoint_of_deriv_nonneg_above
      (fun s hs => (hn.scalarTime hs hslabn x).continuousWithinAt) ?_ ht
    intro s hs hhigh
    exact ⟨(hn.scalarTime hs (Ioo_subset_Icc_self.trans hslabn) x).differentiableAt
      (Ioo_mem_nhds hs.1 hs.2), hderivn s hs hhigh⟩
  exact hbound.trans (max_le_max hqn le_rfl)

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Limits/ScalarTerminalBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalScalarAncientLimit.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Set Filter
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_ancient_solution_subsequence_on_terminal_maps_of_scalar_deriv_nonneg_above
    (X : FlowSequence.{u}) (P : MetricCompactLimit (X.atTime 0))
    (U : ℕ → TopologicalSpace.Opens P.limit.M) (hU : Monotone U)
    (hcover : ∀ x : P.limit.M, ∃ n, x ∈ U n)
    (hpU : ∀ n, P.limit.basepoint ∈ U n)
    (D : ℕ → RealTimeInterval)
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := I3) (M := U n) (D n))
    (hS : ∀ n i, IsSolutionOn (S n i))
    (hslab : ∀ n, Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0 ⊆ (D n).carrier)
    (hreg : ∀ n, Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0 ⊆ (D n).regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).base.metric 0)
      (P.limit.metric.restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)))
    (N : ℕ → ℕ) {q scale : ℕ → ℝ} {q0 : ℕ → ℝ}
    (hq : ∀ n, ∀ᶠ i in atTop, q i ≤ q0 n)
    (hscale : Tendsto scale atTop atTop)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n, ∀ᶠ j in atTop, PhiAlmostNonnegative (S n j)
      (Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0)
      (rescalePinchingFunction (scale (j + N n)) Phi))
    (hsign : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ᶠ j in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0,
        q (j + N n) < (S n j).scalar t x →
          0 ≤ derivWithin (fun r => (S n j).scalar r x) (Iic t) t)
    (hsource : ∀ n i, (U n : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N n)).source)
    (hmetric : ∀ n j t (x : U n) (v w : TangentSpace I3 x),
      t ∈ Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0 →
      (x : P.limit.M) ∈ (P.maps.partialDiffeomorph (j + N n)).source →
      ((S n j).base.metric t).inner x v w =
        ((X.term (P.subseq (j + N n))).S.base.metric t).inner
          (P.maps.partialDiffeomorph (j + N n) x)
          (mfderiv I3 I3 (P.maps.partialDiffeomorph (j + N n)) x v)
          (mfderiv I3 I3 (P.maps.partialDiffeomorph (j + N n)) x w)) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ G : ℝ → SmoothRiemannianMetric I3 P.limit.M,
      G 0 = P.limit.metric ∧
      IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := P.limit.M)
        (RealTimeInterval.infiniteClosed 0 0 le_rfl)) ∧
      ∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
            ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) < epsilon := by
  let _ (n : ℕ) : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I3 (U n).isOpen)
  have hshort (n : ℕ) : Icc (-((n + 1 : ℕ) : ℝ)) 0 ⊆
      Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0 := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2, Nat.cast_nonneg (α := ℝ) (n + 1)]
  have hshortReg (n : ℕ) : Ico (-((n + 1 : ℕ) : ℝ)) 0 ⊆
      Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0 := by
    intro t ht
    have hn : 0 < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    constructor <;> linarith [ht.1,ht.2]
  apply exists_ancient_solution_subsequence_on_terminal_maps_of_terminal_convergence
    X P U hU hcover hpU D S hS (fun n => (hshort n).trans (hslab n))
    (fun n => (hshortReg n).trans (hreg n)) hterminal ?_ N hsource ?_
  · intro n K hK m
    have hn : 0 < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    obtain ⟨C, hC, hbound⟩ :=
      exists_eventually_curvDerivNorm_bound_of_terminal_convergence_of_deriv_nonneg_above
        (S n) (hS n) (P.limit.metric.restrictOpen (U n))
        (by simp [ThreeSpace]) (by linarith : -(2 * ((n + 1 : ℕ) : ℝ)) < 0)
        (Eventually.of_forall fun _ => hslab n) (Eventually.of_forall fun _ => hreg n)
        (fun L hL => hterminal n L hL 2)
        ((tendsto_add_atTop_nat (N n)).eventually (hq n)) (hsign n) hPhi
        (hscale.comp (tendsto_add_atTop_nat (N n))) (hpinch n) K hK
    refine ⟨C m, hC m, hbound.mono fun j hj t ht x hx => ?_⟩
    apply hj m t ?_ x hx
    have heq : (-(2 * ((n + 1 : ℕ) : ℝ)) + 0) / 2 = -((n + 1 : ℕ) : ℝ) := by ring
    rwa [heq]
  · intro n j t x v w ht hx
    exact hmetric n j t x v w (hshort n ht) hx

theorem exists_ancient_solution_subsequence_on_terminal_maps_of_strongNeck_above
    (X : FlowSequence.{u}) (P : MetricCompactLimit (X.atTime 0))
    (U : ℕ → TopologicalSpace.Opens P.limit.M) (hU : Monotone U)
    (hcover : ∀ x : P.limit.M, ∃ n, x ∈ U n)
    (hpU : ∀ n, P.limit.basepoint ∈ U n)
    (D : ℕ → RealTimeInterval)
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := I3) (M := U n) (D n))
    (hS : ∀ n i, IsSolutionOn (S n i))
    (hslab : ∀ n, Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0 ⊆ (D n).carrier)
    (hreg : ∀ n, Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0 ⊆ (D n).regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).base.metric 0)
      (P.limit.metric.restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)))
    (N : ℕ → ℕ) {q scale : ℕ → ℝ} {q0 : ℕ → ℝ}
    (hq : ∀ n, ∀ᶠ i in atTop, q i ≤ q0 n)
    (hscale : Tendsto scale atTop atTop)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n, ∀ᶠ j in atTop, PhiAlmostNonnegative (S n j)
      (Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0)
      (rescalePinchingFunction (scale (j + N n)) Phi))
    (hneck : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ᶠ j in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0,
        q (j + N n) < (S n j).scalar t x →
          ∃ eps : ℝ, Nonempty (StrongNeck (S n j) eps x t))
    (hneckRegular : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ᶠ j in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0,
        q (j + N n) < (S n j).scalar t x → ∀ s ∈ Ioo (-1 : ℝ) 0,
          parabolicTime t ((S n j).scalar t x) s ∈ (D n).regular)
    (hsource : ∀ n i, (U n : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N n)).source)
    (hmetric : ∀ n j t (x : U n) (v w : TangentSpace I3 x),
      t ∈ Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0 →
      (x : P.limit.M) ∈ (P.maps.partialDiffeomorph (j + N n)).source →
      ((S n j).base.metric t).inner x v w =
        ((X.term (P.subseq (j + N n))).S.base.metric t).inner
          (P.maps.partialDiffeomorph (j + N n) x)
          (mfderiv I3 I3 (P.maps.partialDiffeomorph (j + N n)) x v)
          (mfderiv I3 I3 (P.maps.partialDiffeomorph (j + N n)) x w)) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ G : ℝ → SmoothRiemannianMetric I3 P.limit.M,
      G 0 = P.limit.metric ∧
      IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := P.limit.M)
        (RealTimeInterval.infiniteClosed 0 0 le_rfl)) ∧
      ∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
            ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) < epsilon := by
  let _ (n : ℕ) : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I3 (U n).isOpen)
  apply exists_ancient_solution_subsequence_on_terminal_maps_of_scalar_deriv_nonneg_above
    X P U hU hcover hpU D S hS hslab hreg hterminal N hq hscale hPhi hpinch ?_ hsource hmetric
  intro n K hK
  filter_upwards [hneck n K hK, hneckRegular n K hK] with j hj hjreg
  intro x hx t ht hhigh
  obtain ⟨eps, ⟨nk⟩⟩ := hj x hx t ht hhigh
  exact (nk.scalar_derivWithin_pos (hS n j) (hjreg x hx t ht hhigh)).le

private theorem metricScalarAt_le_max_terminal_of_supplied_ancient_limits
    (X : FlowSequence.{u}) (P : MetricCompactLimit (X.atTime 0))
    (U : ℕ → TopologicalSpace.Opens P.limit.M) (hU : Monotone U)
    (hcover : ∀ x : P.limit.M, ∃ n, x ∈ U n)
    (D : ℕ → RealTimeInterval)
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := I3) (M := U n) (D n))
    (hS : ∀ n i, IsSolutionOn (S n i))
    (hslab : ∀ n, Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0 ⊆ (D n).carrier)
    (N rho : ℕ → ℕ) (hrho : StrictMono rho)
    (G : ℝ → SmoothRiemannianMetric I3 P.limit.M) (hG0 : G 0 = P.limit.metric)
    (hconv : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
          ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) < epsilon)
    {q : ℕ → ℝ} {q0 : ℝ} (hq : ∀ᶠ i in atTop, q i ≤ q0)
    (hsign : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ᶠ j in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0,
        q (j + N n) < (S n j).scalar t x →
          0 ≤ derivWithin (fun r => (S n j).scalar r x) (Iic t) t) :
    ∀ t ≤ 0, ∀ x : P.limit.M,
      metricScalarAt (G t) x ≤ max q0 (metricScalarAt P.limit.metric x) := by
  intro t ht x
  obtain ⟨k,hxk⟩ := hcover x
  obtain ⟨l,hl⟩ := exists_nat_ge (-t)
  let n := max k l
  have hxn : x ∈ U n := hU (le_max_left k l) hxk
  have htn : t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0 := by
    refine ⟨?_,ht⟩
    have hh : (l : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right k l)
    rw [Nat.cast_add,Nat.cast_one]
    linarith
  let _ : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I3 (U n).isOpen)
  let y : U n := ⟨x,hxn⟩
  let j : ℕ → ℕ := fun i => rho i - N n
  have hj : Tendsto j atTop atTop := (tendsto_sub_atTop_nat (N n)).comp hrho.tendsto_atTop
  have hshort : Icc (-((n + 1 : ℕ) : ℝ)) 0 ⊆ (D n).carrier := by
    intro s hs
    apply hslab n
    constructor <;> linarith [hs.1,hs.2,Nat.cast_nonneg (α := ℝ) (n + 1)]
  have hslope : ∀ᶠ i in atTop, ∀ s ∈ Ioo (-((n + 1 : ℕ) : ℝ)) 0,
      q (j i + N n) < (S n (j i)).scalar s y →
        0 ≤ deriv (fun r => (S n (j i)).scalar r y) s := by
    filter_upwards [hj.eventually (hsign n {y} isCompact_singleton)] with i hi
    intro s hs hhigh
    have hlong : s ∈ Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0 := by
      constructor <;> linarith [hs.1,hs.2,Nat.cast_nonneg (α := ℝ) (n + 1)]
    have hd := ((hS n (j i)).scalarTime hs (Ioo_subset_Icc_self.trans hshort) y).differentiableAt
      (Ioo_mem_nhds hs.1 hs.2)
    simpa only [hd.derivWithin (uniqueDiffWithinAt_Iic s)] using
      hi y (mem_singleton y) s hlong hhigh
  have hcp (s : ℝ) (hs : s ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0) :
      MetricCPConvergenceOn {y} 2 (fun i => (S n (j i)).base.metric s)
        ((G s).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) := by
    intro epsilon hepsilon
    obtain ⟨i0,hi0⟩ := hconv n {y} isCompact_singleton 2 epsilon hepsilon
    exact ⟨i0,fun i hi => hi0 i hi s hs⟩
  have hh := metricScalarAt_le_max_terminal_of_deriv_nonneg_above (fun i => S n (j i))
    ((G t).restrictOpen (U n)) ((G 0).restrictOpen (U n))
    (P.limit.metric.restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) y htn
    (fun i => q (j i + N n)) (Eventually.of_forall fun i => hS n (j i))
    (Eventually.of_forall fun _ => hshort)
    (((tendsto_add_atTop_nat (N n)).comp hj).eventually hq) hslope
    (hcp t htn) (hcp 0 ⟨neg_nonpos.mpr (Nat.cast_nonneg _),le_rfl⟩)
  simpa only [metricScalarAt_restrictOpen, hG0] using hh

private theorem curvatureOperator_nonnegative_of_supplied_ancient_limits
    (X : FlowSequence.{u}) (P : MetricCompactLimit (X.atTime 0))
    (U : ℕ → TopologicalSpace.Opens P.limit.M) (hU : Monotone U)
    (hcover : ∀ x : P.limit.M, ∃ n, x ∈ U n)
    (D : ℕ → RealTimeInterval)
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := I3) (M := U n) (D n))
    (N rho : ℕ → ℕ) (hrho : StrictMono rho)
    (G : ℝ → SmoothRiemannianMetric I3 P.limit.M)
    (hconv : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
          ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) < epsilon)
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n, ∀ᶠ j in atTop, PhiAlmostNonnegative (S n j)
      (Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0)
      (rescalePinchingFunction (scale (j + N n)) Phi)) :
    ∀ t ≤ 0, ∀ x : P.limit.M, metricAlgebraicCurvatureTensorAt (G t) x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I3) := by
  intro t ht x
  obtain ⟨k, hxk⟩ := hcover x
  obtain ⟨l, hl⟩ := exists_nat_ge (-t)
  let n := max k l
  have hxn : x ∈ U n := hU (le_max_left k l) hxk
  have htn : t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0 := by
    refine ⟨?_, ht⟩
    have hh : (l : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right k l)
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have htlong : t ∈ Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0 :=
    ⟨by linarith [htn.1,Nat.cast_nonneg (α := ℝ) (n + 1)], ht⟩
  let _ : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I3 (U n).isOpen)
  let j : ℕ → ℕ := fun i => rho i - N n
  have hj : Tendsto j atTop atTop := (tendsto_sub_atTop_nat (N n)).comp hrho.tendsto_atTop
  let Q : ℕ → ℝ := fun i => scale (j i + N n)
  have hQ : Tendsto Q atTop atTop := hscale.comp ((tendsto_add_atTop_nat (N n)).comp hj)
  obtain ⟨i0, hi0⟩ := eventually_atTop.mp (hQ.eventually (eventually_gt_atTop (0 : ℝ)))
  have hQshift : Tendsto (fun i => Q (i + i0)) atTop atTop := hQ.comp (tendsto_add_atTop_nat i0)
  have hconvU : MetricCInfConvergenceOnCompacts
      (fun i => (S n (j (i + i0))).base.metric t)
      ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) := by
    intro K hK p epsilon hepsilon
    obtain ⟨i1, hi1⟩ := hconv n K hK p epsilon hepsilon
    exact ⟨i1, fun i hi => hi1 (i + i0) (by omega) t htn⟩
  have hpinchU : ∀ᶠ i in atTop, ∀ y : U n,
      curvatureOperatorLowerBoundAt ((S n (j (i + i0))).base.metric t) y
        (metricAlgebraicCurvatureTensorAt ((S n (j (i + i0))).base.metric t) y)
        (rescalePinchingFunction (Q (i + i0)) Phi
          (metricScalarAt ((S n (j (i + i0))).base.metric t) y)) := by
    filter_upwards [((hj.comp (tendsto_add_atTop_nat i0)).eventually (hpinch n))] with i hi
    exact hi t htlong
  have hnonneg := curvatureOperator_nonnegative_of_metricCInf_admissible_pinching
    (fun i => (S n (j (i + i0))).base.metric t) ((G t).restrictOpen (U n))
    (P.limit.metric.restrictOpen (U n)) hconvU hPhi (fun i => Q (i + i0))
    (fun i => hi0 (i + i0) (by omega)) hQshift hpinchU ⟨x,hxn⟩
  exact (metricAlgebraicCurvatureTensorAt_restrictOpen_mem_curvatureOperatorNonnegativeCone_iff
    (G t) (U n) ⟨x,hxn⟩).mp hnonneg

theorem exists_complete_nonnegative_ancient_limit_of_scalar_deriv_nonneg_above
    (X : FlowSequence.{u}) (P : MetricCompactLimit (X.atTime 0))
    (U : ℕ → TopologicalSpace.Opens P.limit.M) (hU : Monotone U)
    (hcover : ∀ x : P.limit.M, ∃ n, x ∈ U n)
    (hpU : ∀ n, P.limit.basepoint ∈ U n)
    (D : ℕ → RealTimeInterval)
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := I3) (M := U n) (D n))
    (hS : ∀ n i, IsSolutionOn (S n i))
    (hslab : ∀ n, Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0 ⊆ (D n).carrier)
    (hreg : ∀ n, Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0 ⊆ (D n).regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).base.metric 0)
      (P.limit.metric.restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)))
    (N : ℕ → ℕ) {q scale : ℕ → ℝ} {q0 : ℕ → ℝ}
    (hq : ∀ n, ∀ᶠ i in atTop, q i ≤ q0 n)
    (hscale : Tendsto scale atTop atTop)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n, ∀ᶠ j in atTop, PhiAlmostNonnegative (S n j)
      (Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0)
      (rescalePinchingFunction (scale (j + N n)) Phi))
    (hsign : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ᶠ j in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0,
        q (j + N n) < (S n j).scalar t x →
          0 ≤ derivWithin (fun r => (S n j).scalar r x) (Iic t) t)
    (hsource : ∀ n i, (U n : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N n)).source)
    (hmetric : ∀ n j t (x : U n) (v w : TangentSpace I3 x),
      t ∈ Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0 →
      (x : P.limit.M) ∈ (P.maps.partialDiffeomorph (j + N n)).source →
      ((S n j).base.metric t).inner x v w =
        ((X.term (P.subseq (j + N n))).S.base.metric t).inner
          (P.maps.partialDiffeomorph (j + N n) x)
          (mfderiv I3 I3 (P.maps.partialDiffeomorph (j + N n)) x v)
          (mfderiv I3 I3 (P.maps.partialDiffeomorph (j + N n)) x w)) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ G : ℝ → SmoothRiemannianMetric I3 P.limit.M,
      G 0 = P.limit.metric ∧
      IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := P.limit.M)
        (RealTimeInterval.infiniteClosed 0 0 le_rfl)) ∧
      (∀ t ≤ 0, ∀ x : P.limit.M, metricAlgebraicCurvatureTensorAt (G t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I3)) ∧
      (∀ t ≤ 0, RiemannianMetricComplete (G t)) ∧
      ∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
            ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) < epsilon := by
  obtain ⟨rho, hrho, G, hG0, hGsol, hconv⟩ :=
    exists_ancient_solution_subsequence_on_terminal_maps_of_scalar_deriv_nonneg_above
      X P U hU hcover hpU D S hS hslab hreg hterminal N hq hscale hPhi hpinch
      hsign hsource hmetric
  have hcone := curvatureOperator_nonnegative_of_supplied_ancient_limits
    X P U hU hcover D S N rho hrho G hconv hscale hPhi hpinch
  refine ⟨rho,hrho,G,hG0,hGsol,hcone,?_,hconv⟩
  intro t ht
  apply complete_at_earlier_time_of_ricci_nonnegative
    ({ base.metric := G } : SolutionOn (I := I3) (M := P.limit.M)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl)) hGsol
    (a := t) (b := 0) (fun _ hs => hs.2) (fun _ hs => hs.2)
  · intro r hr x v
    exact metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (G r) x (hcone r hr.2.le x) v
  · change RiemannianMetricComplete (G 0)
    rw [hG0]
    exact ⟨P.limit_complete.complete⟩
  · exact ⟨le_rfl,ht⟩

theorem
  exists_complete_nonnegative_ancient_solution_subsequence_on_terminal_maps_of_strongNeck_above
    (X : FlowSequence.{u}) (P : MetricCompactLimit (X.atTime 0))
    (U : ℕ → TopologicalSpace.Opens P.limit.M) (hU : Monotone U)
    (hcover : ∀ x : P.limit.M, ∃ n, x ∈ U n)
    (hpU : ∀ n, P.limit.basepoint ∈ U n)
    (D : ℕ → RealTimeInterval)
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := I3) (M := U n) (D n))
    (hS : ∀ n i, IsSolutionOn (S n i))
    (hslab : ∀ n, Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0 ⊆ (D n).carrier)
    (hreg : ∀ n, Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0 ⊆ (D n).regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).base.metric 0)
      (P.limit.metric.restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)))
    (N : ℕ → ℕ) {q scale : ℕ → ℝ} {q0 : ℕ → ℝ}
    (hq : ∀ n, ∀ᶠ i in atTop, q i ≤ q0 n)
    (hscale : Tendsto scale atTop atTop)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n, ∀ᶠ j in atTop, PhiAlmostNonnegative (S n j)
      (Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0)
      (rescalePinchingFunction (scale (j + N n)) Phi))
    (hneck : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ᶠ j in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0,
        q (j + N n) < (S n j).scalar t x →
          ∃ eps : ℝ, Nonempty (StrongNeck (S n j) eps x t))
    (hneckRegular : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ᶠ j in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0,
        q (j + N n) < (S n j).scalar t x → ∀ s ∈ Ioo (-1 : ℝ) 0,
          parabolicTime t ((S n j).scalar t x) s ∈ (D n).regular)
    (hsource : ∀ n i, (U n : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N n)).source)
    (hmetric : ∀ n j t (x : U n) (v w : TangentSpace I3 x),
      t ∈ Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0 →
      (x : P.limit.M) ∈ (P.maps.partialDiffeomorph (j + N n)).source →
      ((S n j).base.metric t).inner x v w =
        ((X.term (P.subseq (j + N n))).S.base.metric t).inner
          (P.maps.partialDiffeomorph (j + N n) x)
          (mfderiv I3 I3 (P.maps.partialDiffeomorph (j + N n)) x v)
          (mfderiv I3 I3 (P.maps.partialDiffeomorph (j + N n)) x w)) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ G : ℝ → SmoothRiemannianMetric I3 P.limit.M,
      G 0 = P.limit.metric ∧
      IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := P.limit.M)
        (RealTimeInterval.infiniteClosed 0 0 le_rfl)) ∧
      (∀ t ≤ 0, ∀ x : P.limit.M, metricAlgebraicCurvatureTensorAt (G t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I3)) ∧
      (∀ t ≤ 0, RiemannianMetricComplete (G t)) ∧
      ∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
            ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) < epsilon := by
  let _ (n : ℕ) : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I3 (U n).isOpen)
  apply exists_complete_nonnegative_ancient_limit_of_scalar_deriv_nonneg_above
    X P U hU hcover hpU D S hS hslab hreg hterminal N hq hscale hPhi hpinch ?_ hsource hmetric
  intro n K hK
  filter_upwards [hneck n K hK, hneckRegular n K hK] with j hj hjreg
  intro x hx t ht hhigh
  obtain ⟨eps, ⟨nk⟩⟩ := hj x hx t ht hhigh
  exact (nk.scalar_derivWithin_pos (hS n j) (hjreg x hx t ht hhigh)).le

theorem exists_complete_nonnegative_bounded_ancient_limit_of_scalar_deriv_nonneg_above
    (X : FlowSequence.{u}) (P : MetricCompactLimit (X.atTime 0))
    (U : ℕ → TopologicalSpace.Opens P.limit.M) (hU : Monotone U)
    (hcover : ∀ x : P.limit.M, ∃ n, x ∈ U n)
    (hpU : ∀ n, P.limit.basepoint ∈ U n)
    (D : ℕ → RealTimeInterval)
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := I3) (M := U n) (D n))
    (hS : ∀ n i, IsSolutionOn (S n i))
    (hslab : ∀ n, Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0 ⊆ (D n).carrier)
    (hreg : ∀ n, Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0 ⊆ (D n).regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).base.metric 0)
      (P.limit.metric.restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)))
    (N : ℕ → ℕ) {q scale : ℕ → ℝ} {q0 B : ℝ}
    (hq : ∀ᶠ i in atTop, q i ≤ q0)
    (hterminalBound : ∀ x : P.limit.M, metricScalarAt P.limit.metric x ≤ B)
    (hscale : Tendsto scale atTop atTop)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n, ∀ᶠ j in atTop, PhiAlmostNonnegative (S n j)
      (Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0)
      (rescalePinchingFunction (scale (j + N n)) Phi))
    (hsign : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ᶠ j in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0,
        q (j + N n) < (S n j).scalar t x →
          0 ≤ derivWithin (fun r => (S n j).scalar r x) (Iic t) t)
    (hsource : ∀ n i, (U n : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N n)).source)
    (hmetric : ∀ n j t (x : U n) (v w : TangentSpace I3 x),
      t ∈ Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0 →
      (x : P.limit.M) ∈ (P.maps.partialDiffeomorph (j + N n)).source →
      ((S n j).base.metric t).inner x v w =
        ((X.term (P.subseq (j + N n))).S.base.metric t).inner
          (P.maps.partialDiffeomorph (j + N n) x)
          (mfderiv I3 I3 (P.maps.partialDiffeomorph (j + N n)) x v)
          (mfderiv I3 I3 (P.maps.partialDiffeomorph (j + N n)) x w)) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ G : ℝ → SmoothRiemannianMetric I3 P.limit.M,
      G 0 = P.limit.metric ∧
      IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := P.limit.M)
        (RealTimeInterval.infiniteClosed 0 0 le_rfl)) ∧
      (∀ t ≤ 0, ∀ x : P.limit.M, metricAlgebraicCurvatureTensorAt (G t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I3)) ∧
      (∀ t ≤ 0, RiemannianMetricComplete (G t)) ∧
      (∀ t ≤ 0, ∀ x : P.limit.M,
        Real.sqrt (Tensor0SBundle.normSq0S (G t) x 4 (metricRm04At (G t) x)) ≤
          Real.sqrt 3 * max q0 B) ∧
      ∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
            ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) < epsilon := by
  let _ (n : ℕ) : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I3 (U n).isOpen)
  obtain ⟨rho,hrho,G,hG0,hGsol,hcone,hcomplete,hconv⟩ :=
    exists_complete_nonnegative_ancient_limit_of_scalar_deriv_nonneg_above
      X P U hU hcover hpU D S hS hslab hreg hterminal N (q0 := fun _ => q0)
      (fun _ => hq) hscale hPhi hpinch hsign hsource hmetric
  have hscalar := metricScalarAt_le_max_terminal_of_supplied_ancient_limits
    X P U hU hcover D S hS hslab N rho hrho G hG0 hconv hq hsign
  refine ⟨rho,hrho,G,hG0,hGsol,hcone,hcomplete,?_,hconv⟩
  intro t ht x
  let L : SolutionOn (I := I3) (M := P.limit.M)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl) := {base.metric := G}
  have hn : curvatureOperatorLowerBoundAt (G t) x (metricAlgebraicCurvatureTensorAt (G t) x) 0 := by
    simpa only [curvatureOperatorLowerBoundAt, zero_mul, add_zero] using
      (mem_algebraicCurvatureOperatorNonnegativeCone.mp (hcone t ht x))
  have hrm :=
    CanonicalNeighborhood.sqrt_rmNormSq_le_sqrt_three_mul_scalar_of_curvatureOperatorNonneg
      L (by simp [ThreeSpace]) t x hn
  apply hrm.trans
  exact mul_le_mul_of_nonneg_left ((hscalar t ht x).trans
    (max_le_max le_rfl (hterminalBound x))) (Real.sqrt_nonneg 3)

theorem exists_complete_nonnegative_bounded_ancient_limit_of_strongNeck_above
    (X : FlowSequence.{u}) (P : MetricCompactLimit (X.atTime 0))
    (U : ℕ → TopologicalSpace.Opens P.limit.M) (hU : Monotone U)
    (hcover : ∀ x : P.limit.M, ∃ n, x ∈ U n)
    (hpU : ∀ n, P.limit.basepoint ∈ U n)
    (D : ℕ → RealTimeInterval)
    (S : ∀ n : ℕ, ℕ → SolutionOn (I := I3) (M := U n) (D n))
    (hS : ∀ n i, IsSolutionOn (S n i))
    (hslab : ∀ n, Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0 ⊆ (D n).carrier)
    (hreg : ∀ n, Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0 ⊆ (D n).regular)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).base.metric 0)
      (P.limit.metric.restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)))
    (N : ℕ → ℕ) {q scale : ℕ → ℝ} {q0 B : ℝ}
    (hq : ∀ᶠ i in atTop, q i ≤ q0)
    (hterminalBound : ∀ x : P.limit.M, metricScalarAt P.limit.metric x ≤ B)
    (hscale : Tendsto scale atTop atTop)
    {Phi : ℝ → ℝ} (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n, ∀ᶠ j in atTop, PhiAlmostNonnegative (S n j)
      (Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0)
      (rescalePinchingFunction (scale (j + N n)) Phi))
    (hneck : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ᶠ j in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0,
        q (j + N n) < (S n j).scalar t x →
          ∃ eps : ℝ, Nonempty (StrongNeck (S n j) eps x t))
    (hneckRegular : ∀ n, ∀ K : Set (U n), IsCompact K → ∀ᶠ j in atTop,
      ∀ x ∈ K, ∀ t ∈ Ioo (-(2 * ((n + 1 : ℕ) : ℝ))) 0,
        q (j + N n) < (S n j).scalar t x → ∀ s ∈ Ioo (-1 : ℝ) 0,
          parabolicTime t ((S n j).scalar t x) s ∈ (D n).regular)
    (hsource : ∀ n i, (U n : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (i + N n)).source)
    (hmetric : ∀ n j t (x : U n) (v w : TangentSpace I3 x),
      t ∈ Icc (-(2 * ((n + 1 : ℕ) : ℝ))) 0 →
      (x : P.limit.M) ∈ (P.maps.partialDiffeomorph (j + N n)).source →
      ((S n j).base.metric t).inner x v w =
        ((X.term (P.subseq (j + N n))).S.base.metric t).inner
          (P.maps.partialDiffeomorph (j + N n) x)
          (mfderiv I3 I3 (P.maps.partialDiffeomorph (j + N n)) x v)
          (mfderiv I3 I3 (P.maps.partialDiffeomorph (j + N n)) x w)) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ G : ℝ → SmoothRiemannianMetric I3 P.limit.M,
      G 0 = P.limit.metric ∧
      IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := P.limit.M)
        (RealTimeInterval.infiniteClosed 0 0 le_rfl)) ∧
      (∀ t ≤ 0, ∀ x : P.limit.M, metricAlgebraicCurvatureTensorAt (G t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I3)) ∧
      (∀ t ≤ 0, RiemannianMetricComplete (G t)) ∧
      (∀ t ≤ 0, ∀ x : P.limit.M,
        Real.sqrt (Tensor0SBundle.normSq0S (G t) x 4 (metricRm04At (G t) x)) ≤
          Real.sqrt 3 * max q0 B) ∧
      ∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
            ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) < epsilon := by
  let _ (n : ℕ) : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I3 (U n).isOpen)
  apply exists_complete_nonnegative_bounded_ancient_limit_of_scalar_deriv_nonneg_above
    X P U hU hcover hpU D S hS hslab hreg hterminal N hq hterminalBound hscale hPhi hpinch
    ?_ hsource hmetric
  intro n K hK
  filter_upwards [hneck n K hK,hneckRegular n K hK] with j hj hjreg
  intro x hx t ht hhigh
  obtain ⟨eps,⟨nk⟩⟩ := hj x hx t ht hhigh
  exact (nk.scalar_derivWithin_pos (hS n j) (hjreg x hx t ht hhigh)).le

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalScalarAncientLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/AncientPointedFlowLimitCurvature.lean ======
section


set_option autoImplicit false

noncomputable section
open Set Filter TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open CanonicalNeighborhood.FiniteHorn
  (curvatureOperator_nonnegative_of_metricCInf_admissible_pinching) in
theorem curvatureOperator_nonnegative_of_local_pinching_limit
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M} {h : ∀ k n, ℝ → SmoothRiemannianMetric I (W k n)}
    {f : ℕ → ℕ} (hf : StrictMono f) {V : ℕ → Opens P.M} (hV : Monotone V)
    (hcover : ∀ x : P.M, ∃ k, x ∈ V k) {N : ℕ → ℕ}
    {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I I ∞ (φ k j hj)}
    {G : ℝ → SmoothRiemannianMetric I P.M} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {Phi : ℝ → ℝ}
    (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k n,
      curvatureOperatorLowerBoundAt (h k n t) x (metricAlgebraicCurvatureTensorAt (h k n t) x)
        (rescalePinchingFunction (Q n) Phi (metricScalarAt (h k n t) x))) :
    ∀ t ≤ 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro t ht x
  obtain ⟨k, hxk⟩ := hcover x
  obtain ⟨l, hl⟩ := exists_nat_ge (-t)
  set n := max k l
  have hxn : x ∈ V n := hV (le_max_left k l) hxk
  have htn : t ∈ Icc (-((n + 1 : ℕ) : ℝ)) 0 := by
    refine ⟨?_, ht⟩
    have hh : (l : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right k l)
    push_cast
    linarith
  let _ : SigmaCompactSpace (V n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I (V n).isOpen)
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  obtain ⟨i0, hi0⟩ := eventually_atTop.mp
    ((hψ.tendsto_atTop.eventually (eventually_ge_atTop (N n))).and
      ((hQ.comp hfψ).eventually (eventually_gt_atTop (0 : ℝ))))
  let seq : ℕ → SmoothRiemannianMetric I (V n) := fun i =>
    localPullMetric (h n (f (ψ (i + i0))) t) (φ n (ψ (i + i0)) (hi0 (i + i0) (by omega)).1)
      (hφ n (ψ (i + i0)) (hi0 (i + i0) (by omega)).1)
  have hconvU : MetricCInfConvergenceOnCompacts seq ((G t).restrictOpen (V n))
      (P.metric.restrictOpen (V n)) := by
    intro K hK p η hη
    obtain ⟨j₀, hj₀⟩ := hconv n K hK p η hη
    refine ⟨j₀, fun i hi => ?_⟩
    obtain ⟨hi', hb⟩ := hj₀ (i + i0) (by omega)
    exact hb t htn
  have hpinchU : ∀ᶠ i in atTop, ∀ y : V n,
      curvatureOperatorLowerBoundAt (seq i) y (metricAlgebraicCurvatureTensorAt (seq i) y)
        (rescalePinchingFunction (Q (f (ψ (i + i0)))) Phi (metricScalarAt (seq i) y)) := by
    filter_upwards [(hfψ.comp (tendsto_add_atTop_nat i0)).eventually (hpinch n)] with i hi y
    have h1 := hi t htn (φ n (ψ (i + i0)) (hi0 (i + i0) (by omega)).1 y)
    rw [curvatureOperatorLowerBoundAt_localPullMetric_iff, metricScalarAt_localPull]
    exact h1
  have hnonneg := curvatureOperator_nonnegative_of_metricCInf_admissible_pinching seq
    ((G t).restrictOpen (V n)) (P.metric.restrictOpen (V n)) hconvU hPhi
    (fun i => Q (f (ψ (i + i0)))) (fun i => (hi0 (i + i0) (by omega)).2)
    ((hQ.comp hfψ).comp (tendsto_add_atTop_nat i0)) hpinchU ⟨x, hxn⟩
  exact (metricAlgebraicCurvatureTensorAt_restrictOpen_mem_curvatureOperatorNonnegativeCone_iff
    (G t) (V n) ⟨x, hxn⟩).mp hnonneg

end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem riemannianMetricComplete_of_ancient_curvatureOperator_nonnegative
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {G : ℝ → SmoothRiemannianMetric I M}
    (hG : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := M)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl)))
    (hcone : ∀ t ≤ 0, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    (h0 : RiemannianMetricComplete (G 0)) :
    ∀ t ≤ 0, RiemannianMetricComplete (G t) := by
  intro t ht
  exact complete_at_earlier_time_of_ricci_nonnegative
    ({ base.metric := G } : SolutionOn (I := I) (M := M)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl)) hG
    (a := t) (b := 0) (fun _ hs => hs.2) (fun _ hs => hs.2)
    (fun r hr x v => metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
      (G r) x (hcone r hr.2.le x) v) h0 ⟨le_rfl, ht⟩

end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.PDE.RicciFlow

universe w wE wH
variable {E : Type wE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type wH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem ancient_pointed_flow_limit_curvatureOperator_nonnegative_and_complete
    {X : PointedRiemannianSeq.{w, wE, wH} I} {P : PointedRiemannianManifold.{w, wE, wH} I}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M} {h : ∀ k n, ℝ → SmoothRiemannianMetric I (W k n)}
    {f : ℕ → ℕ} (hf : StrictMono f) (hcomplete : MetricComplete P) (hconn : ConnectedSpace P.M)
    {V : ℕ → Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {N : ℕ → ℕ} {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph I I ∞ (φ k j hj)}
    {G : ℝ → SmoothRiemannianMetric I P.M} (hG0 : G 0 = P.metric)
    (hGsol : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I) (M := P.M)
      (RealTimeInterval.infiniteClosed 0 0 le_rfl)))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {Phi : ℝ → ℝ}
    (hPhi : AdmissiblePinchingFunction Phi)
    (hpinch : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0, ∀ x : W k n,
      curvatureOperatorLowerBoundAt (h k n t) x (metricAlgebraicCurvatureTensorAt (h k n t) x)
        (rescalePinchingFunction (Q n) Phi (metricScalarAt (h k n t) x))) :
    (∀ t ≤ 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone) ∧
    ∀ t ≤ 0, RiemannianMetricComplete (G t) := by
  have hmono : Monotone V := by
    intro k l hkl z hz
    change z ∈ (V l : Set P.M)
    have hz' : z ∈ (V k : Set P.M) := hz
    rw [hV] at hz' ⊢
    refine riemannianBallOf_mono _ _ ?_ hz'
    have : ((k + 1 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hkl 1
    linarith
  have hcover : ∀ x : P.M, ∃ k, x ∈ V k := by
    intro x
    have hne := riemannianEDistOf_ne_top P.metric P.basepoint x
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (riemannianEDistOf P.metric P.basepoint x).toReal)
    refine ⟨k, ?_⟩
    change x ∈ (V k : Set P.M)
    rw [hV]
    refine (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr ?_
    push_cast
    linarith
  have hcone := curvatureOperator_nonnegative_of_local_pinching_limit hf hmono hcover hψ hconv
    hQ hPhi hpinch
  refine ⟨hcone, riemannianMetricComplete_of_ancient_curvatureOperator_nonnegative hGsol hcone ?_⟩
  rw [hG0]
  exact ⟨hcomplete⟩

end DifferentialGeometry.PDE.RicciFlow

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe v

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth PointedFlowData.t2
  PointedFlowData.sigmaCompact

theorem isAncientKappaSolution_flowOfMetric_of_curvatureOperator_nonnegative
    (P : PointedRiemannianManifold.{v, 0, 0} I3) {G : ℝ → SmoothRiemannianMetric I3 P.M}
    (hsol : IsSolutionOn ({ base.metric := G } : SolutionOn (I := I3) (M := P.M)
      ancientTimeInterval))
    (hG0 : G 0 = P.metric) (hconn : ConnectedSpace P.M)
    (hcomplete : ∀ t ≤ 0, RiemannianMetricComplete (G t))
    (hcone : ∀ t ≤ 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    {C : ℝ} (hbound : ∀ t ≤ 0, ∀ x : P.M, metricScalarAt (G t) x ≤ C)
    {kappa : ℝ} (hkappa0 : 0 < kappa)
    (hkappa : ∀ rho : ℝ, 0 < rho → ParabolicallyKappaNoncollapsedBelowScale
      ({ base.metric := G } : SolutionOn (I := I3) (M := P.M) ancientTimeInterval) kappa rho)
    (hbase : metricScalarAt P.metric P.basepoint = 1) :
    IsAncientKappaSolution (kappa / 30 ^ 3) (flowOfMetric ancientTimeInterval P G hsol) ∧
      PointedFlowScalarAtBase (flowOfMetric ancientTimeInterval P G hsol) 1 := by
  let F := flowOfMetric ancientTimeInterval P G hsol
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hzero : (0 : ℝ) ∈ ancientTimeInterval.carrier := by
    rw [ancientTimeInterval_carrier]
    exact Set.mem_Iic.mpr le_rfl
  have hcompl : ∀ t ∈ ancientTimeInterval.carrier, MetricComplete (F.atTime t) :=
    fun t ht => (hcomplete t ht).complete
  have hnonneg :
      ∀ t ∈ ancientTimeInterval.carrier, PointedFlowNonnegativeCurvatureOperator F t := by
    intro t ht x n c v w
    have hh := (mem_algebraicCurvatureOperatorNonnegativeCone.mp (hcone t ht x)) n c v w
    simp only [algebraicCurvatureOperatorQuadraticEval, metricAlgebraicCurvatureTensorAt,
      tensor04StandardAt, SolutionFamily.rm04, metricRm04_apply] at hh ⊢
    exact hh
  have hscalar : PointedFlowScalarBounded F C := by
    intro t ht x
    exact ⟨metricScalarAt_nonnegative_of_curvatureOperator_nonnegative (G t) x (hcone t ht x),
      hbound t ht x⟩
  have hbase' : PointedFlowScalarAtBase F 1 := by
    change metricScalarAt (G 0) P.basepoint = 1
    rw [hG0]
    exact hbase
  refine ⟨{ kappa_pos := by positivity
            carrier_eq := rfl
            regular_eq := rfl
            connected := hconn
            complete := hcompl
            nonnegativeCurvatureOperator := hnonneg
            globalScalarBound := ⟨C, hscalar⟩
            noncollapsed :=
              pointedFlowNoncollapsedAllScales_of_parabolic_of_curvatureOperator_nonnegative F hdim
                rfl rfl hcompl hnonneg ⟨C, hscalar⟩ hkappa
            notFlat := pointedFlowNotFlat_of_scalar_ne_zero F hzero P.basepoint (by
              have h1 : F.S.scalar 0 P.basepoint = 1 := hbase'
              rw [h1]
              norm_num) }, hbase'⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/AncientPointedFlowLimitCurvature.lean ======
