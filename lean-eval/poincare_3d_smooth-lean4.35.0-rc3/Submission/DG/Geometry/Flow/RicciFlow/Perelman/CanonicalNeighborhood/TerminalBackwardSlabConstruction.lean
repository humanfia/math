-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalCompatibleBackwardFlow.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalNonnegativeCurvature.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalBackwardMetricLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalBackwardSlabConstruction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalLocalBackwardFlow
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalCommonExtraction
import Submission.DG.Geometry.Metric.Distance.Finiteness
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PointedPinchingLimit
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.OpenPullback
import Submission.DG.Geometry.Flow.RicciFlow.Solution.OpenCover
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactTimeComparison
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBoundary
import Submission.DG.Geometry.Curvature.ScalarControlsRm
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative
import Submission.DG.Geometry.Curvature.Bounds.ScalarNorm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalCompatibleBackwardFlow.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_compatible_local_backward_flows_of_terminal_scalar_bound
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
        ∀ A : ℝ, ∃ delta : ℝ, ∃ hd : 0 < delta,
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ P : MetricCompactLimit (X.toFlowSequence.atTime 0),
            (∀ i, P.convergence.metrics.domain i =
              CanonicalMetricCompactness.canonicalSourceData P.maps i) →
            (∀ x : P.limit.M, metricScalarAt P.limit.metric x ≤ A) →
            ∀ U : ℕ → TopologicalSpace.Opens P.limit.M,
              (∀ n, P.limit.basepoint ∈ U n) →
              (∀ n, (U n : Set P.limit.M) ⊆
                riemannianClosedBallOf (I := I3) P.limit.metric P.limit.basepoint ((n : ℝ) + 1)) →
              ∃ N : ℕ → ℕ,
                ∃ S : ∀ n, ℕ → SolutionOn (I := I3) (M := U n)
                  (RealTimeInterval.closed (-delta) 0 (by linarith)),
                  (∀ n i, IsSolutionOn (S n i)) ∧
                  (∀ n i, (U n : Set P.limit.M) ⊆
                    (P.maps.partialDiffeomorph (i + N n)).source) ∧
                  (∀ n i t (x : U n) (v w : TangentSpace I3 x),
                    ((S n i).base.metric t).inner x v w =
                      ((X.term (P.subseq (i + N n))).S.base.metric t).inner
                        (P.maps.partialDiffeomorph (i + N n) x)
                        (mfderiv I3 I3 (P.maps.partialDiffeomorph (i + N n)) x v)
                        (mfderiv I3 I3 (P.maps.partialDiffeomorph (i + N n)) x w)) ∧
                  ∃ rho : ℕ → ℕ, StrictMono rho ∧
                    ∃ g : ∀ n, ℝ → SmoothRiemannianMetric I3 (U n),
                      (∀ n, g n 0 = P.limit.metric.restrictOpen (U n)) ∧
                      (∀ n, IsSolutionOn ({ base.metric := g n } :
                        SolutionOn (I := I3) (M := U n)
                          (RealTimeInterval.closed (-delta / 2) 0
                            (by linarith)))) ∧
                      (∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ,
                        ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
                          ∀ t ∈ Icc (-delta / 2) 0,
                            metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
                              (g n t) (P.limit.metric.restrictOpen (U n)) < epsilon) ∧
                      (∀ n m, ∀ W : TopologicalSpace.Opens P.limit.M,
                        (hWn : W ≤ U n) → (hWm : W ≤ U m) →
                        ∀ t, t ∈ Icc (-delta / 2) 0 →
                          (g n t).restrictOpenOfSubset hWn =
                            (g m t).restrictOpenOfSubset hWm) := by
  obtain ⟨epsStar, hepsStar, hlocal⟩ :=
    exists_local_pullback_solutions_of_terminal_scalar_bound hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi A
  obtain ⟨delta, hd, hlocalA⟩ := hlocal eps heps hle sigma hsigma Phi hPhi A
  refine ⟨delta, hd, ?_⟩
  intro X P hcanonical hscalar U hpU hU
  let _ (n : ℕ) : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 (U n).isOpen)
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hlocalU (n : ℕ) :=
    hlocalA X P hcanonical hscalar
      P.limit.basepoint ((n : ℝ) + 1) (by positivity) (U n) (hU n)
  choose N S hS hsource hmetric hterminal C hC hjet using hlocalU
  have hslab : Icc (-delta / 2) 0 ⊆
      (RealTimeInterval.closed (-delta) 0 (by linarith)).carrier := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hreg : Ico (-delta / 2) 0 ⊆
      (RealTimeInterval.closed (-delta) 0 (by linarith)).regular := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩ :=
    exists_common_solution_subsequence_on_terminal_maps_of_terminal_convergence
      X.toFlowSequence P U hpU
      (fun _ => RealTimeInterval.closed (-delta) 0 (by linarith))
      S hS (fun n => P.limit.metric.restrictOpen (U n))
      (fun _ => -delta / 2) (fun _ => 0) (fun _ => by linarith)
      (fun _ => hslab) (fun _ => hreg) hterminal (by
        intro n K _hK q
        exact ⟨C n q, hC n q, Eventually.of_forall fun i t ht x _ =>
          hjet n i q t ⟨by linarith [ht.1], ht.2⟩ x⟩)
      N hsource (fun n i t x v w _ht _hx => hmetric n i t x v w)
  exact ⟨N, S, hS, hsource, hmetric, rho, hrho, g, hg0, hgsol, hconv,
    fun n m W hn hm t ht => hoverlap n m W hn hm t ht ht⟩

private theorem compatible_backward_flows_on_bounded_open_sets
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ P : MetricCompactLimit (X.toFlowSequence.atTime 0),
            (∀ i, P.convergence.metrics.domain i =
              CanonicalMetricCompactness.canonicalSourceData P.maps i) →
            ∀ U : ℕ → TopologicalSpace.Opens P.limit.M,
              (∀ n, P.limit.basepoint ∈ U n) →
              (∀ n, (U n : Set P.limit.M) ⊆
                riemannianClosedBallOf (I := I3) P.limit.metric P.limit.basepoint ((n : ℝ) + 1)) →
              ∃ delta : ℕ → ℝ, ∃ hd : ∀ n, 0 < delta n, ∃ N : ℕ → ℕ,
                ∃ S : ∀ n, ℕ → SolutionOn (I := I3) (M := U n)
                  (RealTimeInterval.closed (-delta n) 0 (by have := hd n; linarith)),
                  (∀ n i, IsSolutionOn (S n i)) ∧
                  (∀ n i, (U n : Set P.limit.M) ⊆
                    (P.maps.partialDiffeomorph (i + N n)).source) ∧
                  (∀ n i t (x : U n) (v w : TangentSpace I3 x),
                    ((S n i).base.metric t).inner x v w =
                      ((X.term (P.subseq (i + N n))).S.base.metric t).inner
                        (P.maps.partialDiffeomorph (i + N n) x)
                        (mfderiv I3 I3 (P.maps.partialDiffeomorph (i + N n)) x v)
                        (mfderiv I3 I3 (P.maps.partialDiffeomorph (i + N n)) x w)) ∧
                  ∃ rho : ℕ → ℕ, StrictMono rho ∧
                    ∃ g : ∀ n, ℝ → SmoothRiemannianMetric I3 (U n),
                      (∀ n, g n 0 = P.limit.metric.restrictOpen (U n)) ∧
                      (∀ n, IsSolutionOn ({ base.metric := g n } :
                        SolutionOn (I := I3) (M := U n)
                          (RealTimeInterval.closed (-delta n / 2) 0
                            (by have := hd n; linarith)))) ∧
                      (∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ,
                        ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
                          ∀ t ∈ Icc (-delta n / 2) 0,
                            metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
                              (g n t) (P.limit.metric.restrictOpen (U n)) < epsilon) ∧
                      (∀ n m, ∀ W : TopologicalSpace.Opens P.limit.M,
                        (hWn : W ≤ U n) → (hWm : W ≤ U m) →
                        ∀ t, t ∈ Icc (-delta n / 2) 0 → t ∈ Icc (-delta m / 2) 0 →
                          (g n t).restrictOpenOfSubset hWn =
                            (g m t).restrictOpenOfSubset hWm) := by
  obtain ⟨epsStar, hepsStar, hlocal⟩ :=
    exists_local_pullback_curvature_bounds_of_terminal_metric_convergence hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X P hcanonical U hpU hU
  let _ (n : ℕ) : SigmaCompactSpace (U n) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 (U n).isOpen)
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hlocalU (n : ℕ) :=
    hlocal eps heps hle sigma hsigma Phi hPhi X P hcanonical
      P.limit.basepoint ((n : ℝ) + 1) (by positivity) (U n) (hU n)
  choose delta hd N S hS hsource hmetric hterminal C hC hjet using hlocalU
  have hslab (n : ℕ) : Icc (-delta n / 2) 0 ⊆
      (RealTimeInterval.closed (-delta n) 0 (by have := hd n; linarith)).carrier := by
    intro t ht
    exact ⟨by have := hd n; linarith [ht.1], ht.2⟩
  have hreg (n : ℕ) : Ico (-delta n / 2) 0 ⊆
      (RealTimeInterval.closed (-delta n) 0 (by have := hd n; linarith)).regular := by
    intro t ht
    exact ⟨by have := hd n; linarith [ht.1], ht.2⟩
  obtain ⟨rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩ :=
    exists_common_solution_subsequence_on_terminal_maps_of_terminal_convergence
      X.toFlowSequence P U hpU
      (fun n => RealTimeInterval.closed (-delta n) 0 (by have := hd n; linarith))
      S hS (fun n => P.limit.metric.restrictOpen (U n))
      (fun n => -delta n / 2) (fun _ => 0) (fun n => by have := hd n; linarith)
      hslab hreg hterminal (by
        intro n K _hK q
        exact ⟨C n q, hC n q, Eventually.of_forall fun i t ht x _ =>
          hjet n i q t ⟨by have := hd n; linarith [ht.1], ht.2⟩ x⟩)
      N hsource (fun n i t x v w _ht _hx => hmetric n i t x v w)
  exact ⟨delta, hd, N, S, hS, hsource, hmetric, rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩

theorem exists_compatible_local_backward_flows_on_exhaustion_of_terminal_metric_convergence
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ P : MetricCompactLimit (X.toFlowSequence.atTime 0),
            (∀ i, P.convergence.metrics.domain i =
              CanonicalMetricCompactness.canonicalSourceData P.maps i) →
            ConnectedSpace P.limit.M →
            ∃ U : ℕ → TopologicalSpace.Opens P.limit.M,
              (∀ n, (U n : Set P.limit.M) =
                riemannianBallOf (I := I3) P.limit.metric P.limit.basepoint ((n : ℝ) + 1)) ∧
              ExhaustsByOpen (fun n => (U n : Set P.limit.M)) ∧
              (∀ n, IsCompact (closure (U n : Set P.limit.M))) ∧
              ∃ delta : ℕ → ℝ, ∃ hd : ∀ n, 0 < delta n, ∃ N : ℕ → ℕ,
                ∃ S : ∀ n, ℕ → SolutionOn (I := I3) (M := U n)
                  (RealTimeInterval.closed (-delta n) 0 (by have := hd n; linarith)),
                  (∀ n i, IsSolutionOn (S n i)) ∧
                  (∀ n i, (U n : Set P.limit.M) ⊆
                    (P.maps.partialDiffeomorph (i + N n)).source) ∧
                  (∀ n i t (x : U n) (v w : TangentSpace I3 x),
                    ((S n i).base.metric t).inner x v w =
                      ((X.term (P.subseq (i + N n))).S.base.metric t).inner
                        (P.maps.partialDiffeomorph (i + N n) x)
                        (mfderiv I3 I3 (P.maps.partialDiffeomorph (i + N n)) x v)
                        (mfderiv I3 I3 (P.maps.partialDiffeomorph (i + N n)) x w)) ∧
                  ∃ rho : ℕ → ℕ, StrictMono rho ∧
                    ∃ g : ∀ n, ℝ → SmoothRiemannianMetric I3 (U n),
                      (∀ n, g n 0 = P.limit.metric.restrictOpen (U n)) ∧
                      (∀ n, IsSolutionOn ({ base.metric := g n } :
                        SolutionOn (I := I3) (M := U n)
                          (RealTimeInterval.closed (-delta n / 2) 0
                            (by have := hd n; linarith)))) ∧
                      (∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ,
                        ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
                          ∀ t ∈ Icc (-delta n / 2) 0,
                            metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
                              (g n t) (P.limit.metric.restrictOpen (U n)) < epsilon) ∧
                      (∀ n m, ∀ W : TopologicalSpace.Opens P.limit.M,
                        (hWn : W ≤ U n) → (hWm : W ≤ U m) →
                        ∀ t, t ∈ Icc (-delta n / 2) 0 → t ∈ Icc (-delta m / 2) 0 →
                          (g n t).restrictOpenOfSubset hWn =
                            (g m t).restrictOpenOfSubset hWm) := by
  obtain ⟨epsStar, hepsStar, hlocal⟩ :=
    compatible_backward_flows_on_bounded_open_sets hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X P hcanonical hconn
  let _ : ConnectedSpace P.limit.M := hconn
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : EMetricSpace P.limit.M := P.limit.emetricSpace
  let U : ℕ → TopologicalSpace.Opens P.limit.M := fun n =>
    ⟨riemannianBallOf (I := I3) P.limit.metric P.limit.basepoint ((n : ℝ) + 1), by
      change IsOpen {x : P.limit.M | edist P.limit.basepoint x < ENNReal.ofReal ((n : ℝ) + 1)}
      exact isOpen_lt (continuous_const.edist continuous_id) continuous_const⟩
  have hbounded (n : ℕ) : (U n : Set P.limit.M) ⊆
      riemannianClosedBallOf (I := I3) P.limit.metric P.limit.basepoint ((n : ℝ) + 1) :=
    fun x hx => (show riemannianEDistOf (I := I3) P.limit.metric
      P.limit.basepoint x < ENNReal.ofReal ((n : ℝ) + 1) from hx).le
  have hbase (n : ℕ) : P.limit.basepoint ∈ U n := by
    change riemannianEDistOf (I := I3) P.limit.metric P.limit.basepoint P.limit.basepoint < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hmono : Monotone (fun n => (U n : Set P.limit.M)) := by
    intro n m hnm
    exact riemannianBallOf_mono _ _ (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hcover : (⋃ n, (U n : Set P.limit.M)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (riemannianEDistOf (I := I3)
      P.limit.metric P.limit.basepoint x).toReal
    refine mem_iUnion.mpr ⟨n, ?_⟩
    exact (ENNReal.lt_ofReal_iff_toReal_lt
      (riemannianEDistOf_ne_top P.limit.metric _ _)).mpr (by linarith)
  have hexhausts : ExhaustsByOpen (fun n => (U n : Set P.limit.M)) := by
    refine ⟨fun n => (U n).isOpen, fun n => hmono (Nat.le_succ n), ?_⟩
    intro K hK
    obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => (U n : Set P.limit.M))
      (fun n => (U n).isOpen) (by rw [hcover]; exact subset_univ K)
      (fun n m => ⟨max n m, hmono (le_max_left n m), hmono (le_max_right n m)⟩)
    exact ⟨n, fun m hnm => hn.trans (hmono hnm)⟩
  have hcomplete : RiemannianMetricComplete (I := I3) P.limit.metric :=
    ⟨MetricComplete.complete (I := I3) P.limit P.limit_complete⟩
  have hcompact (n : ℕ) : IsCompact (closure (U n : Set P.limit.M)) := by
    have hK := hcomplete.closedEBall_isCompact P.limit.basepoint ((n : ℝ) + 1)
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (hbounded n) hK.isClosed)
  exact ⟨U, fun _ => rfl, hexhausts, hcompact,
    hlocal eps heps hle sigma hsigma Phi hPhi X P hcanonical U hbase hbounded⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalCompatibleBackwardFlow.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalNonnegativeCurvature.lean ======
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

theorem secLower_zero_of_normalized_pullback_metric_convergence
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi)
    (hPhi : AdmissiblePinchingFunction Phi)
    (P : MetricCompactLimit (X.toFlowSequence.atTime 0))
    (U : TopologicalSpace.Opens P.limit.M) (hpU : P.limit.basepoint ∈ U)
    (N : ℕ) (rho : ℕ → ℕ) (hrho : StrictMono rho)
    (t : ℝ) (ht : t ≤ 0)
    (G : ℕ → SmoothRiemannianMetric I3 U) (g r : SmoothRiemannianMetric I3 U)
    (hsource : ∀ j, (U : Set P.limit.M) ⊆
      (P.maps.partialDiffeomorph (j + N)).source)
    (hmetric : ∀ j (x : U) (v w : TangentSpace I3 x),
      (G j).inner x v w =
        ((X.term (P.subseq (j + N))).S.base.metric t).inner
          (P.maps.partialDiffeomorph (j + N) x)
          (mfderiv I3 I3 (P.maps.partialDiffeomorph (j + N)) x v)
          (mfderiv I3 I3 (P.maps.partialDiffeomorph (j + N)) x w))
    (hconv : MetricCInfConvergenceOnCompacts (fun i => G (rho i - N)) g r) :
    SecLower g 0 univ := by
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I3 U.isOpen)
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let Q : PointedRiemannianManifold (I := I3) := {
    M := U
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := ⟨P.limit.basepoint, hpU⟩
    metric := g }
  let f : ℕ → ℕ := fun i => P.subseq (rho i - N + N)
  let F (i : ℕ) := P.maps.partialDiffeomorph (rho i - N + N)
  obtain ⟨Psi, _hPsi, C, hcanonical⟩ :=
    exists_pointed_metric_convergence_of_pullback_on_open
      (X.toFlowSequence.atTime t) P.limit f F U hpU
      (fun i => hsource (rho i - N)) (fun i => P.maps.basepoint_map (rho i - N + N))
      (fun i => G (rho i - N)) g r (fun i => hmetric (rho i - N)) hconv
  have hf : Tendsto f atTop atTop := by
    have heq : f =ᶠ[atTop] fun i => P.subseq (rho i) := by
      filter_upwards [eventually_ge_atTop N] with i hi
      dsimp only [f]
      rw [Nat.sub_add_cancel (hi.trans (hrho.id_le i))]
    exact (P.strictMono.tendsto_atTop.comp hrho.tendsto_atTop).congr' heq.symm
  have htime : ∀ᶠ i in atTop, t ∈ (X.interval (f i)).carrier := by
    filter_upwards [(X.depth_tendsto.comp hf).eventually_ge_atTop (-t)] with i hi
    change -t ≤ X.depth (f i) at hi
    rw [X.carrier_eq]
    exact ⟨by linarith [X.depth_pos (f i)], ht⟩
  have hpinching : ∀ᶠ i in atTop, ∀ y : (X.term (f i)).M,
      curvatureOperatorLowerBoundAt ((X.term (f i)).S.base.metric t) y
        (metricAlgebraicCurvatureTensorAt ((X.term (f i)).S.base.metric t) y)
        (rescalePinchingFunction (X.scale (f i)) Phi
          (metricScalarAt ((X.term (f i)).S.base.metric t) y)) := by
    filter_upwards [htime] with i hi
    intro y
    have h := X.pinching (f i) t hi y
    have hval : ((X.term (f i)).S.base.rm04 t) y =
        metricRm04At ((X.term (f i)).S.base.metric t) y := by
      simp only [SolutionFamily.rm04]
      exact metricRm04_apply _ _
    have hK : (X.term (f i)).S.scalar t y =
        metricScalarAt ((X.term (f i)).S.base.metric t) y := by
      simp only [SolutionOn.scalar, SolutionFamily.scalar]
    intro n c v w
    have hh := h n c v w
    simp only [algebraicCurvatureOperatorQuadraticEval, algebraicCurvatureIdentityQuadraticEval,
      hval, hK] at hh ⊢
    exact hh
  have hmain := sectional_nonnegative_of_pointed_admissible_pinching_eventually
    (X := X.toFlowSequence.atTime t) (L := Q) (F := Psi) C hcanonical hPhi X.scale
    X.scale_pos (X.scale_tendsto.comp hf) hpinching
  intro x _ v w
  have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := I3) v w w v := by
    funext i
    fin_cases i <;> simp [vec4]
  simpa only [SecLower, zero_mul, metricRm04StandardAt_apply, hvec] using hmain x v w


theorem exists_compatible_nonnegative_local_backward_flows_on_exhaustion_of_terminal_metric_convergence
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
        ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
          ∀ P : MetricCompactLimit (X.toFlowSequence.atTime 0),
            (∀ i, P.convergence.metrics.domain i =
              CanonicalMetricCompactness.canonicalSourceData P.maps i) →
            ConnectedSpace P.limit.M →
            ∃ U : ℕ → TopologicalSpace.Opens P.limit.M,
              (∀ n, (U n : Set P.limit.M) =
                riemannianBallOf (I := I3) P.limit.metric P.limit.basepoint ((n : ℝ) + 1)) ∧
              ExhaustsByOpen (fun n => (U n : Set P.limit.M)) ∧
              (∀ n, IsCompact (closure (U n : Set P.limit.M))) ∧
              ∃ delta : ℕ → ℝ, ∃ hd : ∀ n, 0 < delta n, ∃ N : ℕ → ℕ,
                ∃ S : ∀ n, ℕ → SolutionOn (I := I3) (M := U n)
                  (RealTimeInterval.closed (-delta n) 0 (by have := hd n; linarith)),
                  (∀ n i, IsSolutionOn (S n i)) ∧
                  (∀ n i, (U n : Set P.limit.M) ⊆
                    (P.maps.partialDiffeomorph (i + N n)).source) ∧
                  (∀ n i t (x : U n) (v w : TangentSpace I3 x),
                    ((S n i).base.metric t).inner x v w =
                      ((X.term (P.subseq (i + N n))).S.base.metric t).inner
                        (P.maps.partialDiffeomorph (i + N n) x)
                        (mfderiv I3 I3 (P.maps.partialDiffeomorph (i + N n)) x v)
                        (mfderiv I3 I3 (P.maps.partialDiffeomorph (i + N n)) x w)) ∧
                  ∃ rho : ℕ → ℕ, StrictMono rho ∧
                    ∃ g : ∀ n, ℝ → SmoothRiemannianMetric I3 (U n),
                      (∀ n, g n 0 = P.limit.metric.restrictOpen (U n)) ∧
                      (∀ n, IsSolutionOn ({ base.metric := g n } :
                        SolutionOn (I := I3) (M := U n)
                          (RealTimeInterval.closed (-delta n / 2) 0
                            (by have := hd n; linarith)))) ∧
                      (∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ,
                        ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
                          ∀ t ∈ Icc (-delta n / 2) 0,
                            metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
                              (g n t) (P.limit.metric.restrictOpen (U n)) < epsilon) ∧
                      (∀ n m, ∀ W : TopologicalSpace.Opens P.limit.M,
                        (hWn : W ≤ U n) → (hWm : W ≤ U m) →
                        ∀ t, t ∈ Icc (-delta n / 2) 0 → t ∈ Icc (-delta m / 2) 0 →
                          (g n t).restrictOpenOfSubset hWn =
                            (g m t).restrictOpenOfSubset hWm) ∧
                      (∀ n t, t ∈ Icc (-delta n / 2) 0 → SecLower (g n t) 0 univ) := by
  obtain ⟨epsStar, hepsStar, hmain⟩ :=
    exists_compatible_local_backward_flows_on_exhaustion_of_terminal_metric_convergence hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi X P hcanonical hconn
  let _ : ConnectedSpace P.limit.M := hconn
  obtain ⟨U, hUeq, hexhausts, hcompact, delta, hd, N, S, hS, hsource, hmetric,
    rho, hrho, g, hg0, hsol, hconv, hoverlap⟩ :=
    hmain eps heps hle sigma hsigma Phi hPhi X P hcanonical hconn
  refine ⟨U, hUeq, hexhausts, hcompact, delta, hd, N, S, hS, hsource, hmetric,
    rho, hrho, g, hg0, hsol, hconv, hoverlap, ?_⟩
  intro n t ht
  have hpU : P.limit.basepoint ∈ U n := by
    change P.limit.basepoint ∈ (U n : Set P.limit.M)
    rw [hUeq n]
    change riemannianEDistOf (I := I3) P.limit.metric P.limit.basepoint P.limit.basepoint < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  let G : ℕ → SmoothRiemannianMetric I3 (U n) := fun j => (S n j).base.metric t
  have hconv_t : MetricCInfConvergenceOnCompacts
      (fun i => G (rho i - N n)) (g n t)
        (P.limit.metric.restrictOpen (U n)) := by
    intro K hK p epsilon hepsilon
    obtain ⟨j, hj⟩ := hconv n K hK p epsilon hepsilon
    refine ⟨j, ?_⟩
    intro i hi
    exact hj i hi t ht
  exact secLower_zero_of_normalized_pullback_metric_convergence X hPhi P (U n) hpU
    (N n) rho hrho t ht.2 G (g n t)
    (P.limit.metric.restrictOpen (U n)) (fun j => hsource n j)
    (fun j x v w => hmetric n j t x v w) hconv_t

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalNonnegativeCurvature.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalBackwardMetricLimit.lean ======
section


set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped _root_.Manifold ContDiff _root_.Topology
universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_backward_metric_limit_of_terminal_scalar_bound
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ sigma : ℝ, 0 < sigma → ∀ Phi : ℝ → ℝ, AdmissiblePinchingFunction Phi →
        ∀ A : ℝ, ∃ delta : ℝ, ∃ hd : 0 < delta,
          ∀ X : NormalizedSequence.{u} eps kappa sigma Phi,
            ∀ P : MetricCompactLimit (X.toFlowSequence.atTime 0),
              (∀ i, P.convergence.metrics.domain i =
                CanonicalMetricCompactness.canonicalSourceData P.maps i) →
              ConnectedSpace P.limit.M →
              (∀ x : P.limit.M, metricScalarAt P.limit.metric x ≤ A) →
              ∃ U : ℕ → TopologicalSpace.Opens P.limit.M,
                (∀ n, (U n : Set P.limit.M) =
                  riemannianBallOf (I := I3) P.limit.metric P.limit.basepoint ((n : ℝ) + 1)) ∧
                ExhaustsByOpen (fun n => (U n : Set P.limit.M)) ∧
                (∀ n, IsCompact (closure (U n : Set P.limit.M))) ∧
                ∃ N : ℕ → ℕ,
                  ∃ S : ∀ n, ℕ → SolutionOn (I := I3) (M := U n)
                    (RealTimeInterval.closed (-delta) 0 (by linarith)),
                    (∀ n i, IsSolutionOn (S n i)) ∧
                    (∀ n i, (U n : Set P.limit.M) ⊆
                      (P.maps.partialDiffeomorph (i + N n)).source) ∧
                    (∀ n i t (x : U n) (v w : TangentSpace I3 x),
                      ((S n i).base.metric t).inner x v w =
                        ((X.term (P.subseq (i + N n))).S.base.metric t).inner
                          (P.maps.partialDiffeomorph (i + N n) x)
                          (mfderiv I3 I3 (P.maps.partialDiffeomorph (i + N n)) x v)
                          (mfderiv I3 I3 (P.maps.partialDiffeomorph (i + N n)) x w)) ∧
                    ∃ rho : ℕ → ℕ, StrictMono rho ∧
                      ∃ G : ℝ → SmoothRiemannianMetric I3 P.limit.M,
                        G 0 = P.limit.metric ∧
                        IsSolutionOn ({ base.metric := G } :
                          SolutionOn (I := I3) (M := P.limit.M)
                            (RealTimeInterval.closed (-delta / 2) 0 (by linarith))) ∧
                        (∀ t ∈ Icc (-delta / 2) 0, SecLower (G t) 0 univ) ∧
                        (∀ t ∈ Icc (-delta / 2) 0, RiemannianMetricComplete (G t)) ∧
                        ∀ n, ∀ K : Set (U n), IsCompact K → ∀ p : ℕ,
                          ∀ epsilon : ℝ, 0 < epsilon → ∃ j : ℕ, ∀ i ≥ j,
                            ∀ t ∈ Icc (-delta / 2) 0,
                              metricDerivNormSupOn K p ((S n (rho i - N n)).base.metric t)
                                ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) <
                                  epsilon := by
  obtain ⟨epsStar, hepsStar, hlocal⟩ :=
    exists_compatible_local_backward_flows_of_terminal_scalar_bound hmod
  refine ⟨epsStar, hepsStar, ?_⟩
  intro eps heps hle sigma hsigma Phi hPhi A
  obtain ⟨delta, hd, hlocalA⟩ := hlocal eps heps hle sigma hsigma Phi hPhi A
  refine ⟨delta, hd, ?_⟩
  intro X P hcanonical hconn hscalar
  let _ : ConnectedSpace P.limit.M := hconn
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let _ : EMetricSpace P.limit.M := P.limit.emetricSpace
  let U : ℕ → TopologicalSpace.Opens P.limit.M := fun n =>
    ⟨riemannianBallOf (I := I3) P.limit.metric P.limit.basepoint ((n : ℝ) + 1), by
      change IsOpen {x : P.limit.M | edist P.limit.basepoint x < ENNReal.ofReal ((n : ℝ) + 1)}
      exact isOpen_lt (continuous_const.edist continuous_id) continuous_const⟩
  have hbounded (n : ℕ) : (U n : Set P.limit.M) ⊆
      riemannianClosedBallOf (I := I3) P.limit.metric P.limit.basepoint ((n : ℝ) + 1) :=
    fun x hx => (show riemannianEDistOf (I := I3) P.limit.metric
      P.limit.basepoint x < ENNReal.ofReal ((n : ℝ) + 1) from hx).le
  have hbase (n : ℕ) : P.limit.basepoint ∈ U n := by
    change riemannianEDistOf (I := I3) P.limit.metric P.limit.basepoint P.limit.basepoint < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hmono : Monotone (fun n => (U n : Set P.limit.M)) := by
    intro n m hnm
    exact riemannianBallOf_mono _ _ (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hcover : (⋃ n, (U n : Set P.limit.M)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (riemannianEDistOf (I := I3)
      P.limit.metric P.limit.basepoint x).toReal
    refine mem_iUnion.mpr ⟨n, ?_⟩
    exact (ENNReal.lt_ofReal_iff_toReal_lt
      (riemannianEDistOf_ne_top P.limit.metric _ _)).mpr (by linarith)
  have hexhausts : ExhaustsByOpen (fun n => (U n : Set P.limit.M)) := by
    refine ⟨fun n => (U n).isOpen, fun n => hmono (Nat.le_succ n), ?_⟩
    intro K hK
    obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => (U n : Set P.limit.M))
      (fun n => (U n).isOpen) (by rw [hcover]; exact subset_univ K)
      (fun n m => ⟨max n m, hmono (le_max_left n m), hmono (le_max_right n m)⟩)
    exact ⟨n, fun m hnm => hn.trans (hmono hnm)⟩
  have hcomplete : RiemannianMetricComplete (I := I3) P.limit.metric :=
    ⟨MetricComplete.complete (I := I3) P.limit P.limit_complete⟩
  have hcompact (n : ℕ) : IsCompact (closure (U n : Set P.limit.M)) := by
    have hK := hcomplete.closedEBall_isCompact P.limit.basepoint ((n : ℝ) + 1)
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (hbounded n) hK.isClosed)
  obtain ⟨N, S, hS, hsource, hmetric, rho, hrho, g, hg0, hgsol, hconv, hoverlap⟩ :=
    hlocalA X P hcanonical hscalar U hbase hbounded
  have hUcover : ∀ y : P.limit.M, ∃ n, y ∈ U n := by
    intro y
    have hy : y ∈ (⋃ n, (U n : Set P.limit.M)) := by rw [hcover]; trivial
    exact mem_iUnion.mp hy
  obtain ⟨G, hGsol, hG⟩ := exists_solution_of_compatible_open_cover U hUcover g hgsol
    (fun n m t ht => hoverlap n m (U n ⊓ U m) inf_le_left inf_le_right t ht)
  have hG0 : G 0 = P.limit.metric := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    obtain ⟨n, hyn⟩ := hUcover y
    have heq := (hG n 0 ⟨by linarith, le_rfl⟩).trans (hg0 n)
    exact congrArg (fun k : SmoothRiemannianMetric I3 (U n) => k.inner ⟨y, hyn⟩ v w) heq
  have hsectional : ∀ t ∈ Icc (-delta / 2) 0, ∀ y : P.limit.M,
      ∀ v w : TangentSpace I3 y, 0 ≤ metricRm04StandardAt (G t) y v w w v := by
    intro t ht y v w
    obtain ⟨n, hyn⟩ := hUcover y
    have hn := secLower_zero_of_normalized_pullback_metric_convergence X hPhi P
      (U n) (hbase n) (N n) rho hrho t ht.2
      (fun i => (S n i).base.metric t) (g n t) (P.limit.metric.restrictOpen (U n))
      (hsource n) (fun i => hmetric n i t) (by
        intro K hK p epsilon hepsilon
        obtain ⟨j, hj⟩ := hconv n K hK p epsilon hepsilon
        exact ⟨j, fun i hi => hj i hi t ht⟩)
    have hn' (x : U n) (v w : TangentSpace I3 x) :
        0 ≤ metricRm04StandardAt (g n t) x v w w v := by
      have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := I3) v w w v := by
        funext i
        fin_cases i <;> simp [vec4]
      simpa only [zero_mul, metricRm04StandardAt_apply, hvec] using hn x (mem_univ _) v w
    have hh' := hn' ⟨y, hyn⟩ v w
    rw [← hG n t ht, metricRm04StandardAt_restrictOpen (I := I3) (G t) (U n)
      (⟨y, hyn⟩ : U n) v w w v,
      mfderiv_subtype_val (I := I3) (U n) (⟨y, hyn⟩ : U n)] at hh'
    exact hh'
  refine ⟨U, fun _ => rfl, hexhausts, hcompact,
    N, S, hS, hsource, hmetric, rho, hrho, G, hG0, hGsol, ?_, ?_, ?_⟩
  · intro t ht y _hy v w
    have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := I3) v w w v := by
      funext i
      fin_cases i <;> simp [vec4]
    simpa only [zero_mul, metricRm04StandardAt_apply, hvec] using hsectional t ht y v w
  · intro t ht
    apply complete_at_earlier_time_of_ricci_nonnegative
      ({ base.metric := G } : SolutionOn (I := I3) (M := P.limit.M)
        (RealTimeInterval.closed (-delta / 2) 0 (by linarith))) hGsol
      (a := -delta / 2) (b := 0) (fun _ h => h) (fun _ h => h)
    · intro r hr y v
      change 0 ≤ metricRicciAt (G r) y (vec2 v v)
      rw [metricRicciAt_apply_eq_ricciTensor (I := I3) (G r) y v v]
      exact DifferentialGeometry.Geometry.Riemannian.BonnetMyers.ricci_nonneg_of_sec
        (G r) y ((metricRm04At_mem_tensor04SectionalNonnegativeCone_iff (G r) y).mpr
          (hsectional r ⟨hr.1.le, hr.2.le⟩ y)) v
    · change RiemannianMetricComplete (G 0)
      rw [hG0]
      exact hcomplete
    · exact ht
  · intro n K hK p epsilon hepsilon
    obtain ⟨j, hj⟩ := hconv n K hK p epsilon hepsilon
    refine ⟨j, fun i hi t ht => ?_⟩
    rw [hG n t ht]
    exact hj i hi t ht

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalBackwardMetricLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalBackwardSlabConstruction.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_backward_extension_of_model_curvature_bound
    {kappa : ℝ} (hmod : ModelCurvatureBoundNearBase.{u, 0, 0} I3 kappa)
    {sigma : ℝ} {Phi : ℝ → ℝ} (hsigma : 0 < sigma)
    (hPhi : AdmissiblePinchingFunction Phi) :
    ∃ epsStar : ℝ, 0 < epsStar ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsStar →
      ∀ (X : NormalizedSequence.{u} eps kappa sigma Phi) (L : TerminalLimit X),
        ∃ delta : ℝ, ∃ hd : 0 < delta,
          Nonempty (BackwardExtension L (RealTimeInterval.closed (-delta) 0 (by linarith))) := by
  obtain ⟨ef, hef, hflow⟩ := exists_backward_metric_limit_of_terminal_scalar_bound hmod
  obtain ⟨ec, hec, hbound⟩ := exists_eventually_curvature_bound_of_terminal_metric_scalar_le hmod
  refine ⟨min ef ec, lt_min hef hec, ?_⟩
  intro eps heps hle X L
  let P : MetricCompactLimit (X.toFlowSequence.atTime 0) := {
    subseq := L.subseq
    strictMono := L.strictMono
    limit := L.space
    limit_complete := L.complete
    maps := L.maps
    convergence := { metrics := L.converges } }
  obtain ⟨A, hA⟩ := L.scalar_bound
  obtain ⟨width, hw, hflowA⟩ :=
    hflow eps heps (hle.trans (min_le_left _ _)) sigma hsigma Phi hPhi A
  obtain ⟨depthBound, B, hdepth, hB, hcurv⟩ :=
    hbound eps heps (hle.trans (min_le_right _ _)) sigma hsigma Phi hPhi A
  obtain ⟨U, hUeq, hexhausts, _hcompact, N, F, hF, hsource, hmetric,
    rho, hrho, G, hG0, hG, hsec, hcomplete, hconv⟩ :=
    hflowA X P L.canonical_domains L.connected hA
  let delta := min (width / 4) depthBound
  have hd : 0 < delta := lt_min (by positivity) hdepth
  have hdw : delta ≤ width / 4 := min_le_left _ _
  have hdc : delta ≤ depthBound := min_le_right _ _
  have hsub : Icc (-delta) 0 ⊆ Icc (-width / 2) 0 :=
    Icc_subset_Icc (by linarith) le_rfl
  let D := RealTimeInterval.closed (-delta) 0 (by linarith : -delta ≤ 0)
  let S : SolutionOn (I := I3) (M := L.space.M) D := { base.metric := G }
  have hS : IsSolutionOn S := isSolutionOn_timeRestrict hG hsub
    (Ioo_subset_Ioo (by linarith) le_rfl)
  let C : ℝ := (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt B
  have hC : 0 ≤ C := by positivity
  have hscalar : ∀ t ∈ Icc (-delta) 0, ∀ y : L.space.M,
      |metricScalarAt (G t) y| ≤ C := by
    intro t ht y
    obtain ⟨n, hn⟩ := hexhausts.subset {y} isCompact_singleton
    have hyn : y ∈ U n := hn n le_rfl (mem_singleton y)
    have hpU : P.limit.basepoint ∈ U n := by
      change P.limit.basepoint ∈ (U n : Set P.limit.M)
      rw [hUeq n]
      change riemannianEDistOf (I := I3) P.limit.metric P.limit.basepoint P.limit.basepoint < _
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    let f : ℕ → ℕ := fun i => P.subseq (rho i - N n + N n)
    let Psi (i : ℕ) := P.maps.partialDiffeomorph (rho i - N n + N n)
    obtain ⟨Q, hQmap, Qconv, hQcanonical⟩ :=
      exists_pointed_metric_convergence_of_pullback_on_open
        (X.toFlowSequence.atTime t) P.limit f Psi (U n) hpU
        (fun i => hsource n (rho i - N n))
        (fun i => P.maps.basepoint_map (rho i - N n + N n))
        (fun i => (F n (rho i - N n)).base.metric t)
        ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n))
        (fun i => hmetric n (rho i - N n) t) (by
          intro K hK p epsilon hepsilon
          obtain ⟨j, hj⟩ := hconv n K hK p epsilon hepsilon
          exact ⟨j, fun i hi => hj i hi t (hsub ht)⟩)
    have htconv := (KappaSolutions.pointedScalar_tendsto_of_metricCG_canonical_domains
      Qconv hQcanonical (⟨y, hyn⟩ : U n)).abs
    have hlimit : |metricScalarAt ((G t).restrictOpen (U n)) (⟨y, hyn⟩ : U n)| ≤ C := by
      apply le_of_tendsto htconv
      have hcurvy := hcurv X P.limit P.subseq P.strictMono P.maps P.convergence.metrics
        L.canonical_domains {y} isCompact_singleton (fun z _ => hA z)
      have hshift : Tendsto (fun i => rho i - N n + N n) atTop atTop := by
        apply hrho.tendsto_atTop.congr'
        filter_upwards [eventually_ge_atTop (N n)] with i hi
        exact (Nat.sub_add_cancel (hi.trans (hrho.id_le i))).symm
      filter_upwards [hshift.eventually hcurvy] with i hi
      rw [hQmap]
      dsimp only [f, Psi]
      have hrm := hi.2.2.2 t ⟨by linarith [ht.1], ht.2⟩ y (mem_singleton y)
      have hrm' : Tensor0SBundle.normSq0S (I := I3)
          ((X.term (P.subseq (rho i - N n + N n))).S.base.metric t)
          (P.maps.partialDiffeomorph (rho i - N n + N n) y) 4
          (metricRm04At ((X.term (P.subseq (rho i - N n + N n))).S.base.metric t)
            (P.maps.partialDiffeomorph (rho i - N n + N n) y)) ≤ B := by
        exact (rmNormSq_eq_curvDerivNormSq X (P.subseq (rho i - N n + N n)) t
          (P.maps.partialDiffeomorph (rho i - N n + N n) y)).le.trans hrm
      exact (scalar_abs_le_rm ((X.term (P.subseq (rho i - N n + N n))).S.base.metric t)
        (P.maps.partialDiffeomorph (rho i - N n + N n) y)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrm') (by positivity))
    simpa only [metricScalarAt_restrictOpen] using hlimit
  have hrm : ∀ t ∈ Icc (-delta) 0, ∀ y : L.space.M,
      FlowMetricBall.rmNormSq S t y ≤ 100 ^ 2 * C ^ 2 := by
    intro t ht y
    have hnonneg : metricAlgebraicCurvatureTensorAt (G t) y ∈
        algebraicCurvatureOperatorNonnegativeCone := by
      apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
        (G t) y (by simp [ThreeSpace])).mpr
      intro v w
      have hvec : (fun i => ![v, w, w, v] i) = vec4 (I := I3) v w w v := by
        funext i
        fin_cases i <;> simp [vec4]
      simpa only [zero_mul, metricRm04StandardAt_apply, hvec] using
        hsec t (hsub ht) y (mem_univ _) v w
    have hnorm := normSq_metricRm04_le_scalar_sq_of_curvatureOperator_nonnegative
      (G t) y (by simp [ThreeSpace]) hnonneg
    have hsquare : (metricScalarAt (G t) y) ^ 2 ≤ C ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).mpr (hscalar t ht y)
    exact hnorm.trans (mul_le_mul_of_nonneg_left hsquare (by positivity))
  have hcompare : ∀ K : Set L.space.M, IsCompact K → ∀ a b : ℝ, a ≤ b →
      Icc a b ⊆ Icc (-delta) 0 → ∀ order : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
        ∀ᶠ i in atTop, K ⊆ (P.maps.partialDiffeomorph (rho i)).source ∧
          Nonempty (MetricComparisonOn G ((X.term (P.subseq (rho i))).S.base.metric)
            (P.maps.partialDiffeomorph (rho i)) K (Icc a b) order epsilon) := by
    intro K hK a b hab htimes order epsilon hepsilon
    obtain ⟨n, hn⟩ := hexhausts.subset K hK
    have hKn : K ⊆ U n := hn n le_rfl
    let D' := RealTimeInterval.closed (-width / 2) 0 (by linarith : -width / 2 ≤ 0)
    let F' (i : ℕ) := (F n (rho i - N n)).timeRestrict D'
    have hF' (i : ℕ) : IsSolutionOn (F' i) := isSolutionOn_timeRestrict
      (hF n (rho i - N n)) (Icc_subset_Icc (by linarith) le_rfl)
      (Ioo_subset_Ioo (by linarith) le_rfl)
    have hconv' : ∀ K : Set (U n), IsCompact K → ∀ p : ℕ,
        ∀ eta : ℝ, 0 < eta → ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-width / 4) 0,
          metricDerivNormSupOn K p ((F' i).base.metric t)
            ((G t).restrictOpen (U n)) (P.limit.metric.restrictOpen (U n)) < eta := by
      intro K hK p eta heta
      obtain ⟨j, hj⟩ := hconv n K hK p eta heta
      exact ⟨j, fun i hi t ht => hj i hi t ⟨by linarith [ht.1], ht.2⟩⟩
    have hcomp (J : Set ℝ) (hJ : UniqueDiffOn ℝ J) (hJsub : J ⊆ Icc (-width / 4) 0) :=
      eventually_metricComparisonOn_of_local_flow_convergence
        (U n) F' hF' ({ base.metric := G } : SolutionOn (I := I3) (M := L.space.M) D') hG
        (show -width / 2 < -width / 4 by linarith) (show -width / 4 < 0 by linarith)
        rfl Subset.rfl (P.limit.metric.restrictOpen (U n)) hconv'
        (fun i => (X.term (P.subseq (rho i - N n + N n))).S.base.metric)
        (fun i => P.maps.partialDiffeomorph (rho i - N n + N n))
        (fun i => hmetric n (rho i - N n)) hJ hJsub hK hKn order hepsilon
    have hcomp' : ∀ᶠ i in atTop,
        Nonempty (MetricComparisonOn G
          ((X.term (P.subseq (rho i - N n + N n))).S.base.metric)
          (P.maps.partialDiffeomorph (rho i - N n + N n)) K (Icc a b) order epsilon) := by
      rcases lt_or_eq_of_le hab with hab' | rfl
      · exact hcomp _ (uniqueDiffOn_Icc hab')
          (htimes.trans (Icc_subset_Icc (by linarith) le_rfl))
      · filter_upwards [hcomp (Icc (-width / 4) 0)
          (uniqueDiffOn_Icc (by linarith)) Subset.rfl] with i hi
        obtain ⟨Ci⟩ := hi
        rw [Icc_self]
        exact ⟨Ci.restrictTimeSingleton
          ((Icc_subset_Icc (by linarith) le_rfl) (htimes (by simp))) hepsilon.le⟩
    filter_upwards [hcomp', eventually_ge_atTop (N n)] with i hi hiN
    have heq : rho i - N n + N n = rho i := Nat.sub_add_cancel (hiN.trans (hrho.id_le i))
    have hsrc := hsource n (rho i - N n)
    rw [heq] at hi hsrc
    exact ⟨hKn.trans hsrc, hi⟩
  refine ⟨delta, hd, ⟨{
    solution := S
    isSolution := hS
    terminal := hG0
    subseq := rho
    strictMono := hrho
    convergence := ?_
    complete := ?_
    nonnegative := fun t ht => hsec t (hsub ht)
    compact_time_bound := ?_ }⟩⟩
  · intro K hK a b hab htimes order epsilon hepsilon
    have htime := (X.depth_tendsto.comp
      (P.strictMono.tendsto_atTop.comp hrho.tendsto_atTop)).eventually_ge_atTop delta
    filter_upwards [hcompare K hK a b hab htimes order epsilon hepsilon, htime] with i hi hitime
    refine ⟨?_, hi.1, hi.2⟩
    intro t ht
    rw [X.carrier_eq]
    have htd := htimes ht
    change delta ≤ X.depth (L.subseq (rho i)) at hitime
    refine ⟨?_, htd.2⟩
    change -(2 * X.depth (L.subseq (rho i))) ≤ t
    linarith [htd.1, X.depth_pos (L.subseq (rho i))]
  · intro t ht
    exact (hcomplete t (hsub ht)).complete
  · intro a b _hab htimes
    exact ⟨100 ^ 2 * C ^ 2, fun t ht y => hrm t (htimes ht) y⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalBackwardSlabConstruction.lean ======
