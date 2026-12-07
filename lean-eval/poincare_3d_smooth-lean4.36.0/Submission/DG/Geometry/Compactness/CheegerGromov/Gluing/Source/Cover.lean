-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Transition/Refinement.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Metric/ProperBallExhaustion.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Transition/PairGeometry.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Transition/Pairwise.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Source/Cover.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Transition.Subsequence
import Submission.DG.Geometry.Exponential.GaussLemma.Basic
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Metric.Instances
import Submission.DG.Geometry.Compactness.CheegerGromov.Covering.ExponentialBallCovering
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.MetricCompactness.Assumptions
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.AtomWeights.Convergence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Transition/Refinement.lean ======
section


open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Topology

section HCGNormalTransition

open Bundle
open scoped Manifold ContDiff Bundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type uE} [NormedAddCommGroup E]
variable [NormedSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_normal_transition_limit_subsequence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (metricInput : NormalCoordMetricBounds (I := I) X)
    (phi0 : Nat -> Nat) (hphi0 : StrictMono phi0)
    (x y : ∀ k : Nat, (X.obj (phi0 k)).M)
    {U V Ua Va : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hUa : IsOpen Ua) (hVa : IsOpen Va)
    (hUanorm : ∃ Z : Real, ∀ z ∈ Ua, ‖z‖ ≤ Z)
    (hVanorm : ∃ Z : Real, ∀ z ∈ Va, ‖z‖ ≤ Z)
    (hUmetric : ∀ k,
      U ⊆ Metric.ball (0 : E) (metricInput.radius (phi0 k) (x k)))
    (hVmetric : ∀ k,
      V ⊆ Metric.ball (0 : E) (metricInput.radius (phi0 k) (y k)))
    (hUametric : ∀ k,
      Ua ⊆ Metric.ball (0 : E) (metricInput.radius (phi0 k) (x k)))
    (hVametric : ∀ k,
      Va ⊆ Metric.ball (0 : E) (metricInput.radius (phi0 k) (y k)))
    (hUexp : ∀ k,
      letI : TopologicalSpace (X.obj (phi0 k)).M := (X.obj (phi0 k)).topology
      letI : ChartedSpace H (X.obj (phi0 k)).M := (X.obj (phi0 k)).charted
      letI : IsManifold I ∞ (X.obj (phi0 k)).M := (X.obj (phi0 k)).smooth
      letI : T2Space (TangentBundle I (X.obj (phi0 k)).M) :=
        (X.obj (phi0 k)).t2TangentBundle
      U ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (phi0 k)).metric (x k)))
    (hVexp : ∀ k,
      letI : TopologicalSpace (X.obj (phi0 k)).M := (X.obj (phi0 k)).topology
      letI : ChartedSpace H (X.obj (phi0 k)).M := (X.obj (phi0 k)).charted
      letI : IsManifold I ∞ (X.obj (phi0 k)).M := (X.obj (phi0 k)).smooth
      letI : T2Space (TangentBundle I (X.obj (phi0 k)).M) :=
        (X.obj (phi0 k)).t2TangentBundle
      V ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (phi0 k)).metric (y k)))
    (hUaexp : ∀ k,
      letI : TopologicalSpace (X.obj (phi0 k)).M := (X.obj (phi0 k)).topology
      letI : ChartedSpace H (X.obj (phi0 k)).M := (X.obj (phi0 k)).charted
      letI : IsManifold I ∞ (X.obj (phi0 k)).M := (X.obj (phi0 k)).smooth
      letI : T2Space (TangentBundle I (X.obj (phi0 k)).M) :=
        (X.obj (phi0 k)).t2TangentBundle
      Ua ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (phi0 k)).metric (x k)))
    (hVaexp : ∀ k,
      letI : TopologicalSpace (X.obj (phi0 k)).M := (X.obj (phi0 k)).topology
      letI : ChartedSpace H (X.obj (phi0 k)).M := (X.obj (phi0 k)).charted
      letI : IsManifold I ∞ (X.obj (phi0 k)).M := (X.obj (phi0 k)).smooth
      letI : T2Space (TangentBundle I (X.obj (phi0 k)).M) :=
        (X.obj (phi0 k)).t2TangentBundle
      Va ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (phi0 k)).metric (y k)))
    (hJ : ∀ k, ContDiffOn Real (⊤ : ℕ∞)
      (normalTransition (I := I) (X.obj (phi0 k)) (x k) (y k)) U)
    (hJbar : ∀ k, ContDiffOn Real (⊤ : ℕ∞)
      (normalTransition (I := I) (X.obj (phi0 k)) (y k) (x k)) V)
    (hovlJ : ∀ k,
      NormalOverlapOn (I := I) (X.obj (phi0 k)) (x k) (y k) U)
    (hovlJbar : ∀ k,
      NormalOverlapOn (I := I) (X.obj (phi0 k)) (y k) (x k) V)
    (hmapJ : ∀ k, Set.MapsTo
      (normalTransition (I := I) (X.obj (phi0 k)) (x k) (y k)) U Va)
    (hmapJbar : ∀ k, Set.MapsTo
      (normalTransition (I := I) (X.obj (phi0 k)) (y k) (x k)) V Ua)
    (hLeft : ∀ k, ∀ z ∈ U,
      normalTransition (I := I) (X.obj (phi0 k)) (y k) (x k)
        (normalTransition (I := I) (X.obj (phi0 k)) (x k) (y k) z) = z)
    (hRight : ∀ k, ∀ w ∈ V,
      normalTransition (I := I) (X.obj (phi0 k)) (x k) (y k)
        (normalTransition (I := I) (X.obj (phi0 k)) (y k) (x k) w) = w) :
    ∃ (φ : Nat -> Nat) (Jinf : E -> E) (Jbarinf : E -> E),
      StrictMono φ ∧ StrictMono (phi0 ∘ φ) ∧
        ContDiffOn Real (⊤ : ℕ∞) Jinf U ∧
        ContDiffOn Real (⊤ : ℕ∞) Jbarinf V ∧
        MapCInfConvergenceOnCompacts U
          (fun k => normalTransition (I := I) (X.obj (phi0 (φ k)))
            (x (φ k)) (y (φ k))) Jinf ∧
        MapCInfConvergenceOnCompacts V
          (fun k => normalTransition (I := I) (X.obj (phi0 (φ k)))
            (y (φ k)) (x (φ k))) Jbarinf ∧
        (∀ z ∈ U, Jinf z ∈ V -> Jbarinf (Jinf z) = z) ∧
        (∀ w ∈ V, Jbarinf w ∈ U -> Jinf (Jbarinf w) = w) := by
  obtain ⟨φ, Jinf, Jbarinf, hφ, hJinf, hJbarinf, hconv, hconvbar,
      hleft, hright⟩ :=
    exists_normal_transition_subsequence (I := I) (X := X.subseq phi0)
      (NormalCoordMetricBounds.subseq (I := I) metricInput phi0)
      x y hU hV hUa hVa hUanorm hVanorm
      hUmetric hVmetric hUametric hVametric hUexp hVexp hUaexp hVaexp
      hJ hJbar hovlJ hovlJbar hmapJ hmapJbar hLeft hRight
  refine ⟨φ, Jinf, Jbarinf, hφ, hphi0.comp hφ, hJinf, hJbarinf, ?_, ?_,
    hleft, hright⟩
  · simpa [PointedRiemannianSeq.subseq] using hconv
  · simpa [PointedRiemannianSeq.subseq] using hconvbar

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_finite_normal_transition_limit_subsequence
    {ι : Type*} (s : Finset ι)
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (metricInput : NormalCoordMetricBounds (I := I) X)
    (x y : ι -> forall k : Nat, (X.obj k).M)
    (U V Ua Va : ι -> Set E)
    (hU : forall i, i ∈ s -> IsOpen (U i))
    (hV : forall i, i ∈ s -> IsOpen (V i))
    (hUa : forall i, i ∈ s -> IsOpen (Ua i))
    (hVa : forall i, i ∈ s -> IsOpen (Va i))
    (hUanorm : forall i, i ∈ s -> ∃ Z : Real, ∀ z ∈ Ua i, ‖z‖ ≤ Z)
    (hVanorm : forall i, i ∈ s -> ∃ Z : Real, ∀ z ∈ Va i, ‖z‖ ≤ Z)
    (hUmetric : forall i, i ∈ s -> forall k,
      U i ⊆ Metric.ball (0 : E) (metricInput.radius k (x i k)))
    (hVmetric : forall i, i ∈ s -> forall k,
      V i ⊆ Metric.ball (0 : E) (metricInput.radius k (y i k)))
    (hUametric : forall i, i ∈ s -> forall k,
      Ua i ⊆ Metric.ball (0 : E) (metricInput.radius k (x i k)))
    (hVametric : forall i, i ∈ s -> forall k,
      Va i ⊆ Metric.ball (0 : E) (metricInput.radius k (y i k)))
    (hUexp : forall i, i ∈ s -> forall k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      U i ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric (x i k)))
    (hVexp : forall i, i ∈ s -> forall k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      V i ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric (y i k)))
    (hUaexp : forall i, i ∈ s -> forall k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      Ua i ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric (x i k)))
    (hVaexp : forall i, i ∈ s -> forall k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      Va i ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric (y i k)))
    (hJ : forall i, i ∈ s -> forall k, ContDiffOn Real (⊤ : ℕ∞)
      (normalTransition (I := I) (X.obj k) (x i k) (y i k)) (U i))
    (hJbar : forall i, i ∈ s -> forall k, ContDiffOn Real (⊤ : ℕ∞)
      (normalTransition (I := I) (X.obj k) (y i k) (x i k)) (V i))
    (hovlJ : forall i, i ∈ s -> forall k,
      NormalOverlapOn (I := I) (X.obj k) (x i k) (y i k) (U i))
    (hovlJbar : forall i, i ∈ s -> forall k,
      NormalOverlapOn (I := I) (X.obj k) (y i k) (x i k) (V i))
    (hmapJ : forall i, i ∈ s -> forall k, Set.MapsTo
      (normalTransition (I := I) (X.obj k) (x i k) (y i k)) (U i) (Va i))
    (hmapJbar : forall i, i ∈ s -> forall k, Set.MapsTo
      (normalTransition (I := I) (X.obj k) (y i k) (x i k)) (V i) (Ua i))
    (hLeft : forall i, i ∈ s -> forall k, forall z, z ∈ U i ->
      normalTransition (I := I) (X.obj k) (y i k) (x i k)
        (normalTransition (I := I) (X.obj k) (x i k) (y i k) z) = z)
    (hRight : forall i, i ∈ s -> forall k, forall w, w ∈ V i ->
      normalTransition (I := I) (X.obj k) (x i k) (y i k)
        (normalTransition (I := I) (X.obj k) (y i k) (x i k) w) = w) :
    exists phi : Nat -> Nat, StrictMono phi /\
      forall i, i ∈ s -> exists Jinf : E -> E, exists Jbarinf : E -> E,
        ContDiffOn Real (⊤ : ℕ∞) Jinf (U i) /\
        ContDiffOn Real (⊤ : ℕ∞) Jbarinf (V i) /\
        MapCInfConvergenceOnCompacts (U i)
          (fun k => normalTransition (I := I) (X.obj (phi k))
            (x i (phi k)) (y i (phi k))) Jinf /\
        MapCInfConvergenceOnCompacts (V i)
          (fun k => normalTransition (I := I) (X.obj (phi k))
            (y i (phi k)) (x i (phi k))) Jbarinf /\
        (forall z, z ∈ U i -> Jinf z ∈ V i -> Jbarinf (Jinf z) = z) /\
        (forall w, w ∈ V i -> Jbarinf w ∈ U i -> Jinf (Jbarinf w) = w) := by
  classical
  revert hU hV hUa hVa hUanorm hVanorm hUmetric hVmetric hUametric hVametric
    hUexp hVexp hUaexp hVaexp hJ hJbar hovlJ hovlJbar hmapJ hmapJbar hLeft hRight
  induction s using Finset.induction with
  | empty =>
      intro hU hV hUa hVa hUanorm hVanorm hUmetric hVmetric hUametric hVametric
        hUexp hVexp hUaexp hVaexp hJ hJbar hovlJ hovlJbar hmapJ hmapJbar
        hLeft hRight
      exact ⟨id, strictMono_id, fun i hi => by simp at hi⟩
  | @insert a s ha IH =>
      intro hU hV hUa hVa hUanorm hVanorm hUmetric hVmetric hUametric hVametric
        hUexp hVexp hUaexp hVaexp hJ hJbar hovlJ hovlJbar hmapJ hmapJbar
        hLeft hRight
      obtain ⟨phi0, hphi0, hprev⟩ :=
        IH
          (fun i hi => hU i (Finset.mem_insert_of_mem hi))
          (fun i hi => hV i (Finset.mem_insert_of_mem hi))
          (fun i hi => hUa i (Finset.mem_insert_of_mem hi))
          (fun i hi => hVa i (Finset.mem_insert_of_mem hi))
          (fun i hi => hUanorm i (Finset.mem_insert_of_mem hi))
          (fun i hi => hVanorm i (Finset.mem_insert_of_mem hi))
          (fun i hi => hUmetric i (Finset.mem_insert_of_mem hi))
          (fun i hi => hVmetric i (Finset.mem_insert_of_mem hi))
          (fun i hi => hUametric i (Finset.mem_insert_of_mem hi))
          (fun i hi => hVametric i (Finset.mem_insert_of_mem hi))
          (fun i hi => hUexp i (Finset.mem_insert_of_mem hi))
          (fun i hi => hVexp i (Finset.mem_insert_of_mem hi))
          (fun i hi => hUaexp i (Finset.mem_insert_of_mem hi))
          (fun i hi => hVaexp i (Finset.mem_insert_of_mem hi))
          (fun i hi => hJ i (Finset.mem_insert_of_mem hi))
          (fun i hi => hJbar i (Finset.mem_insert_of_mem hi))
          (fun i hi => hovlJ i (Finset.mem_insert_of_mem hi))
          (fun i hi => hovlJbar i (Finset.mem_insert_of_mem hi))
          (fun i hi => hmapJ i (Finset.mem_insert_of_mem hi))
          (fun i hi => hmapJbar i (Finset.mem_insert_of_mem hi))
          (fun i hi => hLeft i (Finset.mem_insert_of_mem hi))
          (fun i hi => hRight i (Finset.mem_insert_of_mem hi))
      obtain ⟨phi1, Jinf, Jbarinf, hphi1, hcomp, hJinf, hJbarinf, hJ, hJbar,
          hleft, hright⟩ :=
        exists_normal_transition_limit_subsequence (I := I) metricInput phi0 hphi0
          (fun k => x a (phi0 k)) (fun k => y a (phi0 k))
          (hU a (Finset.mem_insert_self a s)) (hV a (Finset.mem_insert_self a s))
          (hUa a (Finset.mem_insert_self a s)) (hVa a (Finset.mem_insert_self a s))
          (hUanorm a (Finset.mem_insert_self a s))
          (hVanorm a (Finset.mem_insert_self a s))
          (fun k => hUmetric a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => hVmetric a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => hUametric a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => hVametric a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => hUexp a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => hVexp a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => hUaexp a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => hVaexp a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => hJ a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => hJbar a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => hovlJ a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => hovlJbar a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => hmapJ a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => hmapJbar a (Finset.mem_insert_self a s) (phi0 k))
          (fun k z hz => hLeft a (Finset.mem_insert_self a s) (phi0 k) z hz)
          (fun k w hw => hRight a (Finset.mem_insert_self a s) (phi0 k) w hw)
      refine ⟨phi0 ∘ phi1, hcomp, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · refine ⟨Jinf, Jbarinf, hJinf, hJbarinf, ?_, ?_, hleft, hright⟩
        · simpa [Function.comp_apply] using hJ
        · simpa [Function.comp_apply] using hJbar
      · obtain ⟨Jprev, Jbarprev, hJprev, hJbarprev, hconv, hconvbar,
            hleftprev, hrightprev⟩ := hprev i his
        refine ⟨Jprev, Jbarprev, hJprev, hJbarprev, ?_, ?_, hleftprev, hrightprev⟩
        · simpa [Function.comp_apply] using hconv.comp_subseq hphi1
        · simpa [Function.comp_apply] using hconvbar.comp_subseq hphi1

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_normal_transition_limit_subsequence_of_finite
    {ι : Type*} [Finite ι]
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (metricInput : NormalCoordMetricBounds (I := I) X)
    (x y : ι -> forall k : Nat, (X.obj k).M)
    (U V Ua Va : ι -> Set E)
    (hU : forall i, IsOpen (U i))
    (hV : forall i, IsOpen (V i))
    (hUa : forall i, IsOpen (Ua i))
    (hVa : forall i, IsOpen (Va i))
    (hUanorm : forall i, ∃ Z : Real, ∀ z ∈ Ua i, ‖z‖ ≤ Z)
    (hVanorm : forall i, ∃ Z : Real, ∀ z ∈ Va i, ‖z‖ ≤ Z)
    (hUmetric : forall i k,
      U i ⊆ Metric.ball (0 : E) (metricInput.radius k (x i k)))
    (hVmetric : forall i k,
      V i ⊆ Metric.ball (0 : E) (metricInput.radius k (y i k)))
    (hUametric : forall i k,
      Ua i ⊆ Metric.ball (0 : E) (metricInput.radius k (x i k)))
    (hVametric : forall i k,
      Va i ⊆ Metric.ball (0 : E) (metricInput.radius k (y i k)))
    (hUexp : forall i k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      U i ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric (x i k)))
    (hVexp : forall i k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      V i ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric (y i k)))
    (hUaexp : forall i k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      Ua i ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric (x i k)))
    (hVaexp : forall i k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      Va i ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj k).metric (y i k)))
    (hJ : forall i k, ContDiffOn Real (⊤ : ℕ∞)
      (normalTransition (I := I) (X.obj k) (x i k) (y i k)) (U i))
    (hJbar : forall i k, ContDiffOn Real (⊤ : ℕ∞)
      (normalTransition (I := I) (X.obj k) (y i k) (x i k)) (V i))
    (hovlJ : forall i, forall k,
      NormalOverlapOn (I := I) (X.obj k) (x i k) (y i k) (U i))
    (hovlJbar : forall i, forall k,
      NormalOverlapOn (I := I) (X.obj k) (y i k) (x i k) (V i))
    (hmapJ : forall i k, Set.MapsTo
      (normalTransition (I := I) (X.obj k) (x i k) (y i k)) (U i) (Va i))
    (hmapJbar : forall i k, Set.MapsTo
      (normalTransition (I := I) (X.obj k) (y i k) (x i k)) (V i) (Ua i))
    (hLeft : forall i, forall k, forall z, z ∈ U i ->
      normalTransition (I := I) (X.obj k) (y i k) (x i k)
        (normalTransition (I := I) (X.obj k) (x i k) (y i k) z) = z)
    (hRight : forall i, forall k, forall w, w ∈ V i ->
      normalTransition (I := I) (X.obj k) (x i k) (y i k)
        (normalTransition (I := I) (X.obj k) (y i k) (x i k) w) = w) :
    exists phi : Nat -> Nat, StrictMono phi /\
      exists Jinf : ι -> E -> E, exists Jbarinf : ι -> E -> E,
        forall i,
          ContDiffOn Real (⊤ : ℕ∞) (Jinf i) (U i) /\
          ContDiffOn Real (⊤ : ℕ∞) (Jbarinf i) (V i) /\
          ContinuousOn (Jinf i) (U i) /\
          ContinuousOn (Jbarinf i) (V i) /\
          MapCInfConvergenceOnCompacts (U i)
            (fun k => normalTransition (I := I) (X.obj (phi k))
              (x i (phi k)) (y i (phi k))) (Jinf i) /\
          MapCInfConvergenceOnCompacts (V i)
            (fun k => normalTransition (I := I) (X.obj (phi k))
              (y i (phi k)) (x i (phi k))) (Jbarinf i) /\
          (forall z, z ∈ U i -> Jinf i z ∈ V i -> Jbarinf i (Jinf i z) = z) /\
          (forall w, w ∈ V i -> Jbarinf i w ∈ U i -> Jinf i (Jbarinf i w) = w) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨phi, hphi, hlim⟩ :=
    exists_finite_normal_transition_limit_subsequence (I := I) (Finset.univ : Finset ι) metricInput x y U V Ua Va
      (fun i _ => hU i) (fun i _ => hV i)
      (fun i _ => hUa i) (fun i _ => hVa i)
      (fun i _ => hUanorm i) (fun i _ => hVanorm i)
      (fun i _ => hUmetric i) (fun i _ => hVmetric i)
      (fun i _ => hUametric i) (fun i _ => hVametric i)
      (fun i _ => hUexp i) (fun i _ => hVexp i)
      (fun i _ => hUaexp i) (fun i _ => hVaexp i)
      (fun i _ => hJ i) (fun i _ => hJbar i)
      (fun i _ => hovlJ i) (fun i _ => hovlJbar i)
      (fun i _ => hmapJ i) (fun i _ => hmapJbar i)
      (fun i _ => hLeft i) (fun i _ => hRight i)
  let Jinf : ι -> E -> E := fun i =>
    let hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
    Classical.choose (hlim i hi)
  let Jbarinf : ι -> E -> E := fun i =>
    let hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
    Classical.choose (Classical.choose_spec (hlim i hi))
  refine ⟨phi, hphi, Jinf, Jbarinf, fun i => ?_⟩
  let hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  have hspec :
      ContDiffOn Real (⊤ : ℕ∞) (Classical.choose (hlim i hi)) (U i) ∧
      ContDiffOn Real (⊤ : ℕ∞)
        (Classical.choose (Classical.choose_spec (hlim i hi))) (V i) ∧
      MapCInfConvergenceOnCompacts (U i)
        (fun k => normalTransition (I := I) (X.obj (phi k))
          (x i (phi k)) (y i (phi k))) (Classical.choose (hlim i hi)) ∧
      MapCInfConvergenceOnCompacts (V i)
        (fun k => normalTransition (I := I) (X.obj (phi k))
          (y i (phi k)) (x i (phi k)))
        (Classical.choose (Classical.choose_spec (hlim i hi))) ∧
      (forall z, z ∈ U i ->
        Classical.choose (hlim i hi) z ∈ V i ->
          Classical.choose (Classical.choose_spec (hlim i hi))
            (Classical.choose (hlim i hi) z) = z) ∧
      (forall w, w ∈ V i ->
        Classical.choose (Classical.choose_spec (hlim i hi)) w ∈ U i ->
          Classical.choose (hlim i hi)
            (Classical.choose (Classical.choose_spec (hlim i hi)) w) = w) :=
    Classical.choose_spec (Classical.choose_spec (hlim i hi))
  rcases hspec with ⟨hJinf, hJbarinf, hconv, hconvbar, hleft, hright⟩
  have hJcont : ContinuousOn (Classical.choose (hlim i hi)) (U i) :=
    hJinf.continuousOn
  have hJbarcont :
      ContinuousOn (Classical.choose (Classical.choose_spec (hlim i hi))) (V i) :=
    hJbarinf.continuousOn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Jinf] using hJinf
  · simpa [Jbarinf] using hJbarinf
  · simpa [Jinf] using hJcont
  · simpa [Jbarinf] using hJbarcont
  · simpa [Jinf] using hconv
  · simpa [Jbarinf] using hconvbar
  · intro z hz hzV
    dsimp [Jinf, Jbarinf] at hzV ⊢
    exact hleft z hz hzV
  · intro w hw hwU
    dsimp [Jinf, Jbarinf] at hwU ⊢
    exact hright w hw hwU

structure NormalTransAt
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)} {ι : Type*}
    (metricInput : NormalCoordMetricBounds (I := I) X)
    (x y : ι → ∀ k : Nat, (X.obj k).M)
    (U V Ua Va : ι → Set E) (i : ι) (k : Nat) : Prop where
  Umetric : U i ⊆ Metric.ball (0 : E) (metricInput.radius k (x i k))
  Vmetric : V i ⊆ Metric.ball (0 : E) (metricInput.radius k (y i k))
  Uametric : Ua i ⊆ Metric.ball (0 : E) (metricInput.radius k (x i k))
  Vametric : Va i ⊆ Metric.ball (0 : E) (metricInput.radius k (y i k))
  Uexp :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
    U i ⊆ Metric.ball (0 : E)
      (expMapC2Radius (I := I) (X.obj k).metric (x i k))
  Vexp :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
    V i ⊆ Metric.ball (0 : E)
      (expMapC2Radius (I := I) (X.obj k).metric (y i k))
  Uaexp :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
    Ua i ⊆ Metric.ball (0 : E)
      (expMapC2Radius (I := I) (X.obj k).metric (x i k))
  Vaexp :
    letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
    letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
    letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
    Va i ⊆ Metric.ball (0 : E)
      (expMapC2Radius (I := I) (X.obj k).metric (y i k))
  J : ContDiffOn Real (⊤ : ℕ∞)
    (normalTransition (I := I) (X.obj k) (x i k) (y i k)) (U i)
  Jbar : ContDiffOn Real (⊤ : ℕ∞)
    (normalTransition (I := I) (X.obj k) (y i k) (x i k)) (V i)
  ovlJ : NormalOverlapOn (I := I) (X.obj k) (x i k) (y i k) (U i)
  ovlJbar : NormalOverlapOn (I := I) (X.obj k) (y i k) (x i k) (V i)
  mapJ : Set.MapsTo
    (normalTransition (I := I) (X.obj k) (x i k) (y i k)) (U i) (Va i)
  mapJbar : Set.MapsTo
    (normalTransition (I := I) (X.obj k) (y i k) (x i k)) (V i) (Ua i)
  left : ∀ z, z ∈ U i →
    normalTransition (I := I) (X.obj k) (y i k) (x i k)
      (normalTransition (I := I) (X.obj k) (x i k) (y i k) z) = z
  right : ∀ w, w ∈ V i →
    normalTransition (I := I) (X.obj k) (x i k) (y i k)
      (normalTransition (I := I) (X.obj k) (y i k) (x i k) w) = w

omit [NeZero (Module.finrank ℝ E)] in
theorem existsTransTail
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)} {ι : Type*} [Finite ι]
    (metricInput : NormalCoordMetricBounds (I := I) X)
    (x y : ι → ∀ k : Nat, (X.obj k).M)
    (U V Ua Va : ι → Set E)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hUa : ∀ i, IsOpen (Ua i)) (hVa : ∀ i, IsOpen (Va i))
    (hUanorm : ∀ i, ∃ Z : Real, ∀ z ∈ Ua i, ‖z‖ ≤ Z)
    (hVanorm : ∀ i, ∃ Z : Real, ∀ z ∈ Va i, ‖z‖ ≤ Z)
    (htail : ∀ i, ∀ᶠ k in atTop,
      NormalTransAt (I := I) metricInput x y U V Ua Va i k) :
    ∃ phi : Nat → Nat, StrictMono phi ∧
      ∃ Jinf : ι → E → E, ∃ Jbarinf : ι → E → E,
        ∀ i,
          ContDiffOn Real (⊤ : ℕ∞) (Jinf i) (U i) ∧
          ContDiffOn Real (⊤ : ℕ∞) (Jbarinf i) (V i) ∧
          ContinuousOn (Jinf i) (U i) ∧
          ContinuousOn (Jbarinf i) (V i) ∧
          MapCInfConvergenceOnCompacts (U i)
            (fun k => normalTransition (I := I) (X.obj (phi k))
              (x i (phi k)) (y i (phi k))) (Jinf i) ∧
          MapCInfConvergenceOnCompacts (V i)
            (fun k => normalTransition (I := I) (X.obj (phi k))
              (y i (phi k)) (x i (phi k))) (Jbarinf i) ∧
          (∀ z, z ∈ U i → Jinf i z ∈ V i → Jbarinf i (Jinf i z) = z) ∧
          (∀ w, w ∈ V i → Jbarinf i w ∈ U i → Jinf i (Jbarinf i w) = w) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hall : ∀ᶠ k in atTop, ∀ i : ι,
      NormalTransAt (I := I) metricInput x y U V Ua Va i k :=
    Filter.eventually_all.mpr htail
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
  let tau : Nat → Nat := fun k => k + N
  have htau : StrictMono tau := by
    intro a b hab
    exact Nat.add_lt_add_right hab N
  have hdata (k : Nat) (i : ι) :=
    hN (tau k) (by simpa only [tau] using Nat.le_add_left N k) i
  let xt : ι → ∀ k : Nat, ((X.subseq tau).obj k).M :=
    fun i k => x i (tau k)
  let yt : ι → ∀ k : Nat, ((X.subseq tau).obj k).M :=
    fun i k => y i (tau k)
  obtain ⟨phi1, hphi1, Jinf, Jbarinf, hspec⟩ :=
    exists_normal_transition_limit_subsequence_of_finite (I := I) (X := X.subseq tau)
      (NormalCoordMetricBounds.subseq (I := I) metricInput tau)
      xt yt U V Ua Va hU hV hUa hVa hUanorm hVanorm
      (fun i k => by
        simpa only [NormalCoordMetricBounds.subseq, xt] using (hdata k i).Umetric)
      (fun i k => by
        simpa only [NormalCoordMetricBounds.subseq, yt] using (hdata k i).Vmetric)
      (fun i k => by
        simpa only [NormalCoordMetricBounds.subseq, xt] using (hdata k i).Uametric)
      (fun i k => by
        simpa only [NormalCoordMetricBounds.subseq, yt] using (hdata k i).Vametric)
      (fun i k => by
        simpa only [PointedRiemannianSeq.subseq, xt] using (hdata k i).Uexp)
      (fun i k => by
        simpa only [PointedRiemannianSeq.subseq, yt] using (hdata k i).Vexp)
      (fun i k => by
        simpa only [PointedRiemannianSeq.subseq, xt] using (hdata k i).Uaexp)
      (fun i k => by
        simpa only [PointedRiemannianSeq.subseq, yt] using (hdata k i).Vaexp)
      (fun i k => by
        simpa only [PointedRiemannianSeq.subseq, xt, yt] using (hdata k i).J)
      (fun i k => by
        simpa only [PointedRiemannianSeq.subseq, xt, yt] using (hdata k i).Jbar)
      (fun i k => by
        simpa only [PointedRiemannianSeq.subseq, xt, yt] using (hdata k i).ovlJ)
      (fun i k => by
        simpa only [PointedRiemannianSeq.subseq, xt, yt] using (hdata k i).ovlJbar)
      (fun i k => by
        simpa only [PointedRiemannianSeq.subseq, xt, yt] using (hdata k i).mapJ)
      (fun i k => by
        simpa only [PointedRiemannianSeq.subseq, xt, yt] using (hdata k i).mapJbar)
      (fun i k => by
        simpa only [PointedRiemannianSeq.subseq, xt, yt] using (hdata k i).left)
      (fun i k => by
        simpa only [PointedRiemannianSeq.subseq, xt, yt] using (hdata k i).right)
  let phi : Nat → Nat := tau ∘ phi1
  have hphi : StrictMono phi := by
    simpa only [phi] using htau.comp hphi1
  refine ⟨phi, hphi, Jinf, Jbarinf, fun i => ?_⟩
  refine ⟨(hspec i).1, (hspec i).2.1, (hspec i).2.2.1,
    (hspec i).2.2.2.1, ?_, ?_, (hspec i).2.2.2.2.2.2.1,
    (hspec i).2.2.2.2.2.2.2⟩
  · simpa only [PointedRiemannianSeq.subseq, xt, yt, phi,
      Function.comp_apply] using (hspec i).2.2.2.2.1
  · simpa only [PointedRiemannianSeq.subseq, xt, yt, phi,
      Function.comp_apply] using (hspec i).2.2.2.2.2.1

end HCGNormalTransition

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Transition/Refinement.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Metric/ProperBallExhaustion.lean ======
section

open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Filter Set Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

namespace DifferentialGeometry
namespace CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
variable [NormedSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]

theorem properBall_to_exp
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (ms : MetricSpace Y.M)
    (hreal : ∀ x y : Y.M,
      (letI : EMetricSpace Y.M := Y.emetricSpace
       edist x y) =
      ENNReal.ofReal (letI : MetricSpace Y.M := ms
       dist x y))
    {c : Y.M} {R σ : Real}
    (hR :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      R < metricCoerciveExpRadius (I := I) Y.metric c)
    (hσ :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      R / Real.sqrt (metricCoerciveConst (I := I) Y.metric c) < σ) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : MetricSpace Y.M := ms
    Metric.closedBall c R ⊆
      (fun v : E => expMap (I := I) Y.metric c
        (show TangentSpace I c from v)) '' Metric.ball 0 σ := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := ms
  let : RiemannianBundle (fun x : Y.M => TangentSpace I x) :=
    ⟨Y.metric.toRiemannianMetric⟩
  have hEnorm :
      ∀ x : Y.M, ∀ v : TangentSpace I x,
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (Y.metric.inner x v v)) := by
    intro x v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  intro q hq
  have hdistLe : dist c q ≤ R := by
    simpa [dist_comm] using (Metric.mem_closedBall.mp hq)
  have hed : riemannianEDist I c q = ENNReal.ofReal (dist c q) := by
    calc
      riemannianEDist I c q =
          (letI : EMetricSpace Y.M := Y.emetricSpace (I := I); edist c q) := by rfl
      _ = ENNReal.ofReal (dist c q) := hreal c q
  have hfin : riemannianEDist I c q ≠ (⊤ : ℝ≥0∞) := by
    rw [hed]
    exact ENNReal.ofReal_ne_top
  have hsmall :
      (riemannianEDist I c q).toReal < metricCoerciveExpRadius (I := I) Y.metric c := by
    rw [hed, ENNReal.toReal_ofReal (dist_nonneg : 0 ≤ dist c q)]
    exact hdistLe.trans_lt hR
  obtain ⟨v, _hvTarget, _hvDomain, hvLen, hqEq⟩ :=
    metricBall_subset_normalBall (I := I) Y.metric c hEnorm hfin hsmall
  refine ⟨v, ?_, hqEq.symm⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hcoerc : 0 < metricCoerciveConst (I := I) Y.metric c :=
    metricCoerciveConst_pos (I := I) Y.metric c
  have hsqrtPos : 0 < Real.sqrt (metricCoerciveConst (I := I) Y.metric c) :=
    Real.sqrt_pos.mpr hcoerc
  have hcoercLe :
      metricCoerciveConst (I := I) Y.metric c * ‖v‖ ^ 2 ≤ Y.metric.inner c v v :=
    metricCoerciveConst_le (I := I) Y.metric c v
  have hsqrtLe :
      Real.sqrt (metricCoerciveConst (I := I) Y.metric c) * ‖v‖ ≤
        Real.sqrt (Y.metric.inner c v v) := by
    have hrw :
        Real.sqrt (metricCoerciveConst (I := I) Y.metric c) * ‖v‖ =
          Real.sqrt (metricCoerciveConst (I := I) Y.metric c * ‖v‖ ^ 2) := by
      rw [Real.sqrt_mul hcoerc.le, Real.sqrt_sq (norm_nonneg v)]
    rw [hrw]
    exact Real.sqrt_le_sqrt hcoercLe
  have hmetricLe : Real.sqrt (Y.metric.inner c v v) ≤ R := by
    rw [hvLen, hed, ENNReal.toReal_ofReal (dist_nonneg : 0 ≤ dist c q)]
    exact hdistLe
  have hnormLe :
      ‖v‖ ≤ R / Real.sqrt (metricCoerciveConst (I := I) Y.metric c) := by
    rw [le_div_iff₀ hsqrtPos]
    calc
      ‖v‖ * Real.sqrt (metricCoerciveConst (I := I) Y.metric c) =
          Real.sqrt (metricCoerciveConst (I := I) Y.metric c) * ‖v‖ := by ring
      _ ≤ Real.sqrt (Y.metric.inner c v v) := hsqrtLe
      _ ≤ R := hmetricLe
  exact hnormLe.trans_lt hσ

omit [NeZero (Module.finrank ℝ E)] in
theorem exp_sigma_maps
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (ms : MetricSpace Y.M)
    (hreal : ∀ p q : Y.M,
      (letI : EMetricSpace Y.M := Y.emetricSpace
       edist p q) =
      ENNReal.ofReal (letI : MetricSpace Y.M := ms
       dist p q))
    (x : Y.M) {lam : Real}
    (hmetric :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      ∀ z : E, Y.metric.inner x z z ≤ 2 * ‖z‖ ^ 2)
    (hC2 :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      8 * lam ≤ expMapC2Radius (I := I) Y.metric x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : MetricSpace Y.M := ms
    Set.MapsTo
      (fun z : E => expMap (I := I) Y.metric x (show TangentSpace I x from z))
      (Metric.ball 0 (8 * lam)) (Metric.ball x (16 * lam)) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := ms
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    ⟨Y.metric.toRiemannianMetric⟩
  have hEnorm :
      ∀ y : Y.M, ∀ v : TangentSpace I y,
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (Y.metric.inner y v v)) := by
    intro y v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Metric.mem_ball]
  have hzC2 : ‖z‖ < expMapC2Radius (I := I) Y.metric x := hz.trans_le hC2
  have hedLe := edist_exp_le_radius (I := I) Y.metric x z hEnorm hzC2
  have hed :
      riemannianEDist I x
          (expMap (I := I) Y.metric x (show TangentSpace I x from z)) =
        ENNReal.ofReal
          (dist x (expMap (I := I) Y.metric x (show TangentSpace I x from z))) := by
    calc
      riemannianEDist I x
          (expMap (I := I) Y.metric x (show TangentSpace I x from z)) =
          (letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
           edist x (expMap (I := I) Y.metric x (show TangentSpace I x from z))) := by rfl
      _ = ENNReal.ofReal
          (dist x (expMap (I := I) Y.metric x (show TangentSpace I x from z))) :=
        hreal x (expMap (I := I) Y.metric x (show TangentSpace I x from z))
  have hdistSqrt :
      dist x (expMap (I := I) Y.metric x (show TangentSpace I x from z)) ≤
        Real.sqrt (Y.metric.inner x z z) := by
    rw [hed] at hedLe
    exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hedLe
  have hsqrtMetric : Real.sqrt (Y.metric.inner x z z) ≤ Real.sqrt 2 * ‖z‖ := by
    calc
      Real.sqrt (Y.metric.inner x z z) ≤ Real.sqrt (2 * ‖z‖ ^ 2) :=
        Real.sqrt_le_sqrt (hmetric z)
      _ = Real.sqrt 2 * ‖z‖ := by
        rw [Real.sqrt_mul (by norm_num : (0 : Real) ≤ 2),
          Real.sqrt_sq (norm_nonneg z)]
  have hsqrtTwo : Real.sqrt 2 < (2 : Real) := by
    have hsqrtSq := Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2)
    have hsqrtNonneg := Real.sqrt_nonneg (2 : Real)
    nlinarith
  have hrootNorm : Real.sqrt 2 * ‖z‖ ≤ 2 * ‖z‖ :=
    mul_le_mul_of_nonneg_right hsqrtTwo.le (norm_nonneg z)
  calc
    dist (expMap (I := I) Y.metric x (show TangentSpace I x from z)) x =
        dist x (expMap (I := I) Y.metric x (show TangentSpace I x from z)) := dist_comm _ _
    _ ≤ Real.sqrt (Y.metric.inner x z z) := hdistSqrt
    _ ≤ Real.sqrt 2 * ‖z‖ := hsqrtMetric
    _ ≤ 2 * ‖z‖ := hrootNorm
    _ < 16 * lam := by nlinarith

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Metric/ProperBallExhaustion.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Transition/PairGeometry.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

omit [CompleteSpace E] in
theorem NetLimitData.sigmaBall_nesting
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) {α β : Nat}
    (hfreq : ∃ᶠ k in atTop, BInter hd D P L.lamInf α β (L.φ k))
    (k : Nat) (hk : BInter hd D P L.lamInf α β (L.φ k))
    {x y : (X.obj (L.φ k)).M}
    (hx : seqCenter hd D P (L.φ k) α = some x)
    (hy : seqCenter hd D P (L.φ k) β = some y) :
    letI : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
    Metric.ball x (16 * L.lamInf α) ⊆
      Metric.ball y ((exponentialBallRadiusFactor hd D / 2) * L.lamInf β) := by
  let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
  have : ProperSpace (X.obj (L.φ k)).M := (P (L.φ k)).proper
  obtain ⟨x', y', hx', hy', hmeet⟩ := hk
  have hxx : x' = x := Option.some.inj (hx'.symm.trans hx)
  have hyy : y' = y := Option.some.inj (hy'.symm.trans hy)
  rw [hxx, hyy] at hmeet
  obtain ⟨w, hwx, hwy⟩ := Set.not_disjoint_iff.mp hmeet
  rw [Metric.mem_ball] at hwx hwy
  have hdxy : dist x y < 5 * L.lamInf α + 5 * L.lamInf β := by
    have htri := dist_triangle x w y
    rw [dist_comm w x] at hwx
    linarith
  have hlamBetaPos : 0 < L.lamInf β := hd.lambda_pos hD (L.rInf β)
  have hAlphaZero : L.lamInf α ≤ hd.lambda D 0 :=
    hd.lambda_antitone hD (L.rInf_mem α).1
  have hBetaZero : L.lamInf β ≤ hd.lambda D 0 :=
    hd.lambda_antitone hD (L.rInf_mem β).1
  have hclose := L.rInf_close hd P hfreq
  have hgap : L.rInf β - L.rInf α ≤ 10 * hd.lambda D 0 := by
    linarith
  have hratio :
      L.lamInf α ≤
        Real.exp (hd.C * (10 * hd.lambda D 0)) * L.lamInf β :=
    hd.lambda_exp_le hD hgap
  set E1 := Real.exp (hd.C * (10 * hd.lambda D 0)) with hE1
  set E2 := Real.exp (hd.C * (20 * hd.lambda D 0)) with hE2
  have hE1ge1 : (1 : Real) ≤ E1 := by
    rw [hE1, show (1 : Real) = Real.exp 0 from Real.exp_zero.symm]
    apply Real.exp_le_exp.mpr
    exact mul_nonneg hd.C_nonneg (by linarith [(hd.lambda_pos hD 0).le])
  have hEmul : E1 * E1 = E2 := by
    rw [hE1, hE2, ← Real.exp_add]
    congr 1
    ring
  have hE12 : E1 ≤ E2 := by
    nlinarith
  have hE2ge1 : (1 : Real) ≤ E2 := hE1ge1.trans hE12
  have hAlphaBeta : L.lamInf α ≤ E2 * L.lamInf β := by
    exact hratio.trans (mul_le_mul_of_nonneg_right hE12 hlamBetaPos.le)
  have hBetaBeta : L.lamInf β ≤ E2 * L.lamInf β := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hE2ge1 hlamBetaPos.le
  have hscalePos : 0 < E2 * L.lamInf β :=
    mul_pos (zero_lt_one.trans_le hE2ge1) hlamBetaPos
  intro z hz
  rw [Metric.mem_ball] at hz ⊢
  have htri := dist_triangle z x y
  have hdistZero :
      dist z y < 21 * L.lamInf α + 5 * L.lamInf β := by
    nlinarith
  have hdist : dist z y < 26 * (E2 * L.lamInf β) := by
    have hbound :
        21 * L.lamInf α + 5 * L.lamInf β ≤
          26 * (E2 * L.lamInf β) := by
      nlinarith
    exact hdistZero.trans_le hbound
  calc
    dist z y < 26 * (E2 * L.lamInf β) := hdist
    _ < (205 / 2 : Real) * (E2 * L.lamInf β) := by
      apply mul_lt_mul_of_pos_right
      · norm_num
      · exact hscalePos
    _ = (exponentialBallRadiusFactor hd D / 2) * L.lamInf β := by
      rw [exponentialBallRadiusFactor, ← hE2]
      ring

theorem NetLimitData.pair_exp_maps
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    (α β : Fin (pb.A r))
    (hfreq : ∃ᶠ j in atTop, BInter hd D P L.lamInf (α : Nat) (β : Nat) (L.φ j))
    (k : Nat) (hk : BInter hd D P L.lamInf (α : Nat) (β : Nat) (L.φ k))
    {x y : (X.obj (L.φ k)).M}
    (hx : seqCenter hd D P (L.φ k) (α : Nat) = some x)
    (hy : seqCenter hd D P (L.φ k) (β : Nat) = some y)
    (hrad : ExponentialBallRadiusAt (I := I) hd D P L pb r
      (exponentialBallRadiusFactor hd D) k)
    (hmetric :
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      ∀ z : E, (X.obj (L.φ k)).metric.inner x z z ≤ 2 * ‖z‖ ^ 2)
    (hhalf :
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      (1 / 2 : Real) ≤
        Geometry.Riemannian.metricCoerciveConst
          (I := I) (X.obj (L.φ k)).metric y)
    (hgp :
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      (exponentialBallRadiusFactor hd D / 2) * L.lamInf (β : Nat) <
        Geometry.Riemannian.metricCoerciveExpRadius
          (I := I) (X.obj (L.φ k)).metric y) :
    letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    letI : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    letI : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
    Set.MapsTo
      (fun z : E => Geometry.Riemannian.NormalCoordinates.expMapDiffeo
        (I := I) (X.obj (L.φ k)).metric x z)
      (Metric.ball 0 (8 * L.lamInf (α : Nat)))
      ((fun v : E => Geometry.Riemannian.Exponential.expMap
        (I := I) (X.obj (L.φ k)).metric y (show TangentSpace I y from v)) ''
          Metric.ball 0 (exponentialBallRadiusFactor hd D * L.lamInf (β : Nat))) := by
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : SigmaCompactSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).sigmaCompact
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
  have hExp :
      (1 : Real) ≤ Real.exp (hd.C * (20 * hd.lambda D 0)) := by
    rw [show (1 : Real) = Real.exp 0 from Real.exp_zero.symm]
    exact Real.exp_le_exp.mpr
      (mul_nonneg hd.C_nonneg (by nlinarith [(hd.lambda_pos hD 0).le]))
  have hfactor : (8 : Real) ≤ exponentialBallRadiusFactor hd D := by
    rw [exponentialBallRadiusFactor]
    nlinarith
  have hsourceC2 :
      8 * L.lamInf (α : Nat) ≤
        Geometry.Riemannian.expMapC2Radius
          (I := I) (X.obj (L.φ k)).metric x := by
    calc
      8 * L.lamInf (α : Nat) ≤
          exponentialBallRadiusFactor hd D * L.lamInf (α : Nat) :=
        mul_le_mul_of_nonneg_right hfactor
          (hd.lambda_pos hD (L.rInf (α : Nat))).le
      _ ≤ Geometry.Riemannian.expMapC2Radius
            (I := I) (X.obj (L.φ k)).metric x := (hrad α x hx).2
  have hsource := exp_sigma_maps (I := I) (X.obj (L.φ k))
    (P (L.φ k)).ms (P (L.φ k)).realizes x hmetric hsourceC2
  have hnest := L.sigmaBall_nesting hd hD P hfreq k hk hx hy
  have hApos : 0 < exponentialBallRadiusFactor hd D * L.lamInf (β : Nat) :=
    mul_pos (exponential_ball_radius_factor_pos hd D) (hd.lambda_pos hD (L.rInf (β : Nat)))
  have hcoercPos :
      0 < Geometry.Riemannian.metricCoerciveConst
        (I := I) (X.obj (L.φ k)).metric y :=
    Geometry.Riemannian.metricCoerciveConst_pos
      (I := I) (X.obj (L.φ k)).metric y
  have hsqrtPos :
      0 < Real.sqrt (Geometry.Riemannian.metricCoerciveConst
        (I := I) (X.obj (L.φ k)).metric y) := Real.sqrt_pos.mpr hcoercPos
  have hsqrtHalf :
      Real.sqrt (1 / 2 : Real) ≤
        Real.sqrt (Geometry.Riemannian.metricCoerciveConst
          (I := I) (X.obj (L.φ k)).metric y) := Real.sqrt_le_sqrt hhalf
  have hhalfLt : (1 / 2 : Real) < Real.sqrt (1 / 2 : Real) := by
    have hsqrtSq := Real.sq_sqrt (by norm_num : (0 : Real) ≤ 1 / 2)
    have hsqrtNonneg := Real.sqrt_nonneg (1 / 2 : Real)
    nlinarith
  have hhalfSqrt :
      (1 / 2 : Real) < Real.sqrt
        (Geometry.Riemannian.metricCoerciveConst
          (I := I) (X.obj (L.φ k)).metric y) := hhalfLt.trans_le hsqrtHalf
  have hcoord :
      ((exponentialBallRadiusFactor hd D / 2) * L.lamInf (β : Nat)) /
          Real.sqrt (Geometry.Riemannian.metricCoerciveConst
            (I := I) (X.obj (L.φ k)).metric y) <
        exponentialBallRadiusFactor hd D * L.lamInf (β : Nat) := by
    rw [div_lt_iff₀ hsqrtPos]
    calc
      (exponentialBallRadiusFactor hd D / 2) * L.lamInf (β : Nat) =
          (exponentialBallRadiusFactor hd D * L.lamInf (β : Nat)) * (1 / 2 : Real) := by ring
      _ < (exponentialBallRadiusFactor hd D * L.lamInf (β : Nat)) *
          Real.sqrt (Geometry.Riemannian.metricCoerciveConst
            (I := I) (X.obj (L.φ k)).metric y) :=
        mul_lt_mul_of_pos_left hhalfSqrt hApos
  have htarget := properBall_to_exp (I := I) (X.obj (L.φ k))
    (P (L.φ k)).ms (P (L.φ k)).realizes
    (c := y) (R := (exponentialBallRadiusFactor hd D / 2) * L.lamInf (β : Nat))
    (σ := exponentialBallRadiusFactor hd D * L.lamInf (β : Nat)) hgp hcoord
  intro z hz
  have hzC2 : ‖z‖ < Geometry.Riemannian.expMapC2Radius
      (I := I) (X.obj (L.φ k)).metric x := by
    have hz8 : ‖z‖ < 8 * L.lamInf (α : Nat) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact hz8.trans_le hsourceC2
  have hzSource := Geometry.Riemannian.mem_expMapDiffeo_source_of_norm_lt_radius
    (I := I) (X.obj (L.φ k)).metric x hzC2
  change Geometry.Riemannian.NormalCoordinates.expMapDiffeo
    (I := I) (X.obj (L.φ k)).metric x z ∈ _
  rw [Geometry.Riemannian.NormalCoordinates.expMapDiffeo_apply_eq
    (I := I) (X.obj (L.φ k)).metric x hzSource]
  exact htarget (Metric.ball_subset_closedBall (hnest (hsource hz)))

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Transition/PairGeometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Transition/Pairwise.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

def InterSlot
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    (alpha : LiveSlot L pb r) :=
  { beta : LiveSlot L pb r // ∀ᶠ k in atTop,
    BInter hd D P L.lamInf
      (alpha.1 : Nat) (beta.1 : Nat) (L.φ k) }

omit [CompleteSpace E] in
theorem inter_slot_of_binter
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    {k : Nat} (alpha : LiveSlot L pb r) {gamma : Fin (pb.A r)}
    (hgammaStable :
      (seqCenter hd D P (L.φ k) (gamma : Nat)).isSome =
        L.alive (gamma : Nat))
    (hcurrent : BInter hd D P L.lamInf
      (alpha.1 : Nat) (gamma : Nat) (L.φ k))
    (htail : ∀ᶠ j in atTop,
      BInter hd D P L.lamInf
        (alpha.1 : Nat) (gamma : Nat) (L.φ j)) :
    ∃ target : InterSlot L pb r alpha, target.1.1 = gamma := by
  obtain ⟨_x, y, _hx, hy, _hinter⟩ := hcurrent
  have hgammaLive : L.alive (gamma : Nat) = true := by
    simpa only [hy, Option.isSome_some] using hgammaStable.symm
  exact ⟨⟨⟨gamma, hgammaLive⟩, htail⟩, rfl⟩

theorem MetricCompactnessAssumptions.atom_trans_small
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real) (k : Nat)
    (hgp : ExponentialRadiusScaleAt (I := I) inp.decay inp.D P L inp.pack r k)
    (x : (X.obj (L.φ k)).M) (gamma : Fin (inp.pack.A r))
    (hGp :
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      8 * L.lamInf (gamma : Nat) ≤
      Geometry.Riemannian.expMapC2Radius
        (I := I) (X.obj (L.φ k)).metric
        (seqCenterD inp.decay P L k (gamma : Nat)))
    (z : E)
    (hne :
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      seqAtom inp.decay inp.divisor_pos P L inp.pack r k gamma
      (Geometry.Riemannian.NormalCoordinates.expMapDiffeo
        (I := I) (X.obj (L.φ k)).metric x z) ≠ 0) :
    letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    normalTransition (I := I) (X.obj (L.φ k)) x
        (seqCenterD inp.decay P L k (gamma : Nat)) z ∈
      Metric.ball 0 (6 * L.lamInf (gamma : Nat)) := by
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
  cases hc : seqCenter inp.decay inp.D P (L.φ k) (gamma : Nat) with
  | none =>
      exact False.elim (hne (by simp [seqAtom, hc]))
  | some y =>
      have hyD : seqCenterD inp.decay P L k (gamma : Nat) = y := by
        simp [seqCenterD, hc]
      rw [hyD] at hGp ⊢
      let q := Geometry.Riemannian.NormalCoordinates.expMapDiffeo
        (I := I) (X.obj (L.φ k)).metric x z
      have hqHat : q ∈ L.hatBall inp.decay inp.D P inp.pack r k gamma :=
        seqAtom_mem_hat inp.decay inp.divisor_pos P L inp.pack r k gamma hne
      have hqBall : q ∈ Metric.ball y (4 * L.lamInf (gamma : Nat)) := by
        simpa only [NetLimitData.hatBall, hc] using hqHat
      have hlam : 0 < L.lamInf (gamma : Nat) :=
        inp.decay.lambda_pos inp.divisor_pos (L.rInf (gamma : Nat))
      have hhalf : (1 / 2 : Real) ≤
          Geometry.Riemannian.metricCoerciveConst
            (I := I) (X.obj (L.φ k)).metric y :=
        inp.normalBounds.half_le_metricCoerciveConst (L.φ k) y
      have hsqrtPos : 0 < Real.sqrt
          (Geometry.Riemannian.metricCoerciveConst
            (I := I) (X.obj (L.φ k)).metric y) :=
        Real.sqrt_pos.mpr (Geometry.Riemannian.metricCoerciveConst_pos
          (I := I) (X.obj (L.φ k)).metric y)
      have hsqrtTwoThirds : (2 / 3 : Real) < Real.sqrt (1 / 2 : Real) := by
        have hs := Real.sq_sqrt (by norm_num : (0 : Real) ≤ 1 / 2)
        have hn := Real.sqrt_nonneg (1 / 2 : Real)
        nlinarith
      have hsqrt : (2 / 3 : Real) < Real.sqrt
          (Geometry.Riemannian.metricCoerciveConst
            (I := I) (X.obj (L.φ k)).metric y) :=
        hsqrtTwoThirds.trans_le (Real.sqrt_le_sqrt hhalf)
      have hcoord : 4 * L.lamInf (gamma : Nat) /
            Real.sqrt (Geometry.Riemannian.metricCoerciveConst
              (I := I) (X.obj (L.φ k)).metric y) <
          6 * L.lamInf (gamma : Nat) := by
        rw [div_lt_iff₀ hsqrtPos]
        have hfour : (4 : Real) < 6 * Real.sqrt
            (Geometry.Riemannian.metricCoerciveConst
              (I := I) (X.obj (L.φ k)).metric y) := by
          nlinarith
        calc
          4 * L.lamInf (gamma : Nat) <
              (6 * Real.sqrt (Geometry.Riemannian.metricCoerciveConst
                (I := I) (X.obj (L.φ k)).metric y)) *
                L.lamInf (gamma : Nat) :=
            mul_lt_mul_of_pos_right hfour hlam
          _ = 6 * L.lamInf (gamma : Nat) *
              Real.sqrt (Geometry.Riemannian.metricCoerciveConst
                (I := I) (X.obj (L.φ k)).metric y) := by ring
      have htarget := properBall_to_exp (I := I) (X.obj (L.φ k))
        (P (L.φ k)).ms (P (L.φ k)).realizes
        (c := y) (R := 4 * L.lamInf (gamma : Nat))
        (σ := 6 * L.lamInf (gamma : Nat)) (hgp gamma y hc) hcoord
      have hVy : Metric.ball (0 : E) (6 * L.lamInf (gamma : Nat)) ⊆
          Metric.ball 0 (Geometry.Riemannian.expMapC2Radius
            (I := I) (X.obj (L.φ k)).metric y) :=
        Metric.ball_subset_ball ((by nlinarith :
          6 * L.lamInf (gamma : Nat) ≤ 8 * L.lamInf (gamma : Nat)).trans hGp)
      have hmaps : Set.MapsTo
          (fun w => Geometry.Riemannian.NormalCoordinates.expMapDiffeo
            (I := I) (X.obj (L.φ k)).metric x w)
          ({z} : Set E)
          ((fun v : E => Geometry.Riemannian.Exponential.expMap
            (I := I) (X.obj (L.φ k)).metric y
              (show TangentSpace I y from v)) ''
            Metric.ball 0 (6 * L.lamInf (gamma : Nat))) := by
        intro w hw
        rw [Set.mem_singleton_iff] at hw
        subst w
        exact htarget (Metric.ball_subset_closedBall hqBall)
      exact normalTransition_mapsTo (I := I) (X.obj (L.φ k)) x y hVy hmaps
        (Set.mem_singleton z)

theorem MetricCompactnessAssumptions.weight_trans_small
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real) (k : Nat)
    (hgp : ExponentialRadiusScaleAt (I := I) inp.decay inp.D P L inp.pack r k)
    (beta : ∀ j : Nat, (X.obj (L.φ j)).M)
    (i0 gamma : Fin (inp.pack.A r))
    (hGp :
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      8 * L.lamInf (gamma : Nat) ≤
        Geometry.Riemannian.expMapC2Radius
          (I := I) (X.obj (L.φ k)).metric
          (seqCenterD inp.decay P L k (gamma : Nat)))
    (z : E)
    (hweight : rawWeights
      (cutRaw
        (seqAtomChart (I := I) inp.decay inp.divisor_pos P L inp.pack r beta i0 k)
        (fun target =>
          seqAtomChart (I := I) inp.decay inp.divisor_pos P L inp.pack r beta target k)
        i0) z gamma ≠ 0) :
    letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    normalTransition (I := I) (X.obj (L.φ k)) (beta k)
        (seqCenterD inp.decay P L k (gamma : Nat)) z ∈
      Metric.ball 0 (6 * L.lamInf (gamma : Nat)) := by
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  apply inp.atom_trans_small P L r k hgp (beta k) gamma hGp z
  have hnum := num_ne_of_cut_ne (num_ne_of_raw_ne hweight)
  change seqAtom inp.decay inp.divisor_pos P L inp.pack r k gamma
      (Geometry.Riemannian.NormalCoordinates.expMapDiffeo
        (I := I) (X.obj (L.φ k)).metric (beta k) z) ≠ 0 at hnum
  exact hnum

theorem MetricCompactnessAssumptions.pair_exp_maps_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (hradRatio : 2 * exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real)
    (α β : LiveSlot L inp.pack r)
    (hinter : ∀ᶠ k in atTop,
      BInter inp.decay inp.D P L.lamInf (α.1 : Nat) (β.1 : Nat) (L.φ k)) :
    ∀ᶠ k in atTop,
      let x := seqCenterD inp.decay P L k (α.1 : Nat)
      let y := seqCenterD inp.decay P L k (β.1 : Nat)
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      letI : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
      Set.MapsTo
        (fun z : E => Geometry.Riemannian.NormalCoordinates.expMapDiffeo
          (I := I) (X.obj (L.φ k)).metric x z)
        (Metric.ball 0 (8 * L.lamInf (α.1 : Nat)))
        ((fun v : E => Geometry.Riemannian.Exponential.expMap
          (I := I) (X.obj (L.φ k)).metric y
            (show TangentSpace I y from v)) ''
            Metric.ball 0
              (exponentialBallRadiusFactor inp.decay inp.D * L.lamInf (β.1 : Nat))) := by
  have hrad : ExponentialBallRadiusTail (I := I) inp.decay inp.D P L inp.pack r
      (exponentialBallRadiusFactor inp.decay inp.D) :=
    inp.normalRadius.radius_scale_tail inp.divisor_pos
      (exponential_ball_radius_factor_pos inp.decay inp.D) hradRatio
      P inp.realizes L inp.pack r
  have hgp := inp.normalRadius.half_metricCoerciveRatio_scale_tail inp.divisor_pos
    (exponential_ball_radius_factor_pos inp.decay inp.D) hradRatio
    P inp.realizes L inp.pack r
  have hα := seqCenterD_live inp.decay P L (α.1 : Nat) α.2
  have hβ := seqCenterD_live inp.decay P L (β.1 : Nat) β.2
  have hfreq : ∃ᶠ k in atTop,
      BInter inp.decay inp.D P L.lamInf
        (α.1 : Nat) (β.1 : Nat) (L.φ k) := hinter.frequently
  filter_upwards [hinter, hrad, hgp, hα, hβ] with k hk hradk hgpk hx hy
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
  have hzeroX : (0 : E) ∈ Metric.ball 0
      (inp.normalBounds.radius (L.φ k)
        (seqCenterD inp.decay P L k (α.1 : Nat))) := by
    rw [Metric.mem_ball, dist_self]
    exact inp.normalBounds.radius_pos (L.φ k)
      (seqCenterD inp.decay P L k (α.1 : Nat))
  have hmetric : ∀ z : E,
      (X.obj (L.φ k)).metric.inner
          (seqCenterD inp.decay P L k (α.1 : Nat)) z z ≤ 2 * ‖z‖ ^ 2 := by
    intro z
    rw [← normal_coord_metric_zero (I := I) (X.obj (L.φ k))
      (seqCenterD inp.decay P L k (α.1 : Nat))]
    exact (inp.normalBounds.metric_equiv (L.φ k)
      (seqCenterD inp.decay P L k (α.1 : Nat)) 0 hzeroX z).2
  have hhalf : (1 / 2 : Real) ≤
      Geometry.Riemannian.metricCoerciveConst (I := I)
        (X.obj (L.φ k)).metric
        (seqCenterD inp.decay P L k (β.1 : Nat)) :=
    inp.normalBounds.half_le_metricCoerciveConst (L.φ k)
      (seqCenterD inp.decay P L k (β.1 : Nat))
  exact L.pair_exp_maps inp.decay inp.divisor_pos P inp.pack r α.1 β.1
    hfreq k hk hx hy hradk hmetric hhalf
    (hgpk β.1 (seqCenterD inp.decay P L k (β.1 : Nat)) hy)

theorem MetricCompactnessAssumptions.pair_overlap_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (hradRatio : 2 * exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real)
    (α β : LiveSlot L inp.pack r)
    (hinter : ∀ᶠ k in atTop,
      BInter inp.decay inp.D P L.lamInf (α.1 : Nat) (β.1 : Nat) (L.φ k)) :
    ∀ᶠ k in atTop,
      let x := seqCenterD inp.decay P L k (α.1 : Nat)
      let y := seqCenterD inp.decay P L k (β.1 : Nat)
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      letI : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
      let U := Metric.ball 0 (8 * L.lamInf (α.1 : Nat))
      let Va := Metric.ball 0
        (exponentialBallRadiusFactor inp.decay inp.D * L.lamInf (β.1 : Nat))
      U ⊆ Metric.ball 0 (inp.normalBounds.radius (L.φ k) x) ∧
        Va ⊆ Metric.ball 0 (inp.normalBounds.radius (L.φ k) y) ∧
        U ⊆ Metric.ball 0
          (Geometry.Riemannian.expMapC2Radius
            (I := I) (X.obj (L.φ k)).metric x) ∧
        Va ⊆ Metric.ball 0
          (Geometry.Riemannian.expMapC2Radius
            (I := I) (X.obj (L.φ k)).metric y) ∧
        ContDiffOn Real (⊤ : ℕ∞)
          (normalTransition (I := I) (X.obj (L.φ k)) x y) U ∧
        NormalOverlapOn (I := I) (X.obj (L.φ k)) x y U ∧
        Set.MapsTo (normalTransition (I := I) (X.obj (L.φ k)) x y) U Va := by
  have hmaps := inp.pair_exp_maps_tail hradRatio P L r α β hinter
  have hrad : ExponentialBallRadiusTail (I := I) inp.decay inp.D P L inp.pack r
      (exponentialBallRadiusFactor inp.decay inp.D) :=
    inp.normalRadius.radius_scale_tail inp.divisor_pos
      (exponential_ball_radius_factor_pos inp.decay inp.D) hradRatio
      P inp.realizes L inp.pack r
  have hmetric := inp.normalRadius.metric_scale_tail inp.divisor_pos
    (exponential_ball_radius_factor_pos inp.decay inp.D) hradRatio
    P inp.realizes L inp.pack r
  have hα := seqCenterD_live inp.decay P L (α.1 : Nat) α.2
  have hβ := seqCenterD_live inp.decay P L (β.1 : Nat) β.2
  filter_upwards [hmaps, hrad, hmetric, hα, hβ]
    with k hmapsk hradk hmetrick hx hy
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
  have hExp : (1 : Real) ≤
      Real.exp (inp.decay.C * (20 * inp.decay.lambda inp.D 0)) := by
    rw [show (1 : Real) = Real.exp 0 from Real.exp_zero.symm]
    exact Real.exp_le_exp.mpr
      (mul_nonneg inp.decay.C_nonneg
        (by nlinarith [(inp.decay.lambda_pos inp.divisor_pos 0).le]))
  have hfactor : (8 : Real) ≤ exponentialBallRadiusFactor inp.decay inp.D := by
    rw [exponentialBallRadiusFactor]
    nlinarith
  have hUmetric : Metric.ball (0 : E) (8 * L.lamInf (α.1 : Nat)) ⊆
      Metric.ball 0 (inp.normalBounds.radius (L.φ k)
        (seqCenterD inp.decay P L k (α.1 : Nat))) :=
    Metric.ball_subset_ball <| (mul_le_mul_of_nonneg_right hfactor
      (inp.decay.lambda_pos inp.divisor_pos (L.rInf (α.1 : Nat))).le).trans
        (hmetrick α.1 (seqCenterD inp.decay P L k (α.1 : Nat)) hx)
  have hVmetric : Metric.ball (0 : E)
        (exponentialBallRadiusFactor inp.decay inp.D * L.lamInf (β.1 : Nat)) ⊆
      Metric.ball 0 (inp.normalBounds.radius (L.φ k)
        (seqCenterD inp.decay P L k (β.1 : Nat))) :=
    Metric.ball_subset_ball <|
      hmetrick β.1 (seqCenterD inp.decay P L k (β.1 : Nat)) hy
  have hUx : Metric.ball (0 : E) (8 * L.lamInf (α.1 : Nat)) ⊆
      Metric.ball 0 (Geometry.Riemannian.expMapC2Radius
        (I := I) (X.obj (L.φ k)).metric
          (seqCenterD inp.decay P L k (α.1 : Nat))) := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    exact hz.trans_le <| (mul_le_mul_of_nonneg_right hfactor
      (inp.decay.lambda_pos inp.divisor_pos (L.rInf (α.1 : Nat))).le).trans
        (hradk α.1 (seqCenterD inp.decay P L k (α.1 : Nat)) hx).2
  have hVy : Metric.ball (0 : E)
        (exponentialBallRadiusFactor inp.decay inp.D * L.lamInf (β.1 : Nat)) ⊆
      Metric.ball 0 (Geometry.Riemannian.expMapC2Radius
        (I := I) (X.obj (L.φ k)).metric
          (seqCenterD inp.decay P L k (β.1 : Nat))) := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    exact hz.trans_le
      (hradk β.1 (seqCenterD inp.decay P L k (β.1 : Nat)) hy).2
  have hsmooth := normalTransition_contDiffOn (I := I) (X.obj (L.φ k))
    (seqCenterD inp.decay P L k (α.1 : Nat))
    (seqCenterD inp.decay P L k (β.1 : Nat)) hUx
    (hmapsk.mono_right (Set.image_mono hVy))
  exact ⟨hUmetric, hVmetric, hUx, hVy, hsmooth,
    normalOverlap_of_map (I := I) (X.obj (L.φ k))
      (seqCenterD inp.decay P L k (α.1 : Nat))
      (seqCenterD inp.decay P L k (β.1 : Nat)) hUx hVy hmapsk,
    normalTransition_mapsTo (I := I) (X.obj (L.φ k))
      (seqCenterD inp.decay P L k (α.1 : Nat))
      (seqCenterD inp.decay P L k (β.1 : Nat)) hVy hmapsk⟩

theorem MetricCompactnessAssumptions.exists_pair_trans
    (inp : MetricCompactnessAssumptions (I := I) X)
    (hradRatio : 2 * exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real)
    {ι : Type*} [Finite ι]
    (α β : ι → LiveSlot L inp.pack r)
    (hinter : ∀ i, ∀ᶠ k in atTop,
      BInter inp.decay inp.D P L.lamInf
        ((α i).1 : Nat) ((β i).1 : Nat) (L.φ k)) :
    let x : ι → ∀ k : Nat, (X.obj (L.φ k)).M :=
      fun i k => seqCenterD inp.decay P L k ((α i).1 : Nat)
    let y : ι → ∀ k : Nat, (X.obj (L.φ k)).M :=
      fun i k => seqCenterD inp.decay P L k ((β i).1 : Nat)
    let U : ι → Set E := fun i =>
      Metric.ball 0 (8 * L.lamInf ((α i).1 : Nat))
    let V : ι → Set E := fun i =>
      Metric.ball 0 (8 * L.lamInf ((β i).1 : Nat))
    ∃ phi : Nat → Nat, StrictMono phi ∧
      ∃ Jinf : ι → E → E, ∃ Jbarinf : ι → E → E,
        ∀ i,
          ContDiffOn Real (⊤ : ℕ∞) (Jinf i) (U i) ∧
          ContDiffOn Real (⊤ : ℕ∞) (Jbarinf i) (V i) ∧
          ContinuousOn (Jinf i) (U i) ∧
          ContinuousOn (Jbarinf i) (V i) ∧
          MapCInfConvergenceOnCompacts (U i)
            (fun k => normalTransition (I := I) (X.obj (L.φ (phi k)))
              (x i (phi k)) (y i (phi k))) (Jinf i) ∧
          MapCInfConvergenceOnCompacts (V i)
            (fun k => normalTransition (I := I) (X.obj (L.φ (phi k)))
              (y i (phi k)) (x i (phi k))) (Jbarinf i) ∧
          (∀ z, z ∈ U i → Jinf i z ∈ V i → Jbarinf i (Jinf i z) = z) ∧
          (∀ w, w ∈ V i → Jbarinf i w ∈ U i → Jinf i (Jbarinf i w) = w) := by
  classical
  dsimp only
  refine existsTransTail (I := I) (X := X.subseq L.φ)
    (NormalCoordMetricBounds.subseq (I := I) inp.normalBounds L.φ)
    (fun i k => seqCenterD inp.decay P L k ((α i).1 : Nat))
    (fun i k => seqCenterD inp.decay P L k ((β i).1 : Nat))
    (fun i => Metric.ball 0 (8 * L.lamInf ((α i).1 : Nat)))
    (fun i => Metric.ball 0 (8 * L.lamInf ((β i).1 : Nat)))
    (fun i => Metric.ball 0
      (exponentialBallRadiusFactor inp.decay inp.D * L.lamInf ((α i).1 : Nat)))
    (fun i => Metric.ball 0
      (exponentialBallRadiusFactor inp.decay inp.D * L.lamInf ((β i).1 : Nat)))
    (fun _ => Metric.isOpen_ball) (fun _ => Metric.isOpen_ball)
    (fun _ => Metric.isOpen_ball) (fun _ => Metric.isOpen_ball) ?_ ?_ ?_
  · intro i
    refine ⟨max (exponentialBallRadiusFactor inp.decay inp.D *
      L.lamInf ((α i).1 : Nat)) 0, ?_⟩
    intro z hz
    exact (le_of_lt (mem_ball_zero_iff.mp hz)).trans (le_max_left _ _)
  · intro i
    refine ⟨max (exponentialBallRadiusFactor inp.decay inp.D *
      L.lamInf ((β i).1 : Nat)) 0, ?_⟩
    intro z hz
    exact (le_of_lt (mem_ball_zero_iff.mp hz)).trans (le_max_left _ _)
  · intro i
    have hinterRev : ∀ᶠ k in atTop,
        BInter inp.decay inp.D P L.lamInf
          ((β i).1 : Nat) ((α i).1 : Nat) (L.φ k) :=
      (hinter i).mono fun _ hk =>
        BInter.symm inp.decay inp.D P L.lamInf hk
    have hforward := inp.pair_overlap_tail hradRatio P L r
      (α i) (β i) (hinter i)
    have hreverse := inp.pair_overlap_tail hradRatio P L r
      (β i) (α i) hinterRev
    filter_upwards [hforward, hreverse] with k hf hr
    exact
      { Umetric := hf.1
        Vmetric := hr.1
        Uametric := hr.2.1
        Vametric := hf.2.1
        Uexp := hf.2.2.1
        Vexp := hr.2.2.1
        Uaexp := hr.2.2.2.1
        Vaexp := hf.2.2.2.1
        J := hf.2.2.2.2.1
        Jbar := hr.2.2.2.2.1
        ovlJ := hf.2.2.2.2.2.1
        ovlJbar := hr.2.2.2.2.2.1
        mapJ := hf.2.2.2.2.2.2
        mapJbar := hr.2.2.2.2.2.2
        left := fun _ hz => (hf.2.2.2.2.2.1).cancel hz
        right := fun _ hw => (hr.2.2.2.2.2.1).cancel hw }

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Transition/Pairwise.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Source/Cover.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Filter Set Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential

universe u uE uH

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

noncomputable local instance sourceCoverModelModelDualNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance sourceCoverModelModelDualNormedSpace :
    NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance sourceCoverModelModelBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance sourceCoverModelModelBilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

theorem liveMetric0_close
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real)
    {psi : Nat → Nat}
    {gInf : E → (LiveSlot L inp.pack r → (E →L[Real] E →L[Real] Real))}
    (hconv : MapCInfConvergenceOnCompacts Set.univ
      (fun k _ alpha => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0)
      gInf) :
    ∀ᶠ k in atTop, ∀ alpha : LiveSlot L inp.pack r, ∀ v : E,
      |normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 v v -
        gInf 0 alpha v v| ≤ (1 / 10 : Real) * ‖v‖ ^ 2 := by
  have htend := tendsto_of_cInf hconv (Set.mem_univ (0 : E))
  have hcoord : ∀ alpha : LiveSlot L inp.pack r,
      Tendsto
        (fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0)
        atTop (𝓝 (gInf 0 alpha)) :=
    tendsto_pi_nhds.mp htend
  have hall : ∀ᶠ k in atTop, ∀ alpha : LiveSlot L inp.pack r,
      dist
        (normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0)
        (gInf 0 alpha) < (1 / 10 : Real) :=
    Filter.eventually_all.mpr fun alpha =>
      (hcoord alpha).eventually <|
        Metric.ball_mem_nhds (gInf 0 alpha) (by norm_num : (0 : Real) < 1 / 10)
  filter_upwards [hall] with k hk
  intro alpha v
  have halpha :
      ‖normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 -
        gInf 0 alpha‖ ≤ (1 / 10 : Real) := by
    have hdist := (hk alpha).le
    let inst : SeminormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
      inferInstance
    have hnorm_eq (B : E →L[Real] E →L[Real] Real) :
        @norm (E →L[Real] E →L[Real] Real) inst.toNorm B = ‖B‖ := by
      rfl
    rw [@dist_eq_norm _ inst, hnorm_eq] at hdist
    exact hdist
  rw [show normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
      (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 v v -
        gInf 0 alpha v v =
      (normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 -
          gInf 0 alpha) v v by
    simp only [sub_apply]]
  rw [← Real.norm_eq_abs]
  calc
    ‖(normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 -
        gInf 0 alpha) v v‖ ≤
        ‖normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
            (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 -
          gInf 0 alpha‖ * ‖v‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm₂ _ v v
    _ ≤ (1 / 10 : Real) * ‖v‖ * ‖v‖ := by gcongr
    _ = (1 / 10 : Real) * ‖v‖ ^ 2 := by ring

theorem liveMetric0_symm
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real)
    {psi : Nat → Nat}
    {gInf : E → (LiveSlot L inp.pack r → (E →L[Real] E →L[Real] Real))}
    (hconv : MapCInfConvergenceOnCompacts Set.univ
      (fun k _ alpha => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0)
      gInf) :
    ∀ alpha : LiveSlot L inp.pack r, ∀ v w : E,
      gInf 0 alpha v w = gInf 0 alpha w v := by
  intro alpha v w
  have htendAll := tendsto_of_cInf hconv (Set.mem_univ (0 : E))
  have htend := (tendsto_pi_nhds.mp htendAll) alpha
  have heval (a b : E) : Continuous
      (fun B : E →L[Real] E →L[Real] Real => B a b) := by
    fun_prop
  have hvw := (heval v w).tendsto (gInf 0 alpha) |>.comp htend
  have hwv := (heval w v).tendsto (gInf 0 alpha) |>.comp htend
  have hstage :
      (fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 v w) =
      fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 w v := by
    funext k
    let Y := X.obj (L.φ (psi k))
    let : TopologicalSpace Y.M := Y.topology
    let : ChartedSpace H Y.M := Y.charted
    let : IsManifold I ∞ Y.M := Y.smooth
    let : T2Space Y.M := Y.t2
    let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    rw [normal_coord_metric_apply (I := I), normal_coord_metric_apply (I := I)]
    exact Y.metric.symm _ _ _
  have hvw' : Filter.Tendsto
      (fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 v w)
      Filter.atTop (nhds (gInf 0 alpha v w)) := by
    change Filter.Tendsto
      (fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 v w)
      Filter.atTop (nhds (gInf 0 alpha v w)) at hvw
    exact hvw
  have hwv' : Filter.Tendsto
      (fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 w v)
      Filter.atTop (nhds (gInf 0 alpha w v)) := by
    change Filter.Tendsto
      (fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 w v)
      Filter.atTop (nhds (gInf 0 alpha w v)) at hwv
    exact hwv
  rw [hstage] at hvw'
  exact tendsto_nhds_unique hvw' hwv'

theorem MetricCompactnessAssumptions.exists_live_cores
    (inp : MetricCompactnessAssumptions (I := I) X)
    (h8 : (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D)
    (hradRatio : 2 * exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real) :
    ∃ (psi : Nat → Nat) (_hpsi : StrictMono psi)
        (gInf : E →
          LiveSlot L inp.pack r → (E →L[Real] E →L[Real] Real))
        (U C0 C1 : LiveSlot L inp.pack r → Set E),
      ContDiffOn Real (∞ : WithTop ℕ∞) gInf Set.univ ∧
      MapCInfConvergenceOnCompacts Set.univ
        (fun k _ alpha => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0)
        gInf ∧
      (∀ alpha, IsOpen (U alpha)) ∧
      (∀ alpha, U alpha ⊆
        Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat))) ∧
      (∀ alpha, IsCompact (C0 alpha)) ∧
      (∀ alpha, IsCompact (C1 alpha)) ∧
      (∀ alpha, C0 alpha ⊆ interior (C1 alpha)) ∧
      (∀ alpha, C1 alpha ⊆ U alpha) ∧
      (∀ alpha, Convex Real (C0 alpha)) ∧
      (∀ alpha, (0 : E) ∈ C0 alpha) ∧
      ∃ eta : LiveSlot L inp.pack r → Real,
      (∀ alpha, 0 < eta alpha) ∧
      ∀ᶠ k in atTop,
        let Y := X.obj (L.φ (psi k))
        letI : TopologicalSpace Y.M := Y.topology
        letI : ChartedSpace H Y.M := Y.charted
        letI : IsManifold I ∞ Y.M := Y.smooth
        letI : T2Space Y.M := Y.t2
        letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
        letI : MetricSpace Y.M := (P (L.φ (psi k))).ms
        (∀ alpha : LiveSlot L inp.pack r,
          U alpha ⊆ Metric.ball 0
              (inp.normalBounds.radius (L.φ (psi k))
                (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat))) ∧
          U alpha ⊆ Metric.ball 0
              (expMapC2Radius (I := I) (X.obj (L.φ (psi k))).metric
                (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat))) ∧
          Set.MapsTo
            (fun z => expMapDiffeo (I := I) (X.obj (L.φ (psi k))).metric
              (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) z)
            (U alpha)
            (L.hatBall inp.decay inp.D P inp.pack r (psi k) alpha.1 ∩
              ⋃ gamma : Fin (inp.pack.A r),
                L.innerBall inp.decay inp.D P inp.pack r (psi k) gamma)) ∧
        L.hatSourceBall inp.decay P r (psi k) ⊆
          ⋃ alpha : LiveSlot L inp.pack r,
            (fun z => expMapDiffeo (I := I) (X.obj (L.φ (psi k))).metric
              (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) z) ''
                interior (C0 alpha) ∧
        ∀ y ∈ L.hatSourceBall inp.decay P r (psi k),
          ∃ (alpha : LiveSlot L inp.pack r) (z : E),
            expMapDiffeo (I := I) (X.obj (L.φ (psi k))).metric
                (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) z = y ∧
              Metric.closedBall z (eta alpha) ⊆ interior (C0 alpha) := by
  classical
  obtain ⟨psi, gInf, hpsi, hginf, hconv⟩ :=
    existsLiveMetric0 (I := I) inp.normalBounds P L inp.pack r
  let U : LiveSlot L inp.pack r → Set E := fun alpha =>
    {v | gInf 0 alpha v v < ((5 / 2 : Real) * L.lamInf (alpha.1 : Nat)) ^ 2}
  let C0 : LiveSlot L inp.pack r → Set E := fun alpha =>
    {v | gInf 0 alpha v v ≤
      (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2}
  let C1 : LiveSlot L inp.pack r → Set E := fun alpha =>
    {v | gInf 0 alpha v v ≤
      (99 / 16 : Real) * L.lamInf (alpha.1 : Nat) ^ 2}
  let Cdeep : LiveSlot L inp.pack r → Set E := fun alpha =>
    {v | gInf 0 alpha v v ≤
      (243 / 40 : Real) * L.lamInf (alpha.1 : Nat) ^ 2}
  have hequiv := liveMetric0_equiv (I := I) inp.normalBounds P L inp.pack r hconv
  have hsymm := liveMetric0_symm (I := I) inp P L r hconv
  have hclose := liveMetric0_close (I := I) inp P L r hconv
  have hscaled := hpsi.tendsto_atTop.eventually
    (L.scaled_cover inp.decay inp.divisor_pos P inp.realizes inp.pack r (9 / 4 : Real) (by norm_num))
  have halive : ∀ᶠ k in atTop, ∀ gamma ∈ Finset.range (inp.pack.A r),
      (seqCenter inp.decay inp.D P (L.φ (psi k)) gamma).isSome = L.alive gamma :=
    hpsi.tendsto_atTop.eventually <|
      (Filter.eventually_all_finset _).mpr fun gamma _ => L.alive_eventually gamma
  obtain ⟨hgp, hrad⟩ := inp.exponential_scale_tails h8 hradRatio P L r
  have hgpPsi := hpsi.tendsto_atTop.eventually hgp
  have hradPsi := hpsi.tendsto_atTop.eventually hrad
  have hmetric := inp.normalRadius.metric_scale_tail inp.divisor_pos
    (exponential_ball_radius_factor_pos inp.decay inp.D) hradRatio
    P inp.realizes L inp.pack r
  have hmetricPsi := hpsi.tendsto_atTop.eventually hmetric
  have hcenters : ∀ᶠ k in atTop, ∀ alpha : LiveSlot L inp.pack r,
      seqCenter inp.decay inp.D P (L.φ (psi k)) (alpha.1 : Nat) =
        some (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) :=
    Filter.eventually_all.mpr fun alpha =>
      hpsi.tendsto_atTop.eventually
        (seqCenterD_live inp.decay P L (alpha.1 : Nat) alpha.2)
  have hfactor : (8 : Real) ≤ exponentialBallRadiusFactor inp.decay inp.D := by
    have hExp : (1 : Real) ≤
        Real.exp (inp.decay.C * (20 * inp.decay.lambda inp.D 0)) := by
      rw [show (1 : Real) = Real.exp 0 from Real.exp_zero.symm]
      exact Real.exp_le_exp.mpr
        (mul_nonneg inp.decay.C_nonneg
          (by nlinarith [(inp.decay.lambda_pos inp.divisor_pos 0).le]))
    rw [exponentialBallRadiusFactor]
    nlinarith
  have hopen : ∀ alpha, IsOpen (U alpha) := by
    intro alpha
    have hquad : Continuous (fun v : E => gInf 0 alpha v v) :=
      (gInf 0 alpha).continuous.clm_apply continuous_id
    exact isOpen_lt hquad continuous_const
  have hU8 : ∀ alpha, U alpha ⊆
      Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat)) := by
    intro alpha v hv
    have hlambda : 0 < L.lamInf (alpha.1 : Nat) :=
      inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))
    have hlower := (hequiv alpha v).1
    have hvlt : gInf 0 alpha v v <
        ((5 / 2 : Real) * L.lamInf (alpha.1 : Nat)) ^ 2 := hv
    rw [Metric.mem_ball, dist_zero_right]
    by_contra hnot
    have hge : 8 * L.lamInf (alpha.1 : Nat) ≤ ‖v‖ := le_of_not_gt hnot
    nlinarith [sq_nonneg (‖v‖ - 8 * L.lamInf (alpha.1 : Nat))]
  have hC01 : ∀ alpha, C0 alpha ⊆ interior (C1 alpha) := by
    intro alpha
    have hquad : Continuous (fun v : E => gInf 0 alpha v v) :=
      (gInf 0 alpha).continuous.clm_apply continuous_id
    have hopen1 : IsOpen {v : E | gInf 0 alpha v v <
        (99 / 16 : Real) * L.lamInf (alpha.1 : Nat) ^ 2} :=
      isOpen_lt hquad continuous_const
    have hstrictSub : {v : E | gInf 0 alpha v v <
        (99 / 16 : Real) * L.lamInf (alpha.1 : Nat) ^ 2} ⊆ C1 alpha := by
      intro v hv
      change gInf 0 alpha v v <
        (99 / 16 : Real) * L.lamInf (alpha.1 : Nat) ^ 2 at hv
      exact hv.le
    intro v hv
    apply (interior_maximal hstrictSub hopen1)
    change gInf 0 alpha v v <
      (99 / 16 : Real) * L.lamInf (alpha.1 : Nat) ^ 2
    change gInf 0 alpha v v ≤
      (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2 at hv
    have hlambda : 0 < L.lamInf (alpha.1 : Nat) :=
      inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))
    nlinarith [sq_pos_of_pos hlambda]
  have hC1U : ∀ alpha, C1 alpha ⊆ U alpha := by
    intro alpha v hv
    change gInf 0 alpha v v <
      ((5 / 2 : Real) * L.lamInf (alpha.1 : Nat)) ^ 2
    change gInf 0 alpha v v ≤
      (99 / 16 : Real) * L.lamInf (alpha.1 : Nat) ^ 2 at hv
    have hlambda : 0 < L.lamInf (alpha.1 : Nat) :=
      inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))
    nlinarith [sq_pos_of_pos hlambda]
  have hC0compact : ∀ alpha, IsCompact (C0 alpha) := by
    intro alpha
    have hquad : Continuous (fun v : E => gInf 0 alpha v v) :=
      (gInf 0 alpha).continuous.clm_apply continuous_id
    have hclosed : IsClosed (C0 alpha) := by
      exact isClosed_le hquad continuous_const
    have hbounded : Bornology.IsBounded (C0 alpha) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨8 * L.lamInf (alpha.1 : Nat), fun v hv => ?_⟩
      have hvU : v ∈ U alpha :=
        hC1U alpha (interior_subset (hC01 alpha hv))
      have hvlt : ‖v‖ < 8 * L.lamInf (alpha.1 : Nat) := by
        simpa only [Metric.mem_ball, dist_zero_right] using hU8 alpha hvU
      exact hvlt.le
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded
  have hC1compact : ∀ alpha, IsCompact (C1 alpha) := by
    intro alpha
    have hquad : Continuous (fun v : E => gInf 0 alpha v v) :=
      (gInf 0 alpha).continuous.clm_apply continuous_id
    have hclosed : IsClosed (C1 alpha) := by
      exact isClosed_le hquad continuous_const
    have hbounded : Bornology.IsBounded (C1 alpha) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨8 * L.lamInf (alpha.1 : Nat), fun v hv => ?_⟩
      have hvlt : ‖v‖ < 8 * L.lamInf (alpha.1 : Nat) := by
        simpa only [Metric.mem_ball, dist_zero_right] using
          hU8 alpha (hC1U alpha hv)
      exact hvlt.le
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded
  have hC0convex : ∀ alpha, Convex Real (C0 alpha) := by
    intro alpha
    rw [convex_iff_add_mem]
    intro x hx y hy a b ha hb hab
    change gInf 0 alpha x x ≤
      (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2 at hx
    change gInf 0 alpha y y ≤
      (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2 at hy
    change gInf 0 alpha (a • x + b • y) (a • x + b • y) ≤
      (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2
    have hdiff : 0 ≤ gInf 0 alpha (x - y) (x - y) :=
      (mul_nonneg (by norm_num) (sq_nonneg ‖x - y‖)).trans
        (hequiv alpha (x - y)).1
    calc
      gInf 0 alpha (a • x + b • y) (a • x + b • y) =
          a * gInf 0 alpha x x + b * gInf 0 alpha y y -
            a * b * gInf 0 alpha (x - y) (x - y) := by
        simp only [map_add, map_smul, map_sub,
          add_apply, sub_apply,
          smul_apply, smul_eq_mul]
        rw [hsymm alpha y x]
        have hb_eq : b = 1 - a := by linarith
        rw [hb_eq]
        ring
      _ ≤ a * gInf 0 alpha x x + b * gInf 0 alpha y y :=
        sub_le_self _ (mul_nonneg (mul_nonneg ha hb) hdiff)
      _ ≤ a * ((49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2) +
          b * ((49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2 := by
        rw [← add_mul, hab, one_mul]
  have hC0zero : ∀ alpha, (0 : E) ∈ C0 alpha := by
    intro alpha
    change gInf 0 alpha 0 0 ≤
      (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2
    simp only [map_zero]
    positivity
  have hdeepC0 : ∀ alpha, Cdeep alpha ⊆ interior (C0 alpha) := by
    intro alpha
    have hquad : Continuous (fun v : E => gInf 0 alpha v v) :=
      (gInf 0 alpha).continuous.clm_apply continuous_id
    have hopen0 : IsOpen {v : E | gInf 0 alpha v v <
        (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2} :=
      isOpen_lt hquad continuous_const
    have hstrictSub : {v : E | gInf 0 alpha v v <
        (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2} ⊆ C0 alpha := by
      intro v hv
      change gInf 0 alpha v v <
        (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2 at hv
      exact hv.le
    intro v hv
    apply interior_maximal hstrictSub hopen0
    change gInf 0 alpha v v ≤
      (243 / 40 : Real) * L.lamInf (alpha.1 : Nat) ^ 2 at hv
    have hlambda : 0 < L.lamInf (alpha.1 : Nat) :=
      inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))
    exact hv.trans_lt <| mul_lt_mul_of_pos_right (by norm_num : (243 / 40 : Real) < 49 / 8)
      (sq_pos_of_pos hlambda)
  have hdeepCompact : ∀ alpha, IsCompact (Cdeep alpha) := by
    intro alpha
    have hquad : Continuous (fun v : E => gInf 0 alpha v v) :=
      (gInf 0 alpha).continuous.clm_apply continuous_id
    have hclosed : IsClosed (Cdeep alpha) := isClosed_le hquad continuous_const
    exact (hC0compact alpha).of_isClosed_subset hclosed
      ((hdeepC0 alpha).trans interior_subset)
  choose eta heta_pos heta_sub using fun alpha =>
    (hdeepCompact alpha).exists_cthickening_subset_open
      isOpen_interior (hdeepC0 alpha)
  refine ⟨psi, hpsi, gInf, U, C0, C1, hginf, hconv, hopen, hU8,
    hC0compact, hC1compact, hC01, hC1U, hC0convex, hC0zero,
    eta, heta_pos, ?_⟩
  filter_upwards [hclose, hscaled, halive, hgpPsi, hradPsi, hmetricPsi, hcenters]
    with k hclosek hscaledk halivek hgpk hradk hmetrick hcentersk
  let Y := X.obj (L.φ (psi k))
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := (P (L.φ (psi k))).ms
  constructor
  · intro alpha
    have hcenterk : seqCenter inp.decay inp.D P (L.φ (psi k)) (alpha.1 : Nat) =
        some (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) :=
      hcentersk alpha
    have hUfac : U alpha ⊆
        Metric.ball 0
          (exponentialBallRadiusFactor inp.decay inp.D * L.lamInf (alpha.1 : Nat)) :=
      (hU8 alpha).trans <| Metric.ball_subset_ball <|
        mul_le_mul_of_nonneg_right hfactor
          (inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))).le
    refine ⟨hUfac.trans (Metric.ball_subset_ball
      (hmetrick alpha.1 _ hcenterk)),
      hUfac.trans (Metric.ball_subset_ball (hradk alpha.1 _ hcenterk).2), ?_⟩
    intro v hv
    let c : Y.M := seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)
    have hlambda : 0 < L.lamInf (alpha.1 : Nat) :=
      inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))
    have hlower := (hequiv alpha v).1
    have hvlt : gInf 0 alpha v v <
        ((5 / 2 : Real) * L.lamInf (alpha.1 : Nat)) ^ 2 := hv
    have herr := hclosek alpha v
    have hstage : normalCoordMetric (I := I) Y c 0 v v <
        (3 * L.lamInf (alpha.1 : Nat)) ^ 2 := by
      rw [abs_le] at herr
      nlinarith
    rw [normal_coord_metric_zero] at hstage
    have hzero : (0 : E) ∈ Metric.ball 0
        (inp.normalBounds.radius (L.φ (psi k)) c) := by
      rw [Metric.mem_ball, dist_self]
      exact inp.normalBounds.radius_pos (L.φ (psi k)) c
    have hstageLower :=
      (inp.normalBounds.metric_equiv (L.φ (psi k)) c 0 hzero v).1
    rw [normal_coord_metric_zero (I := I) Y c] at hstageLower
    have hstageNonneg : 0 ≤ Y.metric.inner c v v :=
      (mul_nonneg (by norm_num) (sq_nonneg ‖v‖)).trans hstageLower
    have hsqrt : Real.sqrt (Y.metric.inner c v v) <
        3 * L.lamInf (alpha.1 : Nat) := by
      have hs := Real.sqrt_lt_sqrt hstageNonneg hstage
      rw [Real.sqrt_sq (mul_nonneg (by norm_num) hlambda.le)] at hs
      exact hs
    have hsmall : Real.sqrt (Y.metric.inner c v v) <
        metricCoerciveExpRadius (I := I) Y.metric c :=
      hsqrt.trans <| (by
        have := hgpk alpha.1 c hcenterk
        nlinarith)
    have hvnorm : ‖v‖ <
        expMapC2Radius (I := I) Y.metric c :=
      norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := I) Y.metric c hsmall
    have hvsrc : v ∈ (expMapDiffeo (I := I) Y.metric c).source :=
      mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric c hvnorm
    have hdist := properExpDist (I := I) Y (P (L.φ (psi k))) c hsmall
    have hexp : expMapDiffeo (I := I) Y.metric c v =
        expMap (I := I) Y.metric c (show TangentSpace I c from v) :=
      expMapDiffeo_apply_eq (I := I) Y.metric c hvsrc
    have hinner : expMapDiffeo (I := I) Y.metric c v ∈
        L.innerBall inp.decay inp.D P inp.pack r (psi k) alpha.1 := by
      simp only [NetLimitData.innerBall, hcenterk]
      change dist (expMapDiffeo (I := I) Y.metric c v) c <
        3 * L.lamInf (alpha.1 : Nat)
      rw [hexp, dist_comm, hdist]
      exact hsqrt
    exact ⟨L.innerBall_subset_hat inp.decay inp.divisor_pos P inp.pack r (psi k) alpha.1 hinner,
      mem_iUnion.mpr ⟨alpha.1, hinner⟩⟩
  · have hselect : ∀ y ∈ L.hatSourceBall inp.decay P r (psi k),
        ∃ (alpha : LiveSlot L inp.pack r) (v : E),
          v ∈ Cdeep alpha ∧
            expMapDiffeo (I := I) Y.metric
              (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) v = y := by
      intro y hy
      have hydist : dist y Y.basepoint ≤ r := by
        simpa only [NetLimitData.hatSourceBall, Metric.mem_closedBall] using hy
      obtain ⟨gamma, hgamma, c, hcenter, hyc⟩ := hscaledk y hydist
      have haliveGamma : L.alive gamma = true := by
        have hsome : (seqCenter inp.decay inp.D P (L.φ (psi k)) gamma).isSome = true := by
          simp only [hcenter, Option.isSome_some]
        exact (halivek gamma (Finset.mem_range.mpr hgamma)).symm.trans hsome
      let alpha : LiveSlot L inp.pack r := ⟨⟨gamma, hgamma⟩, haliveGamma⟩
      have hcD : seqCenterD inp.decay P L (psi k) gamma = c := by
        have := seqCenterD_some inp.decay P L (psi k) gamma
          (by simp only [hcenter, Option.isSome_some])
        rw [hcenter] at this
        exact Option.some.inj this.symm
      have hgpC := hgpk ⟨gamma, hgamma⟩ c hcenter
      have hlambda : 0 < L.lamInf gamma :=
        inp.decay.lambda_pos inp.divisor_pos (L.rInf gamma)
      have hyball : y ∈ Metric.ball c (4 * L.lamInf gamma) := by
        rw [Metric.mem_ball]
        exact hyc.trans <|
          mul_lt_mul_of_pos_right (by norm_num : (9 / 4 : Real) < 4) hlambda
      obtain ⟨w, hwtgt, _hwdom, hwlen, hyexp⟩ :=
        properBallNormal (I := I) Y (P (L.φ (psi k))) hgpC hyball
      have hwsrc : w ∈ (expMapDiffeo (I := I) Y.metric c).source := by
        simpa only [normalChartAt_target_eq] using hwtgt
      have herr := hclosek alpha w
      rw [hcD, normal_coord_metric_zero (I := I) Y c] at herr
      rw [abs_le] at herr
      have hzero : (0 : E) ∈ Metric.ball 0
          (inp.normalBounds.radius (L.φ (psi k)) c) := by
        rw [Metric.mem_ball, dist_self]
        exact inp.normalBounds.radius_pos (L.φ (psi k)) c
      have hlowerMetric :=
        (inp.normalBounds.metric_equiv (L.φ (psi k)) c 0 hzero w).1
      rw [normal_coord_metric_zero (I := I) Y c] at hlowerMetric
      have hmetricNonneg : 0 ≤ Y.metric.inner c w w :=
        (mul_nonneg (by norm_num) (sq_nonneg ‖w‖)).trans hlowerMetric
      have hmetricSq : Y.metric.inner c w w = dist c y ^ 2 := by
        have hsquare := congrArg (fun t : Real => t ^ 2) hwlen
        change Real.sqrt (Y.metric.inner c w w) ^ 2 = dist c y ^ 2 at hsquare
        rw [Real.sq_sqrt hmetricNonneg] at hsquare
        exact hsquare
      have hdistLt : dist c y < (9 / 4 : Real) * L.lamInf gamma := by
        simpa only [dist_comm] using hyc
      have hdistSq : dist c y ^ 2 <
          ((9 / 4 : Real) * L.lamInf gamma) ^ 2 :=
        (sq_lt_sq₀ dist_nonneg
          (mul_nonneg (by norm_num) hlambda.le)).2 hdistLt
      have hvdeep : w ∈ Cdeep alpha := by
        have hnormSqLe : ‖w‖ ^ 2 ≤ 2 * dist c y ^ 2 := by
          have hnormMetricRaw :
              (2 : Real) * ((1 / 2 : Real) * ‖w‖ ^ 2) ≤
                (2 : Real) * Y.metric.inner c w w :=
            mul_le_mul_of_nonneg_left (a := (2 : Real)) hlowerMetric
              (show 0 ≤ (2 : Real) by norm_num)
          have hnormMetric : ‖w‖ ^ 2 ≤ 2 * Y.metric.inner c w w := by
            convert hnormMetricRaw using 1; ring
          calc
            ‖w‖ ^ 2 ≤ 2 * Y.metric.inner c w w := hnormMetric
            _ = 2 * dist c y ^ 2 :=
              congrArg (fun t : Real => 2 * t) hmetricSq
        have hgInfLe : gInf 0 alpha w w ≤
            dist c y ^ 2 + (1 / 10 : Real) * ‖w‖ ^ 2 := by
          calc
            gInf 0 alpha w w ≤
                Y.metric.inner c w w + (1 / 10 : Real) * ‖w‖ ^ 2 := by
              exact (neg_le_sub_iff_le_add).mp herr.1
            _ = dist c y ^ 2 + (1 / 10 : Real) * ‖w‖ ^ 2 :=
              congrArg (fun t : Real => t + (1 / 10 : Real) * ‖w‖ ^ 2)
                hmetricSq
        have hqInfLe : gInf 0 alpha w w ≤
            (6 / 5 : Real) * dist c y ^ 2 := by
          nlinarith [hgInfLe, hnormSqLe]
        have hscale0 : (6 / 5 : Real) * dist c y ^ 2 <
            (243 / 40 : Real) * L.lamInf gamma ^ 2 := by
          have hlamSq : 0 < L.lamInf gamma ^ 2 := sq_pos_of_pos hlambda
          nlinarith
        exact (hqInfLe.trans_lt hscale0).le
      refine ⟨alpha, w, hvdeep, ?_⟩
      simp only [alpha]
      rw [hcD]
      rw [expMapDiffeo_apply_eq (I := I) Y.metric c hwsrc]
      exact hyexp.symm
    constructor
    · intro y hy
      obtain ⟨alpha, v, hvdeep, hvexp⟩ := hselect y hy
      exact mem_iUnion.mpr ⟨alpha, ⟨v, hdeepC0 alpha hvdeep, hvexp⟩⟩
    · intro y hy
      obtain ⟨alpha, v, hvdeep, hvexp⟩ := hselect y hy
      refine ⟨alpha, v, hvexp, ?_⟩
      exact (Metric.closedBall_subset_cthickening hvdeep (eta alpha)).trans
        (heta_sub alpha)

theorem MetricCompactnessAssumptions.exists_live_source_cover
    (inp : MetricCompactnessAssumptions (I := I) X)
    (h8 : (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D)
    (hradRatio : 2 * exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real) :
    ∃ (psi : Nat → Nat) (_hpsi : StrictMono psi)
        (gInf : E →
          LiveSlot L inp.pack r → (E →L[Real] E →L[Real] Real))
        (U : LiveSlot L inp.pack r → Set E),
      ContDiffOn Real (∞ : WithTop ℕ∞) gInf Set.univ ∧
      MapCInfConvergenceOnCompacts Set.univ
        (fun k _ alpha => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0)
        gInf ∧
      (∀ alpha, IsOpen (U alpha)) ∧
      (∀ alpha, U alpha ⊆
        Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat))) ∧
      ∀ᶠ k in atTop,
        let Y := X.obj (L.φ (psi k))
        letI : TopologicalSpace Y.M := Y.topology
        letI : ChartedSpace H Y.M := Y.charted
        letI : IsManifold I ∞ Y.M := Y.smooth
        letI : T2Space Y.M := Y.t2
        letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
        letI : MetricSpace Y.M := (P (L.φ (psi k))).ms
        (∀ alpha : LiveSlot L inp.pack r,
          U alpha ⊆ Metric.ball 0
              (inp.normalBounds.radius (L.φ (psi k))
                (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat))) ∧
          U alpha ⊆ Metric.ball 0
              (expMapC2Radius (I := I) (X.obj (L.φ (psi k))).metric
                (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat))) ∧
          Set.MapsTo
            (fun z => expMapDiffeo (I := I) (X.obj (L.φ (psi k))).metric
              (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) z)
            (U alpha)
            (L.hatBall inp.decay inp.D P inp.pack r (psi k) alpha.1 ∩
              ⋃ gamma : Fin (inp.pack.A r),
                L.innerBall inp.decay inp.D P inp.pack r (psi k) gamma)) ∧
        L.hatSourceBall inp.decay P r (psi k) ⊆
          ⋃ alpha : LiveSlot L inp.pack r,
            (fun z => expMapDiffeo (I := I) (X.obj (L.φ (psi k))).metric
              (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) z) '' U alpha := by
  obtain ⟨psi, hpsi, gInf, U, C0, C1, hginf, hconv, hopen, hU8,
      _hC0, _hC1, hC01, hC1U, _hconvex, _hzero,
      _eta, _heta, hcover⟩ :=
    inp.exists_live_cores h8 hradRatio P L r
  refine ⟨psi, hpsi, gInf, U, hginf, hconv, hopen, hU8, ?_⟩
  filter_upwards [hcover] with k hk
  refine ⟨hk.1, ?_⟩
  intro y hy
  obtain ⟨alpha, v, hv, rfl⟩ := mem_iUnion.mp (hk.2.1 hy)
  refine mem_iUnion.mpr ⟨alpha, v, ?_, rfl⟩
  exact hC1U alpha (interior_subset (hC01 alpha (interior_subset hv)))

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Source/Cover.lean ======
