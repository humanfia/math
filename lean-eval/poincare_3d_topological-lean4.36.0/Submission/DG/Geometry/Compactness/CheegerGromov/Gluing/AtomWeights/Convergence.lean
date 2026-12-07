-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/MapConvergence/QuadraticEvaluation.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Uniform/Cage.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Uniform/HatBounds.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Average/Weights/Basic.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Partition/NormalBump.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/AtomWeights/Basic.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Average/Weights/Convergence.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Existence.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/AtomWeights/Convergence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.MapConvergence.Composition
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Source
import Submission.DG.Geometry.Compactness.CheegerGromov.CenterOfMass.Average.TwoParameterConvergence
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.Partition.Basic
import Submission.DG.Geometry.Comparison.NormalCoordinates.Smoothness
import Submission.DG.Geometry.Compactness.CheegerGromov.Covering.ExponentialBallCovering
import Submission.DG.Analysis.Calculus.MapConvergence.Algebra
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.PairwiseApproximation.Basic
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.ChartFamily
import Submission.DG.Analysis.Calculus.Compactness.BilinearForm
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Indexing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/MapConvergence/QuadraticEvaluation.lean ======
section


set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff Topology

namespace DifferentialGeometry
namespace CheegerGromovCompactness

universe uX uV

variable {X : Type uX} [NormedAddCommGroup X] [NormedSpace Real X]
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace Real V]

def quadRead (B : X -> (V →L[Real] V →L[Real] Real))
    (v : X -> V) (x : X) : Real :=
  B x (v x) (v x)

theorem quadRead_contDiff {B : X -> (V →L[Real] V →L[Real] Real)}
    {v : X -> V} {n : WithTop ℕ∞}
    (hB : ContDiff Real n B) (hv : ContDiff Real n v) :
    ContDiff Real n (quadRead B v) := by
  exact (hB.clm_apply hv).clm_apply hv

theorem quadRead_convergence
    [FiniteDimensional Real V]
    {U : Set X} (hU : IsOpen U)
    {B : Nat -> X -> (V →L[Real] V →L[Real] Real)}
    {Binf : X -> (V →L[Real] V →L[Real] Real)}
    {v : Nat -> X -> V} {vinf : X -> V}
    (hB : MapCInfConvergenceOnCompacts U B Binf)
    (hv : MapCInfConvergenceOnCompacts U v vinf)
    (hBc : forall k, ContDiffOn Real (∞ : WithTop ℕ∞) (B k) U)
    (hBinfc : ContDiffOn Real (∞ : WithTop ℕ∞) Binf U)
    (hvc : forall k, ContDiffOn Real (∞ : WithTop ℕ∞) (v k) U)
    (hvinfc : ContDiffOn Real (∞ : WithTop ℕ∞) vinf U) :
    MapCInfConvergenceOnCompacts U (fun k => quadRead (B k) (v k))
      (quadRead Binf vinf) := by
  let evalQuad : ((V →L[Real] V →L[Real] Real) × V) -> Real :=
    fun q => q.1 q.2 q.2
  have heval : ContDiff Real (∞ : WithTop ℕ∞) evalQuad := by
    exact (contDiff_fst.clm_apply contDiff_snd).clm_apply contDiff_snd
  have hpair := mapCInfConvergence_prodMk hU hB hv hBc hBinfc hvc hvinfc
  have hcomp := MapCInfConvergenceOnCompacts.comp_of_finiteDimensional
    hU isOpen_univ hpair
    (mapCInfConvergence_const (U := (Set.univ : Set ((V →L[Real] V →L[Real] Real) × V)))
      evalQuad)
    (fun k => (hBc k).prodMk (hvc k)) (hBinfc.prodMk hvinfc)
    (fun _ => heval.contDiffOn) heval.contDiffOn
    (Set.mapsTo_univ _ _) (fun _ => Set.mapsTo_univ _ _)
  exact hcomp

theorem quadBump_convergence
    [FiniteDimensional Real V]
    {U : Set X} (hU : IsOpen U)
    {B : Nat -> X -> (V →L[Real] V →L[Real] Real)}
    {Binf : X -> (V →L[Real] V →L[Real] Real)}
    {v : Nat -> X -> V} {vinf : X -> V}
    (hB : MapCInfConvergenceOnCompacts U B Binf)
    (hv : MapCInfConvergenceOnCompacts U v vinf)
    (hBc : forall k, ContDiffOn Real (∞ : WithTop ℕ∞) (B k) U)
    (hBinfc : ContDiffOn Real (∞ : WithTop ℕ∞) Binf U)
    (hvc : forall k, ContDiffOn Real (∞ : WithTop ℕ∞) (v k) U)
    (hvinfc : ContDiffOn Real (∞ : WithTop ℕ∞) vinf U)
    (f : Real -> Real) (hf : ContDiff Real (∞ : WithTop ℕ∞) f) :
    MapCInfConvergenceOnCompacts U
      (fun k x => f (quadRead (B k) (v k) x))
      (fun x => f (quadRead Binf vinf x)) := by
  have hquad := quadRead_convergence hU hB hv hBc hBinfc hvc hvinfc
  have hqc : forall k, ContDiffOn Real (∞ : WithTop ℕ∞)
      (quadRead (B k) (v k)) U :=
    fun k => (hBc k).clm_apply (hvc k) |>.clm_apply (hvc k)
  have hqinfc : ContDiffOn Real (∞ : WithTop ℕ∞)
      (quadRead Binf vinf) U :=
    hBinfc.clm_apply hvinfc |>.clm_apply hvinfc
  exact MapCInfConvergenceOnCompacts.comp hU isOpen_univ hquad
    (mapCInfConvergence_const (U := (Set.univ : Set Real)) f)
    hqc hqinfc (fun _ => hf.contDiffOn) hf.contDiffOn
    (Set.mapsTo_univ _ _) (fun _ => Set.mapsTo_univ _ _)

theorem quadPiBump_convergence {ι : Type*} [Fintype ι]
    [FiniteDimensional Real V]
    {U : Set X} (hU : IsOpen U)
    {B : Nat -> X -> (ι -> (V →L[Real] V →L[Real] Real))}
    {Binf : X -> (ι -> (V →L[Real] V →L[Real] Real))}
    {v : Nat -> X -> V} {vinf : X -> V}
    (hB : MapCInfConvergenceOnCompacts U B Binf)
    (hv : MapCInfConvergenceOnCompacts U v vinf)
    (hBc : forall k, ContDiffOn Real (∞ : WithTop ℕ∞) (B k) U)
    (hBinfc : ContDiffOn Real (∞ : WithTop ℕ∞) Binf U)
    (hvc : forall k, ContDiffOn Real (∞ : WithTop ℕ∞) (v k) U)
    (hvinfc : ContDiffOn Real (∞ : WithTop ℕ∞) vinf U)
    (i : ι) (f : Real -> Real) (hf : ContDiff Real (∞ : WithTop ℕ∞) f) :
    MapCInfConvergenceOnCompacts U
      (fun k x => f (B k x i (v k x) (v k x)))
      (fun x => f (Binf x i (vinf x) (vinf x))) := by
  exact quadBump_convergence hU (mapCInf_apply hU hB hBc hBinfc i) hv
    (fun k => contDiffOn_pi.mp (hBc k) i) (contDiffOn_pi.mp hBinfc i)
    hvc hvinfc f hf


end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/MapConvergence/QuadraticEvaluation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Uniform/Cage.lean ======
section



open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Set Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] [T3Space M]

namespace NetLimitData

omit [Module.Finite ℝ E] in
theorem uniformHatCageComp
    [FiniteDimensional Real E]
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.CheegerGromovCompactness.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (rho :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
      SmoothPartitionOfUnity (Fin (pb.A r)) I (X.obj (L.φ n)).M
        (Metric.closedBall (X.obj (L.φ n)).basepoint r))
    (hrho :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
      rho.IsSubordinate (fun gamma : Fin (pb.A r) =>
        (NetLimitData.hatBall (I := I) (X := X) (hd := hd) (D := D)
          (P := P) (L := L) (pb := pb) (r := r) (k := n) (γ := gamma) :
          Set (X.obj (L.φ n)).M)))
    (join : (X.obj (L.φ n)).M -> (X.obj (L.φ n)).M -> Real ->
      (X.obj (L.φ n)).M)
    (pSeq : Nat -> Nat -> (X.obj (L.φ n)).M -> (X.obj (L.φ n)).M)
    (radSeq : Nat -> Nat -> (X.obj (L.φ n)).M -> Real)
    (center : Fin (pb.A r) -> (X.obj (L.φ n)).M)
    (U V : Fin (pb.A r) -> Set E)
    (B : Fin (pb.A r) -> Nat -> E -> E)
    (Binf : Fin (pb.A r) -> E -> E)
    (A : Fin (pb.A r) -> Nat -> E -> E)
    (Ainf : Fin (pb.A r) -> E -> E)
    (hconn :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      ConnectedSpace (X.obj (L.φ n)).M)
    (hX : SeqMetricComplete (I := I) X)
    (hcenter : forall gamma : Fin (pb.A r),
      seqCenter hd D P (L.φ n) (gamma : Nat) = some (center gamma))
    (hR :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r),
        4 * L.lamInf (gamma : Nat) <
          metricCoerciveExpRadius (I := I) (X.obj (L.φ n)).metric (center gamma))
    (hrad : forall a b : Nat, forall x : (X.obj (L.φ n)).M,
      x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
        0 < radSeq a b x)
    (hqstar :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
      letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
        Manifold.metrizableSpace I (X.obj (L.φ n)).M
      letI : T3Space (X.obj (L.φ n)).M := inferInstance
      letI : RiemannianBundle
          (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
        ⟨(X.obj (L.φ n)).metric.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E
          (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
        ⟨(X.obj (L.φ n)).metric.inner,
          (X.obj (L.φ n)).metric.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace (X.obj (L.φ n)).M :=
        HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
      forall a b : Nat, forall x : (X.obj (L.φ n)).M,
        x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
          dist (pSeq a b x) x < radSeq a b x)
    (hactive_mem :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
      letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
        Manifold.metrizableSpace I (X.obj (L.φ n)).M
      letI : T3Space (X.obj (L.φ n)).M := inferInstance
      letI : RiemannianBundle
          (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
        ⟨(X.obj (L.φ n)).metric.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E
          (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
        ⟨(X.obj (L.φ n)).metric.inner,
          (X.obj (L.φ n)).metric.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace (X.obj (L.φ n)).M :=
        HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
      let pointsSeq :=
        decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
      forall a b : Nat, forall x : (X.obj (L.φ n)).M,
        x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
          forall gamma : Fin (pb.A r), rho gamma x ≠ 0 ->
            dist (pSeq a b x) (pointsSeq a b x gamma) < radSeq a b x)
    (hstrict :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
      letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
        Manifold.metrizableSpace I (X.obj (L.φ n)).M
      letI : T3Space (X.obj (L.φ n)).M := inferInstance
      let pointsSeq :=
        decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
      forall a b : Nat, forall x : (X.obj (L.φ n)).M,
        x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
          StrictDistanceConvexity (I := I) (X.obj (L.φ n)).metric
            (centerAverage.activeFill
              (fun y : (X.obj (L.φ n)).M => fun gamma : Fin (pb.A r) => rho gamma y)
              (pointsSeq a b) (fun y : (X.obj (L.φ n)).M => y) x)
            join (pSeq a b x) (radSeq a b x))
    (hVopen : forall gamma : Fin (pb.A r), IsOpen (V gamma))
    (hB : forall gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts (U gamma) (B gamma) (Binf gamma))
    (hA : forall gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts (V gamma) (A gamma) (Ainf gamma))
    (hBcont : forall gamma : Fin (pb.A r), ContinuousOn (Binf gamma) (U gamma))
    (hAcont : forall gamma : Fin (pb.A r), ContinuousOn (Ainf gamma) (V gamma))
    (hid : forall gamma : Fin (pb.A r), forall v : E, v ∈ U gamma ->
      Binf gamma v ∈ V gamma -> Ainf gamma (Binf gamma v) = v)
    (hKU :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r),
        (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)) ''
            NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma ⊆
          U gamma)
    (hKV :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r), forall v : E,
        v ∈ (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)) ''
            NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma ->
        Binf gamma v ∈ V gamma) :
    let hcomplete :=
      NetLimitData.sourceComplete (I := I) (X := X) hd P L n hX hconn
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
    letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
    letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
    letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
    letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
      (X.obj (L.φ n)).t2TangentBundle
    letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
    letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
      Manifold.metrizableSpace I (X.obj (L.φ n)).M
    letI : T3Space (X.obj (L.φ n)).M := inferInstance
    letI : RiemannianBundle
        (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
      ⟨(X.obj (L.φ n)).metric.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
      ⟨(X.obj (L.φ n)).metric.inner,
        (X.obj (L.φ n)).metric.contMDiff.continuous, fun _ _ _ => rfl⟩
    letI : MetricSpace (X.obj (L.φ n)).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
    let pointsSeq :=
      decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
    forall eps : Real, eps > 0 -> exists N : Nat,
      forall a : Nat, a >= N -> forall b : Nat, b >= N ->
        forall x : (X.obj (L.φ n)).M,
          x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
            dist x
              (centerAverageOn (I := I) (X.obj (L.φ n)).metric
                (NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n)
                (fun y : (X.obj (L.φ n)).M =>
                  fun gamma : Fin (pb.A r) => rho gamma y)
                (centerAverage.activeFill
                  (fun y : (X.obj (L.φ n)).M =>
                    fun gamma : Fin (pb.A r) => rho gamma y)
                  (pointsSeq a b) (fun y : (X.obj (L.φ n)).M => y))
                join (pSeq a b) (radSeq a b)
                (fun y : (X.obj (L.φ n)).M => y)
                (fun y hy => centerAverage.inputOfFill (I := I)
                  (g := (X.obj (L.φ n)).metric)
                  (μ := fun y : (X.obj (L.φ n)).M =>
                    fun gamma : Fin (pb.A r) => rho gamma y)
                  (points := pointsSeq a b) (join := join) (p := pSeq a b)
                  (r := radSeq a b) (qstar := fun y : (X.obj (L.φ n)).M => y)
                  y hcomplete (hrad a b y hy) (hqstar a b y hy)
                  (hactive_mem a b y hy)
                  ((NetLimitData.hatPOUDataTwo (I := I) (X := X) (hd := hd)
                    (D := D) (P := P) (L := L) (pb := pb) (r := r) (n := n)
                    (rho := rho) (hrho := hrho) hy).1.1)
                  ((NetLimitData.hatPOUDataTwo (I := I) (X := X) (hd := hd)
                    (D := D) (P := P) (L := L) (pb := pb) (r := r) (n := n)
                    (rho := rho) (hrho := hrho) hy).1.2.1)
                  (hstrict a b y hy)) x) < eps := by
  let sourceK : Fin (pb.A r) -> Set (X.obj (L.φ n)).M :=
    fun gamma => NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma
  exact
    NetLimitData.uniform_hat_source_of_composition (I := I) (X := X) hd P L pb r n rho hrho join
      pSeq radSeq center sourceK U V B Binf A Ainf hconn hX hrad hqstar
      (by simpa [sourceK] using hactive_mem)
      (by simpa [sourceK] using hstrict)
      (by simpa [sourceK] using
        NetLimitData.hatCageCompact (I := I) (X := X) hd P L pb r n)
      (by simpa [sourceK] using
        NetLimitData.hatCageSub (I := I) (X := X) hd P L pb r n)
      (by
        intro gamma
        simpa [sourceK] using
          NetLimitData.hat_source_cage_subset_normalChartAt_source_of_radius (I := I) (X := X) hd P L pb r n center
            gamma (hcenter gamma) (hR gamma))
      hVopen hB hA hBcont hAcont hid
      (by simpa [sourceK] using hKU)
      (by simpa [sourceK] using hKV)

omit [Module.Finite ℝ E] in
theorem uniform_hat_source_cage_subset_normalChartAt_source
    [FiniteDimensional Real E]
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.CheegerGromovCompactness.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (mu : (X.obj (L.φ n)).M -> Fin (pb.A r) -> Real)
    (hmu :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
      centerAverage.WeightDataOn
        (NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n)
        (fun gamma : Fin (pb.A r) =>
          (NetLimitData.hatBall (I := I) (X := X) (hd := hd) (D := D)
            (P := P) (L := L) (pb := pb) (r := r) (k := n) (γ := gamma) :
            Set (X.obj (L.φ n)).M)) mu)
    (join : (X.obj (L.φ n)).M -> (X.obj (L.φ n)).M -> Real ->
      (X.obj (L.φ n)).M)
    (radSeq : Nat -> Nat -> (X.obj (L.φ n)).M -> Real)
    (center : Fin (pb.A r) -> (X.obj (L.φ n)).M)
    (U V : Fin (pb.A r) -> Set E)
    (B : Fin (pb.A r) -> Nat -> E -> E)
    (Binf : Fin (pb.A r) -> E -> E)
    (A : Fin (pb.A r) -> Nat -> E -> E)
    (Ainf : Fin (pb.A r) -> E -> E)
    (hconn :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      ConnectedSpace (X.obj (L.φ n)).M)
    (hX : SeqMetricComplete (I := I) X)
    (hsrcK :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r),
        NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma ⊆
          (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
            (center gamma)).source)
    (hrad : forall a b : Nat, forall x : (X.obj (L.φ n)).M,
      x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
        0 < radSeq a b x)
    (hactive_mem :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
      letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
        Manifold.metrizableSpace I (X.obj (L.φ n)).M
      letI : T3Space (X.obj (L.φ n)).M := inferInstance
      letI : RiemannianBundle
          (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
        ⟨(X.obj (L.φ n)).metric.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E
          (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
        ⟨(X.obj (L.φ n)).metric.inner,
          (X.obj (L.φ n)).metric.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace (X.obj (L.φ n)).M :=
        HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
      let pointsSeq :=
        decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
      forall a b : Nat, forall x : (X.obj (L.φ n)).M,
        x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
          forall gamma : Fin (pb.A r), mu x gamma ≠ 0 ->
            dist x (pointsSeq a b x gamma) < radSeq a b x)
    (hstrict :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
      letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
        Manifold.metrizableSpace I (X.obj (L.φ n)).M
      letI : T3Space (X.obj (L.φ n)).M := inferInstance
      let pointsSeq :=
        decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
      forall a b : Nat, forall x : (X.obj (L.φ n)).M,
        x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
          StrictDistanceConvexity (I := I) (X.obj (L.φ n)).metric
            (centerAverage.activeFill mu (pointsSeq a b)
              (fun y : (X.obj (L.φ n)).M => y) x)
            join x (radSeq a b x))
    (hVopen : forall gamma : Fin (pb.A r), IsOpen (V gamma))
    (hB : forall gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts (U gamma) (B gamma) (Binf gamma))
    (hA : forall gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts (V gamma) (A gamma) (Ainf gamma))
    (hBcont : forall gamma : Fin (pb.A r), ContinuousOn (Binf gamma) (U gamma))
    (hAcont : forall gamma : Fin (pb.A r), ContinuousOn (Ainf gamma) (V gamma))
    (hid : forall gamma : Fin (pb.A r), forall v : E, v ∈ U gamma ->
      Binf gamma v ∈ V gamma -> Ainf gamma (Binf gamma v) = v)
    (hKU :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r),
        (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)) ''
            NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma ⊆
          U gamma)
    (hKV :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r), forall v : E,
        v ∈ (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)) ''
            NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma ->
        Binf gamma v ∈ V gamma) :
    let hcomplete :=
      NetLimitData.sourceComplete (I := I) (X := X) hd P L n hX hconn
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
    letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
    letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
    letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
    letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
      (X.obj (L.φ n)).t2TangentBundle
    letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
    letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
      Manifold.metrizableSpace I (X.obj (L.φ n)).M
    letI : T3Space (X.obj (L.φ n)).M := inferInstance
    letI : RiemannianBundle
        (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
      ⟨(X.obj (L.φ n)).metric.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
      ⟨(X.obj (L.φ n)).metric.inner,
        (X.obj (L.φ n)).metric.contMDiff.continuous, fun _ _ _ => rfl⟩
    letI : MetricSpace (X.obj (L.φ n)).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
    let pointsSeq :=
      decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
    forall eps : Real, eps > 0 -> exists N : Nat,
      forall a : Nat, a >= N -> forall b : Nat, b >= N ->
        forall x : (X.obj (L.φ n)).M,
          x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
            dist x
              (centerAverageOn (I := I) (X.obj (L.φ n)).metric
                (NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n)
                mu
                (centerAverage.activeFill mu (pointsSeq a b)
                  (fun y : (X.obj (L.φ n)).M => y))
                join (fun y : (X.obj (L.φ n)).M => y) (radSeq a b)
                (fun y : (X.obj (L.φ n)).M => y)
                (fun y hy => centerAverage.inputOfFillSelf (I := I)
                  (g := (X.obj (L.φ n)).metric) (μ := mu)
                  (points := pointsSeq a b) (join := join)
                  (r := radSeq a b) (qstar := fun y : (X.obj (L.φ n)).M => y)
                  y hcomplete (hrad a b y hy)
                  (hactive_mem a b y hy)
                  (hmu.nonneg y hy) (hmu.pos y hy)
                  (hstrict a b y hy)) x) < eps := by
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  let : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
  let : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
  let : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
  let : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
    (X.obj (L.φ n)).t2TangentBundle
  let : ConnectedSpace (X.obj (L.φ n)).M := hconn
  let : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
    Manifold.metrizableSpace I (X.obj (L.φ n)).M
  let : T3Space (X.obj (L.φ n)).M := inferInstance
  let : RiemannianBundle
      (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
    ⟨(X.obj (L.φ n)).metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
    ⟨(X.obj (L.φ n)).metric.inner,
      (X.obj (L.φ n)).metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : MetricSpace (X.obj (L.φ n)).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
  let hcomplete :=
    NetLimitData.sourceComplete (I := I) (X := X) hd P L n hX hconn
  let pointsSeq :=
    decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
  let sourceK : Fin (pb.A r) -> Set (X.obj (L.φ n)).M :=
    fun gamma => NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma
  exact centerAverage.uniformTwoIdDataSelf (I := I)
    (g := (X.obj (L.φ n)).metric) (join := join)
    (s := NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n)
    (USeq := fun _ _ gamma =>
      (NetLimitData.hatBall (I := I) (X := X) (hd := hd) (D := D)
        (P := P) (L := L) (pb := pb) (r := r) (k := n) (γ := gamma) :
        Set (X.obj (L.φ n)).M))
    (μSeq := fun _ _ => mu) (pointsSeq := pointsSeq) (rSeq := radSeq)
    hcomplete hrad (by simpa [pointsSeq] using hactive_mem)
    (fun _ _ y hy =>
      ⟨⟨hmu.nonneg y hy, hmu.pos y hy, hmu.sum_one y hy⟩, hmu.active_mem y hy⟩)
    (by simpa [pointsSeq] using hstrict)
    (by
      simpa [pointsSeq, decodedCompPoints] using
        NetLimitData.hat_source_points_of_composition (I := I) (X := X) hd P L pb r n center
          sourceK U V B Binf A Ainf hconn
          (by simpa [sourceK] using
            NetLimitData.hatCageCompact (I := I) (X := X) hd P L pb r n)
          (by simpa [sourceK] using
            NetLimitData.hatCageSub (I := I) (X := X) hd P L pb r n)
          (by simpa [sourceK] using hsrcK)
          hVopen hB hA hBcont hAcont hid
          (by simpa [sourceK] using hKU)
          (by simpa [sourceK] using hKV))

omit [Module.Finite ℝ E] in
theorem uniformHatCageSelfComp
    [FiniteDimensional Real E]
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.CheegerGromovCompactness.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (rho :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
      SmoothPartitionOfUnity (Fin (pb.A r)) I (X.obj (L.φ n)).M
        (Metric.closedBall (X.obj (L.φ n)).basepoint r))
    (hrho :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
      rho.IsSubordinate (fun gamma : Fin (pb.A r) =>
        (NetLimitData.hatBall (I := I) (X := X) (hd := hd) (D := D)
          (P := P) (L := L) (pb := pb) (r := r) (k := n) (γ := gamma) :
          Set (X.obj (L.φ n)).M)))
    (join : (X.obj (L.φ n)).M -> (X.obj (L.φ n)).M -> Real ->
      (X.obj (L.φ n)).M)
    (radSeq : Nat -> Nat -> (X.obj (L.φ n)).M -> Real)
    (center : Fin (pb.A r) -> (X.obj (L.φ n)).M)
    (U V : Fin (pb.A r) -> Set E)
    (B : Fin (pb.A r) -> Nat -> E -> E)
    (Binf : Fin (pb.A r) -> E -> E)
    (A : Fin (pb.A r) -> Nat -> E -> E)
    (Ainf : Fin (pb.A r) -> E -> E)
    (hconn :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      ConnectedSpace (X.obj (L.φ n)).M)
    (hX : SeqMetricComplete (I := I) X)
    (hcenter : forall gamma : Fin (pb.A r),
      seqCenter hd D P (L.φ n) (gamma : Nat) = some (center gamma))
    (hR :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r),
        4 * L.lamInf (gamma : Nat) <
          metricCoerciveExpRadius (I := I) (X.obj (L.φ n)).metric (center gamma))
    (hrad : forall a b : Nat, forall x : (X.obj (L.φ n)).M,
      x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
        0 < radSeq a b x)
    (hactive_mem :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
      letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
        Manifold.metrizableSpace I (X.obj (L.φ n)).M
      letI : T3Space (X.obj (L.φ n)).M := inferInstance
      letI : RiemannianBundle
          (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
        ⟨(X.obj (L.φ n)).metric.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E
          (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
        ⟨(X.obj (L.φ n)).metric.inner,
          (X.obj (L.φ n)).metric.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace (X.obj (L.φ n)).M :=
        HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
      let pointsSeq :=
        decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
      forall a b : Nat, forall x : (X.obj (L.φ n)).M,
        x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
          forall gamma : Fin (pb.A r), rho gamma x ≠ 0 ->
            dist x (pointsSeq a b x gamma) < radSeq a b x)
    (hstrict :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
      letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
        Manifold.metrizableSpace I (X.obj (L.φ n)).M
      letI : T3Space (X.obj (L.φ n)).M := inferInstance
      let pointsSeq :=
        decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
      forall a b : Nat, forall x : (X.obj (L.φ n)).M,
        x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
          StrictDistanceConvexity (I := I) (X.obj (L.φ n)).metric
            (centerAverage.activeFill
              (fun y : (X.obj (L.φ n)).M => fun gamma : Fin (pb.A r) => rho gamma y)
              (pointsSeq a b) (fun y : (X.obj (L.φ n)).M => y) x)
            join x (radSeq a b x))
    (hVopen : forall gamma : Fin (pb.A r), IsOpen (V gamma))
    (hB : forall gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts (U gamma) (B gamma) (Binf gamma))
    (hA : forall gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts (V gamma) (A gamma) (Ainf gamma))
    (hBcont : forall gamma : Fin (pb.A r), ContinuousOn (Binf gamma) (U gamma))
    (hAcont : forall gamma : Fin (pb.A r), ContinuousOn (Ainf gamma) (V gamma))
    (hid : forall gamma : Fin (pb.A r), forall v : E, v ∈ U gamma ->
      Binf gamma v ∈ V gamma -> Ainf gamma (Binf gamma v) = v)
    (hKU :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r),
        (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)) ''
            NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma ⊆
          U gamma)
    (hKV :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r), forall v : E,
        v ∈ (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)) ''
            NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma ->
        Binf gamma v ∈ V gamma) :
    let hcomplete :=
      NetLimitData.sourceComplete (I := I) (X := X) hd P L n hX hconn
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
    letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
    letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
    letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
    letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
      (X.obj (L.φ n)).t2TangentBundle
    letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
    letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
      Manifold.metrizableSpace I (X.obj (L.φ n)).M
    letI : T3Space (X.obj (L.φ n)).M := inferInstance
    letI : RiemannianBundle
        (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
      ⟨(X.obj (L.φ n)).metric.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
      ⟨(X.obj (L.φ n)).metric.inner,
        (X.obj (L.φ n)).metric.contMDiff.continuous, fun _ _ _ => rfl⟩
    letI : MetricSpace (X.obj (L.φ n)).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
    let pointsSeq :=
      decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
    forall eps : Real, eps > 0 -> exists N : Nat,
      forall a : Nat, a >= N -> forall b : Nat, b >= N ->
        forall x : (X.obj (L.φ n)).M,
          x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
            dist x
              (centerAverageOn (I := I) (X.obj (L.φ n)).metric
                (NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n)
                (fun y : (X.obj (L.φ n)).M =>
                  fun gamma : Fin (pb.A r) => rho gamma y)
                (centerAverage.activeFill
                  (fun y : (X.obj (L.φ n)).M =>
                    fun gamma : Fin (pb.A r) => rho gamma y)
                  (pointsSeq a b) (fun y : (X.obj (L.φ n)).M => y))
                join (fun y : (X.obj (L.φ n)).M => y) (radSeq a b)
                (fun y : (X.obj (L.φ n)).M => y)
                (fun y hy => centerAverage.inputOfFillSelf (I := I)
                  (g := (X.obj (L.φ n)).metric)
                  (μ := fun y : (X.obj (L.φ n)).M =>
                    fun gamma : Fin (pb.A r) => rho gamma y)
                  (points := pointsSeq a b) (join := join)
                  (r := radSeq a b) (qstar := fun y : (X.obj (L.φ n)).M => y)
                  y hcomplete (hrad a b y hy)
                  (hactive_mem a b y hy)
                  ((NetLimitData.hatPOUDataTwo (I := I) (X := X) (hd := hd)
                    (D := D) (P := P) (L := L) (pb := pb) (r := r) (n := n)
                    (rho := rho) (hrho := hrho) hy).1.1)
                  ((NetLimitData.hatPOUDataTwo (I := I) (X := X) (hd := hd)
                    (D := D) (P := P) (L := L) (pb := pb) (r := r) (n := n)
                    (rho := rho) (hrho := hrho) hy).1.2.1)
                  (hstrict a b y hy)) x) < eps := by
  let sourceK : Fin (pb.A r) -> Set (X.obj (L.φ n)).M :=
    fun gamma => NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma
  exact
    NetLimitData.uniform_hat_source_self_composition (I := I) (X := X) hd P L pb r n rho hrho join
      radSeq center sourceK U V B Binf A Ainf hconn hX hrad
      (by simpa [sourceK] using hactive_mem)
      (by simpa [sourceK] using hstrict)
      (by simpa [sourceK] using
        NetLimitData.hatCageCompact (I := I) (X := X) hd P L pb r n)
      (by simpa [sourceK] using
        NetLimitData.hatCageSub (I := I) (X := X) hd P L pb r n)
      (by
        intro gamma
        simpa [sourceK] using
          NetLimitData.hat_source_cage_subset_normalChartAt_source_of_radius (I := I) (X := X) hd P L pb r n center
            gamma (hcenter gamma) (hR gamma))
      hVopen hB hA hBcont hAcont hid
      (by simpa [sourceK] using hKU)
      (by simpa [sourceK] using hKV)

end NetLimitData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Uniform/Cage.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Uniform/HatBounds.lean ======
section



open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Set Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] [T3Space M]

namespace NetLimitData

omit [Module.Finite ℝ E] in
theorem center_average_uniformly_converges_to_identity_of_support_cages
    [FiniteDimensional Real E]
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.CheegerGromovCompactness.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (mu : (X.obj (L.φ n)).M -> Fin (pb.A r) -> Real)
    (hmu :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
      centerAverage.WeightDataOn
        (NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n)
        (fun _ : Fin (pb.A r) => Set.univ) mu)
    (join : (X.obj (L.φ n)).M -> (X.obj (L.φ n)).M -> Real ->
      (X.obj (L.φ n)).M)
    (radSeq : Nat -> Nat -> (X.obj (L.φ n)).M -> Real)
    (center : Fin (pb.A r) -> (X.obj (L.φ n)).M)
    (sourceK : Fin (pb.A r) -> Set (X.obj (L.φ n)).M)
    (U V : Fin (pb.A r) -> Set E)
    (B : Fin (pb.A r) -> Nat -> E -> E)
    (Binf : Fin (pb.A r) -> E -> E)
    (A : Fin (pb.A r) -> Nat -> E -> E)
    (Ainf : Fin (pb.A r) -> E -> E)
    (hconn :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      ConnectedSpace (X.obj (L.φ n)).M)
    (hX : SeqMetricComplete (I := I) X)
    (hKsrc :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      forall gamma : Fin (pb.A r), IsCompact (sourceK gamma))
    (hSupport :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      forall gamma : Fin (pb.A r), forall x : (X.obj (L.φ n)).M,
        x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
        mu x gamma ≠ 0 -> x ∈ sourceK gamma)
    (hsrcK :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r), sourceK gamma ⊆
        (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)).source)
    (hrad : forall a b : Nat, forall x : (X.obj (L.φ n)).M,
      x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
        0 < radSeq a b x)
    (hactive_mem :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
      letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
        Manifold.metrizableSpace I (X.obj (L.φ n)).M
      letI : T3Space (X.obj (L.φ n)).M := inferInstance
      letI : RiemannianBundle
          (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
        ⟨(X.obj (L.φ n)).metric.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E
          (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
        ⟨(X.obj (L.φ n)).metric.inner,
          (X.obj (L.φ n)).metric.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace (X.obj (L.φ n)).M :=
        HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
      let pointsSeq := decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
      forall a b : Nat, forall x : (X.obj (L.φ n)).M,
        x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
          forall gamma : Fin (pb.A r), mu x gamma ≠ 0 ->
            dist x (pointsSeq a b x gamma) < radSeq a b x)
    (hstrict :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
      letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
        Manifold.metrizableSpace I (X.obj (L.φ n)).M
      letI : T3Space (X.obj (L.φ n)).M := inferInstance
      let pointsSeq := decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
      forall a b : Nat, forall x : (X.obj (L.φ n)).M,
        x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
          StrictDistanceConvexity (I := I) (X.obj (L.φ n)).metric
            (centerAverage.activeFill mu (pointsSeq a b)
              (fun y : (X.obj (L.φ n)).M => y) x)
            join x (radSeq a b x))
    (hVopen : forall gamma : Fin (pb.A r), IsOpen (V gamma))
    (hB : forall gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts (U gamma) (B gamma) (Binf gamma))
    (hA : forall gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts (V gamma) (A gamma) (Ainf gamma))
    (hBcont : forall gamma : Fin (pb.A r), ContinuousOn (Binf gamma) (U gamma))
    (hAcont : forall gamma : Fin (pb.A r), ContinuousOn (Ainf gamma) (V gamma))
    (hid : forall gamma : Fin (pb.A r), forall v : E, v ∈ U gamma ->
      Binf gamma v ∈ V gamma -> Ainf gamma (Binf gamma v) = v)
    (hKU :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r),
        (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)) '' sourceK gamma ⊆ U gamma)
    (hKV :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r), forall v : E,
        v ∈ (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)) '' sourceK gamma -> Binf gamma v ∈ V gamma) :
    let hcomplete :=
      NetLimitData.sourceComplete (I := I) (X := X) hd P L n hX hconn
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
    letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
    letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
    letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
    letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
      (X.obj (L.φ n)).t2TangentBundle
    letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
    letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
      Manifold.metrizableSpace I (X.obj (L.φ n)).M
    letI : T3Space (X.obj (L.φ n)).M := inferInstance
    letI : RiemannianBundle
        (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
      ⟨(X.obj (L.φ n)).metric.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
      ⟨(X.obj (L.φ n)).metric.inner,
        (X.obj (L.φ n)).metric.contMDiff.continuous, fun _ _ _ => rfl⟩
    letI : MetricSpace (X.obj (L.φ n)).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
    let pointsSeq := decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
    forall eps : Real, eps > 0 -> exists N : Nat,
      forall a : Nat, a >= N -> forall b : Nat, b >= N ->
        forall x : (X.obj (L.φ n)).M,
          x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
            dist x
              (centerAverageOn (I := I) (X.obj (L.φ n)).metric
                (NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n)
                mu
                (centerAverage.activeFill mu (pointsSeq a b)
                  (fun y : (X.obj (L.φ n)).M => y))
                join (fun y : (X.obj (L.φ n)).M => y) (radSeq a b)
                (fun y : (X.obj (L.φ n)).M => y)
                (fun y hy => centerAverage.inputOfFillSelf (I := I)
                  (g := (X.obj (L.φ n)).metric) (μ := mu)
                  (points := pointsSeq a b) (join := join)
                  (r := radSeq a b) (qstar := fun y : (X.obj (L.φ n)).M => y)
                  y hcomplete (hrad a b y hy)
                  (hactive_mem a b y hy)
                  (hmu.nonneg y hy) (hmu.pos y hy)
                  (hstrict a b y hy)) x) < eps := by
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  let : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
  let : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
  let : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
  let : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
    (X.obj (L.φ n)).t2TangentBundle
  let : ConnectedSpace (X.obj (L.φ n)).M := hconn
  let : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
    Manifold.metrizableSpace I (X.obj (L.φ n)).M
  let : T3Space (X.obj (L.φ n)).M := inferInstance
  let : RiemannianBundle
      (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
    ⟨(X.obj (L.φ n)).metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
    ⟨(X.obj (L.φ n)).metric.inner,
      (X.obj (L.φ n)).metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : MetricSpace (X.obj (L.φ n)).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
  let hcomplete :=
    NetLimitData.sourceComplete (I := I) (X := X) hd P L n hX hconn
  let pointsSeq := decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
  exact centerAverage.uniformTwoIdDataSelf (I := I)
    (g := (X.obj (L.φ n)).metric) (join := join)
    (s := NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n)
    (USeq := fun _ _ gamma => {x | mu x gamma ≠ 0})
    (μSeq := fun _ _ => mu) (pointsSeq := pointsSeq) (rSeq := radSeq)
    hcomplete hrad (by simpa [pointsSeq] using hactive_mem)
    (fun _ _ y hy =>
      ⟨⟨hmu.nonneg y hy, hmu.pos y hy, hmu.sum_one y hy⟩, fun _ hne => hne⟩)
    (by simpa [pointsSeq] using hstrict)
    (by
      simpa [pointsSeq, decodedCompPoints] using
        NetLimitData.hatSupportPointsOfComp (I := I) (X := X) hd P L n mu center
          sourceK U V B Binf A Ainf hconn hKsrc hSupport hsrcK hVopen hB hA
          hBcont hAcont hid hKU hKV)

omit [Module.Finite ℝ E] in
theorem center_average_uniformly_converges_to_identity_of_hat_cages
    [FiniteDimensional Real E]
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (P : forall k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : DifferentialGeometry.CheegerGromovCompactness.NetLimitData (X := X) hd D P)
    (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (mu : (X.obj (L.φ n)).M -> Fin (pb.A r) -> Real)
    (hmu :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
      centerAverage.WeightDataOn
        (NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n)
        (fun gamma : Fin (pb.A r) =>
          (NetLimitData.hatBall (I := I) (X := X) (hd := hd) (D := D)
            (P := P) (L := L) (pb := pb) (r := r) (k := n) (γ := gamma) :
            Set (X.obj (L.φ n)).M)) mu)
    (join : (X.obj (L.φ n)).M -> (X.obj (L.φ n)).M -> Real ->
      (X.obj (L.φ n)).M)
    (radSeq : Nat -> Nat -> (X.obj (L.φ n)).M -> Real)
    (center : Fin (pb.A r) -> (X.obj (L.φ n)).M)
    (U V : Fin (pb.A r) -> Set E)
    (B : Fin (pb.A r) -> Nat -> E -> E)
    (Binf : Fin (pb.A r) -> E -> E)
    (A : Fin (pb.A r) -> Nat -> E -> E)
    (Ainf : Fin (pb.A r) -> E -> E)
    (hconn :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      ConnectedSpace (X.obj (L.φ n)).M)
    (hX : SeqMetricComplete (I := I) X)
    (hcenter : forall gamma : Fin (pb.A r),
      seqCenter hd D P (L.φ n) (gamma : Nat) = some (center gamma))
    (hR :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r),
        4 * L.lamInf (gamma : Nat) <
          metricCoerciveExpRadius (I := I) (X.obj (L.φ n)).metric (center gamma))
    (hrad : forall a b : Nat, forall x : (X.obj (L.φ n)).M,
      x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
        0 < radSeq a b x)
    (hactive_mem :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
      letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
        Manifold.metrizableSpace I (X.obj (L.φ n)).M
      letI : T3Space (X.obj (L.φ n)).M := inferInstance
      letI : RiemannianBundle
          (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
        ⟨(X.obj (L.φ n)).metric.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle E
          (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
        ⟨(X.obj (L.φ n)).metric.inner,
          (X.obj (L.φ n)).metric.contMDiff.continuous, fun _ _ _ => rfl⟩
      letI : MetricSpace (X.obj (L.φ n)).M :=
        HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
      let pointsSeq :=
        decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
      forall a b : Nat, forall x : (X.obj (L.φ n)).M,
        x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
          forall gamma : Fin (pb.A r), mu x gamma ≠ 0 ->
            dist x (pointsSeq a b x gamma) < radSeq a b x)
    (hstrict :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
      letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
        Manifold.metrizableSpace I (X.obj (L.φ n)).M
      letI : T3Space (X.obj (L.φ n)).M := inferInstance
      let pointsSeq :=
        decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
      forall a b : Nat, forall x : (X.obj (L.φ n)).M,
        x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
          StrictDistanceConvexity (I := I) (X.obj (L.φ n)).metric
            (centerAverage.activeFill mu (pointsSeq a b)
              (fun y : (X.obj (L.φ n)).M => y) x)
            join x (radSeq a b x))
    (hVopen : forall gamma : Fin (pb.A r), IsOpen (V gamma))
    (hB : forall gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts (U gamma) (B gamma) (Binf gamma))
    (hA : forall gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts (V gamma) (A gamma) (Ainf gamma))
    (hBcont : forall gamma : Fin (pb.A r), ContinuousOn (Binf gamma) (U gamma))
    (hAcont : forall gamma : Fin (pb.A r), ContinuousOn (Ainf gamma) (V gamma))
    (hid : forall gamma : Fin (pb.A r), forall v : E, v ∈ U gamma ->
      Binf gamma v ∈ V gamma -> Ainf gamma (Binf gamma v) = v)
    (hKU :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r),
        (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)) ''
            NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma ⊆
          U gamma)
    (hKV :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      forall gamma : Fin (pb.A r), forall v : E,
        v ∈ (NormalCoordinates.normalChartAt (I := I) (X.obj (L.φ n)).metric
          (center gamma)) ''
            NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma ->
        Binf gamma v ∈ V gamma) :
    let hcomplete :=
      NetLimitData.sourceComplete (I := I) (X := X) hd P L n hX hconn
    letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
    letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
    letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
    letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
    letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
    letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
      (X.obj (L.φ n)).t2TangentBundle
    letI : ConnectedSpace (X.obj (L.φ n)).M := hconn
    letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
      Manifold.metrizableSpace I (X.obj (L.φ n)).M
    letI : T3Space (X.obj (L.φ n)).M := inferInstance
    letI : RiemannianBundle
        (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
      ⟨(X.obj (L.φ n)).metric.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
      ⟨(X.obj (L.φ n)).metric.inner,
        (X.obj (L.φ n)).metric.contMDiff.continuous, fun _ _ _ => rfl⟩
    letI : MetricSpace (X.obj (L.φ n)).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
    let pointsSeq :=
      decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
    forall eps : Real, eps > 0 -> exists N : Nat,
      forall a : Nat, a >= N -> forall b : Nat, b >= N ->
        forall x : (X.obj (L.φ n)).M,
          x ∈ NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n ->
            dist x
              (centerAverageOn (I := I) (X.obj (L.φ n)).metric
                (NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n)
                mu
                (centerAverage.activeFill mu (pointsSeq a b)
                  (fun y : (X.obj (L.φ n)).M => y))
                join (fun y : (X.obj (L.φ n)).M => y) (radSeq a b)
                (fun y : (X.obj (L.φ n)).M => y)
                (fun y hy => centerAverage.inputOfFillSelf (I := I)
                  (g := (X.obj (L.φ n)).metric) (μ := mu)
                  (points := pointsSeq a b) (join := join)
                  (r := radSeq a b) (qstar := fun y : (X.obj (L.φ n)).M => y)
                  y hcomplete (hrad a b y hy)
                  (hactive_mem a b y hy)
                  (hmu.nonneg y hy) (hmu.pos y hy)
                  (hstrict a b y hy)) x) < eps := by
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  let : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
  let : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
  let : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
  let : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
    (X.obj (L.φ n)).t2TangentBundle
  let : ConnectedSpace (X.obj (L.φ n)).M := hconn
  let : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
    Manifold.metrizableSpace I (X.obj (L.φ n)).M
  let : T3Space (X.obj (L.φ n)).M := inferInstance
  let : RiemannianBundle
      (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
    ⟨(X.obj (L.φ n)).metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun x : (X.obj (L.φ n)).M => TangentSpace I x) :=
    ⟨(X.obj (L.φ n)).metric.inner,
      (X.obj (L.φ n)).metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : MetricSpace (X.obj (L.φ n)).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
  let hcomplete :=
    NetLimitData.sourceComplete (I := I) (X := X) hd P L n hX hconn
  let pointsSeq :=
    decodedCompPoints (I := I) (X.obj (L.φ n)).metric center B A
  let sourceK : Fin (pb.A r) -> Set (X.obj (L.φ n)).M :=
    fun gamma => NetLimitData.hatSourceCage (I := I) (X := X) hd P L pb r n gamma
  exact centerAverage.uniformTwoIdDataSelf (I := I)
    (g := (X.obj (L.φ n)).metric) (join := join)
    (s := NetLimitData.hatSourceBall (I := I) (X := X) hd P L r n)
    (USeq := fun _ _ gamma =>
      (NetLimitData.hatBall (I := I) (X := X) (hd := hd) (D := D)
        (P := P) (L := L) (pb := pb) (r := r) (k := n) (γ := gamma) :
        Set (X.obj (L.φ n)).M))
    (μSeq := fun _ _ => mu) (pointsSeq := pointsSeq) (rSeq := radSeq)
    hcomplete hrad (by simpa [pointsSeq] using hactive_mem)
    (fun _ _ y hy =>
      ⟨⟨hmu.nonneg y hy, hmu.pos y hy, hmu.sum_one y hy⟩, hmu.active_mem y hy⟩)
    (by simpa [pointsSeq] using hstrict)
    (by
      simpa [pointsSeq, decodedCompPoints] using
        NetLimitData.hat_source_points_of_composition (I := I) (X := X) hd P L pb r n center
          sourceK U V B Binf A Ainf hconn
          (by simpa [sourceK] using
            NetLimitData.hatCageCompact (I := I) (X := X) hd P L pb r n)
          (by simpa [sourceK] using
            NetLimitData.hatCageSub (I := I) (X := X) hd P L pb r n)
          (by
            intro gamma
            simpa [sourceK] using
              NetLimitData.hat_source_cage_subset_normalChartAt_source_of_radius (I := I) (X := X) hd P L pb r n
                center gamma (hcenter gamma) (hR gamma))
          hVopen hB hA hBcont hAcont hid
          (by simpa [sourceK] using hKU)
          (by simpa [sourceK] using hKV))

end NetLimitData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Uniform/HatBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Average/Weights/Basic.lean ======
section



open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe uX uι

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped BigOperators

noncomputable def normWeights {E' : Type uX} {ι : Type uι} [Fintype ι]
    (num : ι → E' → ℝ) (i : ι) (z : E') : ℝ :=
  num i z / ∑ j, num j z

theorem normWeights_sum {E' : Type uX} {ι : Type uι} [Fintype ι]
    {num : ι → E' → ℝ} {z : E'} (hne : (∑ j, num j z) ≠ 0) :
    ∑ i, normWeights num i z = 1 := by
  simp only [normWeights, ← Finset.sum_div]
  exact div_self hne

theorem normWeights_nonneg {E' : Type uX} {ι : Type uι} [Fintype ι]
    {num : ι → E' → ℝ} {z : E'} (hnn : ∀ j, 0 ≤ num j z) (i : ι) :
    0 ≤ normWeights num i z :=
  div_nonneg (hnn i) (Finset.sum_nonneg fun j _ => hnn j)

theorem normWeights_pos {E' : Type uX} {ι : Type uι} [Fintype ι]
    {num : ι → E' → ℝ} {z : E'} (hnn : ∀ j, 0 ≤ num j z)
    (hne : (∑ j, num j z) ≠ 0) : ∃ i, 0 < normWeights num i z := by
  have hsum : ∑ i, normWeights num i z = 1 := normWeights_sum hne
  have hpos : 0 < ∑ i, normWeights num i z := by rw [hsum]; exact zero_lt_one
  simpa only [Finset.mem_univ, true_and] using
    (Finset.sum_pos_iff_of_nonneg
      (fun i (_hi : i ∈ Finset.univ) => normWeights_nonneg hnn i)).mp hpos

theorem num_ne_of_weight_ne {E' : Type uX} {ι : Type uι} [Fintype ι]
    {num : ι → E' → ℝ} {i : ι} {z : E'} (hweight : normWeights num i z ≠ 0) :
    num i z ≠ 0 := by
  intro hnum
  apply hweight
  simp [normWeights, hnum]

theorem normWeights_delta {E' : Type uX} {ι : Type uι} [Fintype ι]
    {num : ι → E' → ℝ} {z : E'} (i0 : ι)
    (hzero : ∀ j, j ≠ i0 → num j z = 0) (hne : num i0 z ≠ 0) :
    normWeights num i0 z = 1 ∧ ∀ j, j ≠ i0 → normWeights num j z = 0 := by
  have hsum : ∑ j, num j z = num i0 z :=
    Finset.sum_eq_single i0 (fun j _ hj => hzero j hj)
      (fun h => absurd (Finset.mem_univ i0) h)
  refine ⟨?_, fun j hj => ?_⟩
  · simp [normWeights, hsum, div_self hne]
  · simp [normWeights, hzero j hj]

theorem normWeights_weightDataOn {E' : Type uX} {ι : Type} [Fintype ι]
    {s : Set E'} {U : ι → Set E'} {num : ι → E' → ℝ}
    (hnn : ∀ z ∈ s, ∀ i, 0 ≤ num i z)
    (hne : ∀ z ∈ s, (∑ j, num j z) ≠ 0)
    (hactive : ∀ z ∈ s, ∀ i, num i z ≠ 0 → z ∈ U i) :
    centerAverage.WeightDataOn s U (fun z i => normWeights num i z) where
  nonneg z hz i := normWeights_nonneg (hnn z hz) i
  pos z hz := normWeights_pos (hnn z hz) (hne z hz)
  sum_one z hz := normWeights_sum (hne z hz)
  active_mem z hz i hi := hactive z hz i (num_ne_of_weight_ne hi)

noncomputable def cutRaw {X : Type uX} {ι : Type uι} [DecidableEq ι]
    (cut : X → ℝ) (a : ι → X → ℝ) (i0 i : ι) (x : X) : ℝ :=
  if i = i0 then a i0 x else (1 - cut x) * a i x

@[simp] theorem cutRaw_same {X : Type uX} {ι : Type uι} [DecidableEq ι]
    (cut : X → ℝ) (a : ι → X → ℝ) (i0 : ι) (x : X) :
    cutRaw cut a i0 i0 x = a i0 x := by
  rw [cutRaw, ite_eq_left rfl]

theorem cutRaw_of_ne {X : Type uX} {ι : Type uι} [DecidableEq ι]
    (cut : X → ℝ) (a : ι → X → ℝ) (i0 i : ι) (x : X) (hi : i ≠ i0) :
    cutRaw cut a i0 i x = (1 - cut x) * a i x := by
  rw [cutRaw, ite_eq_right hi]

theorem cutRaw_nonneg {X : Type uX} {ι : Type uι} [DecidableEq ι]
    {cut : X → ℝ} {a : ι → X → ℝ} {i0 : ι} {x : X}
    (hcut : cut x ∈ Set.Icc (0 : ℝ) 1) (hnn : ∀ i, 0 ≤ a i x) (i : ι) :
    0 ≤ cutRaw cut a i0 i x := by
  by_cases hi : i = i0
  · subst i
    rw [cutRaw_same]
    exact hnn i0
  · rw [cutRaw_of_ne cut a i0 i x hi]
    exact mul_nonneg (sub_nonneg.mpr hcut.2) (hnn i)

theorem num_ne_of_cut_ne {X : Type uX} {ι : Type uι} [DecidableEq ι]
    {cut : X → ℝ} {a : ι → X → ℝ} {i0 i : ι} {x : X}
    (hraw : cutRaw cut a i0 i x ≠ 0) : a i x ≠ 0 := by
  intro ha
  by_cases hi : i = i0
  · subst i
    exact hraw (by rw [cutRaw_same, ha])
  · exact hraw (by rw [cutRaw_of_ne cut a i0 i x hi, ha, mul_zero])

theorem cutRaw_pos {X : Type uX} {ι : Type uι} [DecidableEq ι]
    {cut : X → ℝ} {a : ι → X → ℝ} {i0 : ι} {x : X}
    (hnn : ∀ i, 0 ≤ a i x)
    (hcover : ∃ i, 0 < a i x) (hbase : cut x ≠ 0 → 0 < a i0 x) :
    ∃ i, 0 < cutRaw cut a i0 i x := by
  by_cases hi0 : 0 < a i0 x
  · exact ⟨i0, by simpa only [cutRaw_same] using hi0⟩
  have hai0 : a i0 x = 0 := le_antisymm (not_lt.mp hi0) (hnn i0)
  have hcut0 : cut x = 0 := by
    by_contra hc
    exact hi0 (hbase hc)
  obtain ⟨i, hi⟩ := hcover
  have hine : i ≠ i0 := by
    intro h
    subst i
    rw [hai0] at hi
    exact (lt_irrefl 0) hi
  refine ⟨i, ?_⟩
  rw [cutRaw_of_ne cut a i0 i x hine, hcut0, sub_zero, one_mul]
  exact hi

theorem cutRaw_sum_pos {X : Type uX} {ι : Type uι} [Fintype ι] [DecidableEq ι]
    {cut : X → ℝ} {a : ι → X → ℝ} {i0 : ι} {x : X}
    (hcut : cut x ∈ Set.Icc (0 : ℝ) 1) (hnn : ∀ i, 0 ≤ a i x)
    (hcover : ∃ i, 0 < a i x) (hbase : cut x ≠ 0 → 0 < a i0 x) :
    0 < ∑ i, cutRaw cut a i0 i x := by
  obtain ⟨i, hi⟩ := cutRaw_pos hnn hcover hbase
  exact (Finset.sum_pos_iff_of_nonneg
    (fun j (_hj : j ∈ Finset.univ) => cutRaw_nonneg hcut hnn j)).2
      ⟨i, Finset.mem_univ i, hi⟩

theorem cutRaw_delta {X : Type uX} {ι : Type uι} [DecidableEq ι]
    {cut : X → ℝ} {a : ι → X → ℝ} {i0 : ι} {x : X}
    (hcut : cut x = 1) :
    cutRaw cut a i0 i0 x = a i0 x ∧
      ∀ i, i ≠ i0 → cutRaw cut a i0 i x = 0 := by
  refine ⟨cutRaw_same cut a i0 x, fun i hi => ?_⟩
  rw [cutRaw_of_ne cut a i0 i x hi, hcut, sub_self, zero_mul]

noncomputable def rawWeights {X : Type uX} {ι : Type uι} [Fintype ι]
    (a : ι → X → ℝ) (x : X) (i : ι) : ℝ :=
  a i x / ∑ j, a j x

theorem rawWeights_sum {X : Type uX} {ι : Type uι} [Fintype ι]
    {a : ι → X → ℝ} {x : X} (hne : (∑ j, a j x) ≠ 0) :
    ∑ i, rawWeights a x i = 1 := by
  simp only [rawWeights, ← Finset.sum_div]
  exact div_self hne

theorem rawWeights_nonneg {X : Type uX} {ι : Type uι} [Fintype ι]
    {a : ι → X → ℝ} {x : X} (hnn : ∀ j, 0 ≤ a j x) (i : ι) :
    0 ≤ rawWeights a x i :=
  div_nonneg (hnn i) (Finset.sum_nonneg fun j _ => hnn j)

theorem rawWeights_pos {X : Type uX} {ι : Type uι} [Fintype ι]
    {a : ι → X → ℝ} {x : X} (hnn : ∀ j, 0 ≤ a j x)
    (hne : (∑ j, a j x) ≠ 0) : ∃ i, 0 < rawWeights a x i := by
  have hsum : ∑ i, rawWeights a x i = 1 := rawWeights_sum hne
  have hpos : 0 < ∑ i, rawWeights a x i := by rw [hsum]; exact zero_lt_one
  simpa only [Finset.mem_univ, true_and] using
    (Finset.sum_pos_iff_of_nonneg
      (fun i (_hi : i ∈ Finset.univ) => rawWeights_nonneg hnn i)).mp hpos

theorem num_ne_of_raw_ne {X : Type uX} {ι : Type uι} [Fintype ι]
    {a : ι → X → ℝ} {x : X} {i : ι} (hweight : rawWeights a x i ≠ 0) :
    a i x ≠ 0 := by
  intro hnum
  apply hweight
  simp [rawWeights, hnum]

theorem rawWeights_delta {X : Type uX} {ι : Type uι} [Fintype ι]
    {a : ι → X → ℝ} {x : X} (i0 : ι)
    (hzero : ∀ j, j ≠ i0 → a j x = 0) (hne : a i0 x ≠ 0) :
    rawWeights a x i0 = 1 ∧ ∀ j, j ≠ i0 → rawWeights a x j = 0 := by
  have hsum : ∑ j, a j x = a i0 x :=
    Finset.sum_eq_single i0 (fun j _ hj => hzero j hj)
      (fun h => absurd (Finset.mem_univ i0) h)
  refine ⟨?_, fun j hj => ?_⟩
  · simp [rawWeights, hsum, div_self hne]
  · simp [rawWeights, hzero j hj]

theorem rawWeights_weightDataOn {X : Type uX} {ι : Type} [Fintype ι]
    {s : Set X} {U : ι → Set X} {a : ι → X → ℝ}
    (hnn : ∀ x ∈ s, ∀ i, 0 ≤ a i x)
    (hne : ∀ x ∈ s, (∑ j, a j x) ≠ 0)
    (hactive : ∀ x ∈ s, ∀ i, a i x ≠ 0 → x ∈ U i) :
    centerAverage.WeightDataOn s U (rawWeights a) where
  nonneg x hx i := rawWeights_nonneg (hnn x hx) i
  pos x hx := rawWeights_pos (hnn x hx) (hne x hx)
  sum_one x hx := rawWeights_sum (hne x hx)
  active_mem x hx i hi := hactive x hx i (num_ne_of_raw_ne hi)

theorem cutWeights_weightDataOn {X : Type uX} {ι : Type} [Fintype ι] [DecidableEq ι]
    {s : Set X} {U : ι → Set X} {cut : X → ℝ} {a : ι → X → ℝ} {i0 : ι}
    (hcut : ∀ x ∈ s, cut x ∈ Set.Icc (0 : ℝ) 1)
    (hnn : ∀ x ∈ s, ∀ i, 0 ≤ a i x)
    (hcover : ∀ x ∈ s, ∃ i, 0 < a i x)
    (hbase : ∀ x ∈ s, cut x ≠ 0 → 0 < a i0 x)
    (hactive : ∀ x ∈ s, ∀ i, a i x ≠ 0 → x ∈ U i) :
    centerAverage.WeightDataOn s U (rawWeights (cutRaw cut a i0)) := by
  apply rawWeights_weightDataOn
  · intro x hx i
    exact cutRaw_nonneg (hcut x hx) (hnn x hx) i
  · intro x hx
    exact ne_of_gt (cutRaw_sum_pos (hcut x hx) (hnn x hx) (hcover x hx) (hbase x hx))
  · intro x hx i hi
    exact hactive x hx i (num_ne_of_cut_ne hi)

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Average/Weights/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Partition/NormalBump.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]

noncomputable def normalBump (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E)) : M → Real :=
  (normalChartAt (I := I) g p).source.indicator
    (fun q => f (normalChartAt (I := I) g p q))

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalBump_of_mem (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E)) {q : M}
    (hq : q ∈ (normalChartAt (I := I) g p).source) :
    normalBump g p f q = f (normalChartAt (I := I) g p q) := by
  unfold normalBump
  exact indicator_of_mem hq _

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalBump_of_notMem (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E)) {q : M}
    (hq : q ∉ (normalChartAt (I := I) g p).source) :
    normalBump g p f q = 0 := by
  unfold normalBump
  exact indicator_of_notMem hq _

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalBump_mem_Icc (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E)) (q : M) : normalBump g p f q ∈ Set.Icc (0 : Real) 1 := by
  by_cases hq : q ∈ (normalChartAt (I := I) g p).source
  · rw [normalBump_of_mem g p f hq]
    exact ⟨f.nonneg, f.le_one⟩
  · rw [normalBump_of_notMem g p f hq]
    exact ⟨le_rfl, zero_le_one⟩

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalBump_one (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E)) {q : M}
    (hq : q ∈ (normalChartAt (I := I) g p).source)
    (hinner : normalChartAt (I := I) g p q ∈ Metric.closedBall (0 : E) f.rIn) :
    normalBump g p f q = 1 := by
  rw [normalBump_of_mem g p f hq]
  exact f.one_of_mem_closedBall hinner

omit [NeZero (Module.finrank Real E)] in
theorem normalBump_tsupport (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E))
    (hr : f.rOut < expMapC2Radius (I := I) g p) :
    tsupport (normalBump g p f) ⊆
      (normalChartAt (I := I) g p).symm '' Metric.closedBall (0 : E) f.rOut := by
  let ψ := normalChartAt (I := I) g p
  have hball_target : Metric.closedBall (0 : E) f.rOut ⊆ ψ.target := by
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    exact ball_subset_normalChartAt_target (I := I) g p (hv.trans_lt hr)
  have hcompact : IsCompact (ψ.symm '' Metric.closedBall (0 : E) f.rOut) := by
    refine (isCompact_closedBall (0 : E) f.rOut).image_of_continuousOn ?_
    have hcont : ContinuousOn ψ.symm ψ.target := by
      simpa only [ψ] using
        (normalChartAt_symm_contMDiffOn (I := I) g p).continuousOn
    exact hcont.mono hball_target
  apply closure_minimal ?_ hcompact.isClosed
  intro q hq
  rw [Function.mem_support] at hq
  have hqsrc : q ∈ ψ.source := by
    by_contra hnot
    have hnot' : q ∉ (normalChartAt (I := I) g p).source := by
      simpa only [ψ] using hnot
    exact hq (normalBump_of_notMem g p f hnot')
  have hfne : f (ψ q) ≠ 0 := by
    have hqsrc' : q ∈ (normalChartAt (I := I) g p).source := by
      simpa only [ψ] using hqsrc
    rw [normalBump_of_mem g p f hqsrc'] at hq
    simpa only [ψ] using hq
  have hvball : ψ q ∈ Metric.closedBall (0 : E) f.rOut := by
    have hv : ψ q ∈ Function.support f := by
      simpa only [Function.mem_support] using hfne
    rw [f.support_eq] at hv
    exact Metric.ball_subset_closedBall hv
  refine ⟨ψ q, hvball, ?_⟩
  exact ψ.toPartialEquiv.left_inv hqsrc

omit [NeZero (Module.finrank Real E)] in
theorem normalBump_source (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E))
    (hr : f.rOut < expMapC2Radius (I := I) g p) :
    tsupport (normalBump g p f) ⊆ (normalChartAt (I := I) g p).source := by
  let ψ := normalChartAt (I := I) g p
  intro q hq
  obtain ⟨v, hv, rfl⟩ := normalBump_tsupport g p f hr hq
  apply ψ.map_target
  rw [Metric.mem_closedBall, dist_zero_right] at hv
  exact ball_subset_normalChartAt_target (I := I) g p (hv.trans_lt hr)

omit [NeZero (Module.finrank Real E)] in
theorem normalBump_contMDiff (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : E))
    (hr : f.rOut < expMapC2Radius (I := I) g p) :
    ContMDiff I 𝓘(Real) ∞ (normalBump g p f) := by
  let ψ := normalChartAt (I := I) g p
  refine contMDiff_of_tsupport fun q hq => ?_
  have hqsrc : q ∈ ψ.source := normalBump_source g p f hr hq
  have heq : Set.EqOn (normalBump g p f) (fun y => f (ψ y)) ψ.source := by
    intro y hy
    have hy' : y ∈ (normalChartAt (I := I) g p).source := by
      simpa only [ψ] using hy
    simpa only [ψ] using normalBump_of_mem g p f hy'
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (heq.eventuallyEq_of_mem (ψ.open_source.mem_nhds hqsrc))
  obtain ⟨v, hv, hqv⟩ := normalBump_tsupport g p f hr hq
  have hvnorm : ‖v‖ < expMapC2Radius (I := I) g p := by
    rw [Metric.mem_closedBall, dist_zero_right] at hv
    exact hv.trans_lt hr
  have hvtgt : v ∈ ψ.target := by
    exact ball_subset_normalChartAt_target (I := I) g p hvnorm
  have hsymm : ψ.symm v =
      expMap (I := I) g p (show TangentSpace I p from v) := by
    simpa only [ψ] using normalChartAt_symm_apply (I := I) g p hvtgt
  have hqexp : q = expMap (I := I) g p (show TangentSpace I p from v) :=
    hqv.symm.trans hsymm
  have hchart := normal_chart_at_cont_mdiff_at_infty (I := I) g p hvnorm
  rw [← hqexp] at hchart
  exact f.contDiffAt.contMDiffAt.comp q hchart

noncomputable def quadNormal (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : Real)) : M → Real :=
  (normalChartAt (I := I) g p).source.indicator fun q =>
    f (g.inner p (normalChartAt (I := I) g p q)
      (normalChartAt (I := I) g p q))

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem quadNormal_of_mem (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : Real)) {q : M}
    (hq : q ∈ (normalChartAt (I := I) g p).source) :
    quadNormal g p f q =
      f (g.inner p (normalChartAt (I := I) g p q)
        (normalChartAt (I := I) g p q)) := by
  unfold quadNormal
  exact indicator_of_mem hq _

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem quadNormal_of_notMem (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : Real)) {q : M}
    (hq : q ∉ (normalChartAt (I := I) g p).source) :
    quadNormal g p f q = 0 := by
  unfold quadNormal
  exact indicator_of_notMem hq _

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem quadNormal_mem_Icc (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : Real)) (q : M) :
    quadNormal g p f q ∈ Set.Icc (0 : Real) 1 := by
  by_cases hq : q ∈ (normalChartAt (I := I) g p).source
  · rw [quadNormal_of_mem g p f hq]
    exact ⟨f.nonneg, f.le_one⟩
  · rw [quadNormal_of_notMem g p f hq]
    exact ⟨le_rfl, zero_le_one⟩

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem quadNormal_one (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : Real)) {q : M}
    (hq : q ∈ (normalChartAt (I := I) g p).source)
    (hinner : g.inner p (normalChartAt (I := I) g p q)
      (normalChartAt (I := I) g p q) ∈ Metric.closedBall (0 : Real) f.rIn) :
    quadNormal g p f q = 1 := by
  rw [quadNormal_of_mem g p f hq]
  exact f.one_of_mem_closedBall hinner

theorem quadNormal_tsupport (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : Real))
    (hr : Real.sqrt f.rOut < metricCoerciveExpRadius (I := I) g p) :
    tsupport (quadNormal g p f) ⊆
      (normalChartAt (I := I) g p).symm ''
        {v : E | g.inner p v v ≤ f.rOut} := by
  let ψ := normalChartAt (I := I) g p
  let K : Set E := {v : E | g.inner p v v ≤ f.rOut}
  change tsupport (quadNormal g p f) ⊆ ψ.symm '' K
  have hquad : Continuous (fun v : E => g.inner p v v) :=
    (g.inner p).continuous.clm_apply continuous_id
  have hKclosed : IsClosed K := by
    exact isClosed_le hquad continuous_const
  have hKtgt : K ⊆ ψ.target := by
    intro v hv
    have hsqrt : Real.sqrt (g.inner p v v) < metricCoerciveExpRadius (I := I) g p :=
      (Real.sqrt_le_sqrt hv).trans_lt hr
    have hvnorm : ‖v‖ < expMapC2Radius (I := I) g p :=
      norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := I) g p hsqrt
    simpa only [ψ] using ball_subset_normalChartAt_target (I := I) g p hvnorm
  have hKbounded : Bornology.IsBounded K := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨expMapC2Radius (I := I) g p, fun v hv => ?_⟩
    have hsqrt : Real.sqrt (g.inner p v v) < metricCoerciveExpRadius (I := I) g p :=
      (Real.sqrt_le_sqrt hv).trans_lt hr
    exact (norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := I) g p hsqrt).le
  have hKcompact : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded hKclosed hKbounded
  have himage : IsCompact (ψ.symm '' K) := by
    refine hKcompact.image_of_continuousOn ?_
    have hcont : ContinuousOn ψ.symm ψ.target := by
      simpa only [ψ] using
        (normalChartAt_symm_contMDiffOn (I := I) g p).continuousOn
    exact hcont.mono hKtgt
  apply closure_minimal ?_ himage.isClosed
  intro q hq
  rw [Function.mem_support] at hq
  have hqsrc : q ∈ ψ.source := by
    by_contra hnot
    have hnot' : q ∉ (normalChartAt (I := I) g p).source := by
      simpa only [ψ] using hnot
    exact hq (quadNormal_of_notMem g p f hnot')
  have hfne : f (g.inner p (ψ q) (ψ q)) ≠ 0 := by
    have hqsrc' : q ∈ (normalChartAt (I := I) g p).source := by
      simpa only [ψ] using hqsrc
    rw [quadNormal_of_mem g p f hqsrc'] at hq
    simpa only [ψ] using hq
  have hvK : ψ q ∈ K := by
    have hv : g.inner p (ψ q) (ψ q) ∈ Function.support f := by
      simpa only [Function.mem_support] using hfne
    rw [f.support_eq] at hv
    have hv' := Metric.ball_subset_closedBall hv
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hv'
    exact (le_abs_self _).trans hv'
  refine ⟨ψ q, hvK, ?_⟩
  exact ψ.toPartialEquiv.left_inv hqsrc

theorem quadNormal_contMDiff (g : SmoothRiemannianMetric I M) (p : M)
    (f : ContDiffBump (0 : Real))
    (hr : Real.sqrt f.rOut < metricCoerciveExpRadius (I := I) g p) :
    ContMDiff I (modelWithCornersSelf Real Real) ∞ (quadNormal g p f) := by
  let ψ := normalChartAt (I := I) g p
  refine contMDiff_of_tsupport fun q hq => ?_
  obtain ⟨v, hv, hqv⟩ := quadNormal_tsupport g p f hr hq
  have hsqrt : Real.sqrt (g.inner p v v) < metricCoerciveExpRadius (I := I) g p :=
    (Real.sqrt_le_sqrt hv).trans_lt hr
  have hvnorm : ‖v‖ < expMapC2Radius (I := I) g p :=
    norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := I) g p hsqrt
  have hvtgt : v ∈ ψ.target := by
    simpa only [ψ] using ball_subset_normalChartAt_target (I := I) g p hvnorm
  have hqsrc : q ∈ ψ.source := by
    rw [← hqv]
    exact ψ.map_target hvtgt
  have heq : Set.EqOn (quadNormal g p f)
      (fun y => f (g.inner p (ψ y) (ψ y))) ψ.source := by
    intro y hy
    have hy' : y ∈ (normalChartAt (I := I) g p).source := by
      simpa only [ψ] using hy
    simpa only [ψ] using quadNormal_of_mem g p f hy'
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (heq.eventuallyEq_of_mem (ψ.open_source.mem_nhds hqsrc))
  have hsymm : ψ.symm v =
      expMap (I := I) g p (show TangentSpace I p from v) := by
    simpa only [ψ] using normalChartAt_symm_apply (I := I) g p hvtgt
  have hqexp : q = expMap (I := I) g p (show TangentSpace I p from v) :=
    hqv.symm.trans hsymm
  have hchart := normal_chart_at_cont_mdiff_at_infty (I := I) g p hvnorm
  rw [← hqexp] at hchart
  have hscalar : ContDiff Real ∞ (fun w : E => f (g.inner p w w)) :=
    f.contDiff.comp ((g.inner p).contDiff.clm_apply contDiff_id)
  exact hscalar.contDiffAt.contMDiffAt.comp q hchart

section NormalRaw

variable {ι : Type*} [DecidableEq ι]

noncomputable def normalRaw (g : SmoothRiemannianMetric I M) (p : ι → M)
    (cut : ContDiffBump (0 : E)) (f : ι → ContDiffBump (0 : E))
    (i0 i : ι) (q : M) : Real :=
  if i = i0 then normalBump g (p i0) (f i0) q
  else (1 - normalBump g (p i0) cut q) * normalBump g (p i) (f i) q

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
@[simp] theorem normalRaw_same (g : SmoothRiemannianMetric I M) (p : ι → M)
    (cut : ContDiffBump (0 : E)) (f : ι → ContDiffBump (0 : E)) (i0 : ι) :
    normalRaw g p cut f i0 i0 = normalBump g (p i0) (f i0) := by
  funext q
  rw [normalRaw, ite_eq_left rfl]

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalRaw_of_ne (g : SmoothRiemannianMetric I M) (p : ι → M)
    (cut : ContDiffBump (0 : E)) (f : ι → ContDiffBump (0 : E)) (i0 i : ι)
    (hi : i ≠ i0) :
    normalRaw g p cut f i0 i = fun q =>
      (1 - normalBump g (p i0) cut q) * normalBump g (p i) (f i) q := by
  funext q
  rw [normalRaw, ite_eq_right hi]

omit [NeZero (Module.finrank Real E)] in
theorem normalRaw_contMDiff (g : SmoothRiemannianMetric I M) (p : ι → M)
    (cut : ContDiffBump (0 : E)) (f : ι → ContDiffBump (0 : E)) (i0 i : ι)
    (hcut : cut.rOut < expMapC2Radius (I := I) g (p i0))
    (hf : ∀ j, (f j).rOut < expMapC2Radius (I := I) g (p j)) :
    ContMDiff I 𝓘(Real) ∞ (normalRaw g p cut f i0 i) := by
  by_cases hi : i = i0
  · subst i
    rw [normalRaw_same]
    exact normalBump_contMDiff g (p i0) (f i0) (hf i0)
  · rw [normalRaw_of_ne g p cut f i0 i hi]
    exact (contMDiff_const.sub (normalBump_contMDiff g (p i0) cut hcut)).mul
      (normalBump_contMDiff g (p i) (f i) (hf i))

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalRaw_nonneg (g : SmoothRiemannianMetric I M) (p : ι → M)
    (cut : ContDiffBump (0 : E)) (f : ι → ContDiffBump (0 : E))
    (i0 i : ι) (q : M) : 0 ≤ normalRaw g p cut f i0 i q := by
  by_cases hi : i = i0
  · subst i
    simpa only [normalRaw, ite_eq_left] using (normalBump_mem_Icc g (p i0) (f i0) q).1
  · rw [normalRaw, ite_eq_right hi]
    exact mul_nonneg (sub_nonneg.mpr (normalBump_mem_Icc g (p i0) cut q).2)
      (normalBump_mem_Icc g (p i) (f i) q).1

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalRaw_tsupport (g : SmoothRiemannianMetric I M) (p : ι → M)
    (cut : ContDiffBump (0 : E)) (f : ι → ContDiffBump (0 : E))
    (i0 i : ι) :
    tsupport (normalRaw g p cut f i0 i) ⊆ tsupport (normalBump g (p i) (f i)) := by
  by_cases hi : i = i0
  · subst i
    rw [normalRaw_same]
  · rw [normalRaw_of_ne g p cut f i0 i hi]
    exact (tsupport_mul_subset_right :
      tsupport (fun q : M =>
        (1 - normalBump g (p i0) cut q) * normalBump g (p i) (f i) q) ⊆
      tsupport (normalBump g (p i) (f i)))

omit [T2Space M] in
omit [NeZero (Module.finrank Real E)] in
theorem normalRaw_normalChart_apply (g : SmoothRiemannianMetric I M) (p : ι → M)
    (cut : ContDiffBump (0 : E)) (f : ι → ContDiffBump (0 : E))
    (i0 β i : ι) {z : E}
    (hsrc : ∀ j, (normalChartAt (I := I) g (p β)).symm z ∈
      (normalChartAt (I := I) g (p j)).source) :
    normalRaw g p cut f i0 i ((normalChartAt (I := I) g (p β)).symm z) =
      if i = i0 then
        f i0 (normalChartAt (I := I) g (p i0)
          ((normalChartAt (I := I) g (p β)).symm z))
      else
        (1 - cut (normalChartAt (I := I) g (p i0)
          ((normalChartAt (I := I) g (p β)).symm z))) *
        f i (normalChartAt (I := I) g (p i)
          ((normalChartAt (I := I) g (p β)).symm z)) := by
  by_cases hi : i = i0
  · subst i
    rw [normalRaw, ite_eq_left rfl, ite_eq_left rfl,
      normalBump_of_mem g (p i0) (f i0) (hsrc i0)]
  · rw [normalRaw, ite_eq_right hi, ite_eq_right hi,
      normalBump_of_mem g (p i0) cut (hsrc i0),
      normalBump_of_mem g (p i) (f i) (hsrc i)]

end NormalRaw

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/Partition/NormalBump.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/AtomWeights/Basic.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

noncomputable def gluingBump (lam : Real) (hlam : 0 < lam) : ContDiffBump (0 : Real) where
  rIn := (3 * lam) ^ 2
  rOut := (7 * lam / 2) ^ 2
  rIn_pos := sq_pos_of_pos (by positivity)
  rIn_lt_rOut := by nlinarith

@[simp] theorem gluing_bump_inner_radius (lam : Real) (hlam : 0 < lam) :
    (gluingBump lam hlam).rIn = (3 * lam) ^ 2 := rfl

@[simp] theorem gluing_bump_outer_radius (lam : Real) (hlam : 0 < lam) :
    (gluingBump lam hlam).rOut = (7 * lam / 2) ^ 2 := rfl

theorem gluing_bump_sqrt_outer_radius (lam : Real) (hlam : 0 < lam) :
    Real.sqrt (gluingBump lam hlam).rOut = 7 * lam / 2 := by
  rw [gluing_bump_outer_radius, Real.sqrt_sq_eq_abs, abs_of_pos]
  positivity

theorem gluing_bump_outer_radius_lt (lam : Real) (hlam : 0 < lam) :
    Real.sqrt (gluingBump lam hlam).rOut < 4 * lam := by
  rw [gluing_bump_sqrt_outer_radius lam hlam]
  linarith

noncomputable def gluingAtom
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (p : Y.M)
    (lam : Real) (hlam : 0 < lam) : Y.M → Real :=
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space Y.M := Y.t2
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  quadNormal Y.metric p (gluingBump lam hlam)

omit [NeZero (Module.finrank ℝ E)] in
theorem gluing_atom_mem_Icc
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (p : Y.M)
    (lam : Real) (hlam : 0 < lam) (q : Y.M) :
    gluingAtom Y p lam hlam q ∈ Set.Icc (0 : Real) 1 := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact quadNormal_mem_Icc Y.metric p (gluingBump lam hlam) q

omit [NeZero (Module.finrank ℝ E)] in
theorem gluing_atom_nonneg
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (p : Y.M)
    (lam : Real) (hlam : 0 < lam) (q : Y.M) :
    0 ≤ gluingAtom Y p lam hlam q :=
  (gluing_atom_mem_Icc Y p lam hlam q).1

theorem gluing_atom_mem_ball
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (P : ProperMetricOn (I := I) Y) {p q : Y.M}
    (lam : Real) (hlam : 0 < lam)
    (hR :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      4 * lam < metricCoerciveExpRadius (I := I) Y.metric p)
    (hq : gluingAtom Y p lam hlam q ≠ 0) :
    letI : MetricSpace Y.M := P.ms
    q ∈ Metric.ball p (4 * lam) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := P.ms
  have hsupp : q ∈ Function.support
      (quadNormal Y.metric p (gluingBump lam hlam)) := by
    rw [Function.mem_support]
    simpa only [gluingAtom] using hq
  obtain ⟨v, hv, hqv⟩ := quadNormal_tsupport Y.metric p
    (gluingBump lam hlam) ((gluing_bump_outer_radius_lt lam hlam).trans hR)
    (subset_tsupport _ hsupp)
  have hsqrt_lt : Real.sqrt (Y.metric.inner p v v) < 4 * lam :=
    (Real.sqrt_le_sqrt hv).trans_lt (gluing_bump_outer_radius_lt lam hlam)
  have hsmall : Real.sqrt (Y.metric.inner p v v) <
      metricCoerciveExpRadius (I := I) Y.metric p := hsqrt_lt.trans hR
  have hvnorm : ‖v‖ < expMapC2Radius (I := I) Y.metric p :=
    norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := I) Y.metric p hsmall
  have hvtgt : v ∈ (normalChartAt (I := I) Y.metric p).target :=
    ball_subset_normalChartAt_target (I := I) Y.metric p hvnorm
  have hsymm : (normalChartAt (I := I) Y.metric p).symm v =
      expMap (I := I) Y.metric p (show TangentSpace I p from v) :=
    normalChartAt_symm_apply (I := I) Y.metric p hvtgt
  have hqexp : q =
      expMap (I := I) Y.metric p (show TangentSpace I p from v) :=
    hqv.symm.trans hsymm
  have hdist_eq : dist p q = Real.sqrt (Y.metric.inner p v v) := by
    rw [hqexp]
    exact properExpDist (I := I) Y P p hsmall
  rw [Metric.mem_ball, dist_comm, hdist_eq]
  exact hsqrt_lt

theorem gluing_atom_eq_dist
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (P : ProperMetricOn (I := I) Y) {p q : Y.M}
    (lam : Real) (hlam : 0 < lam)
    (hR :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      4 * lam < metricCoerciveExpRadius (I := I) Y.metric p) :
    letI : MetricSpace Y.M := P.ms
    gluingAtom Y p lam hlam q =
      gluingBump lam hlam ((dist p q) ^ 2) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := P.ms
  have hlocal (hdist : dist p q < 4 * lam) :
      gluingAtom Y p lam hlam q =
        gluingBump lam hlam ((dist p q) ^ 2) := by
    obtain ⟨v, hvtgt, _hvdom, hvlen, hqexp⟩ :=
      properBallNormal (I := I) Y P hR (by
        rw [Metric.mem_ball, dist_comm]
        exact hdist)
    let ψ := normalChartAt (I := I) Y.metric p
    have hsymm : ψ.symm v =
        expMap (I := I) Y.metric p (show TangentSpace I p from v) := by
      simpa only [ψ] using
        normalChartAt_symm_apply (I := I) Y.metric p hvtgt
    have hqSymm : q = ψ.symm v := hqexp.trans hsymm.symm
    have hqsrc : q ∈ ψ.source := by
      rw [hqSymm]
      exact ψ.symm.map_source hvtgt
    have hchart : ψ q = v := by
      rw [hqSymm]
      exact ψ.toPartialEquiv.right_inv hvtgt
    have hquad_nonneg : 0 ≤ Y.metric.inner p v v := by
      exact (mul_nonneg
        (metricCoerciveConst_pos (I := I) Y.metric p).le
        (sq_nonneg ‖v‖)).trans
          (metricCoerciveConst_le (I := I) Y.metric p v)
    rw [gluingAtom, quadNormal_of_mem Y.metric p
      (gluingBump lam hlam) (by simpa only [ψ] using hqsrc)]
    rw [show normalChartAt (I := I) Y.metric p q = v by
      simpa only [ψ] using hchart]
    congr 1
    calc
      Y.metric.inner p v v =
          (Real.sqrt (Y.metric.inner p v v)) ^ 2 :=
        (Real.sq_sqrt hquad_nonneg).symm
      _ = (dist p q) ^ 2 := by rw [hvlen]
  by_cases hq : gluingAtom Y p lam hlam q = 0
  · by_cases hb : gluingBump lam hlam ((dist p q) ^ 2) = 0
    · exact hq.trans hb.symm
    · have hsupp : (dist p q) ^ 2 ∈
          Function.support (gluingBump lam hlam) := by
        simpa only [Function.mem_support] using hb
      rw [(gluingBump lam hlam).support_eq, Metric.mem_ball,
        dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (dist p q)), gluing_bump_outer_radius] at hsupp
      have hdist : dist p q < 4 * lam := by
        have hdist0 : 0 ≤ dist p q := dist_nonneg
        nlinarith
      exact False.elim (hb ((hlocal hdist).symm.trans hq))
  · have hmem := gluing_atom_mem_ball (I := I) Y P lam hlam hR hq
    have hdist : dist p q < 4 * lam := by
      simpa only [Metric.mem_ball, dist_comm] using hmem
    exact hlocal hdist

variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

noncomputable def seqAtom (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : 0 < D) (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (k : Nat)
    (gamma : Fin (pb.A r)) : (X.obj (L.φ k)).M → Real :=
  match seqCenter hd D P (L.φ k) (gamma : Nat) with
  | none => 0
  | some c => by
      letI : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
      exact fun q =>
        gluingBump (L.lamInf (gamma : Nat))
          (hd.lambda_pos hD (L.rInf (gamma : Nat))) ((dist c q) ^ 2)


@[simp] theorem seqAtom_subseq (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : 0 < D) (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) (k : Nat) (gamma : Fin (pb.A r)) :
    seqAtom hd hD P (L.subseq hψ) pb r k gamma =
      seqAtom hd hD P L pb r (ψ k) gamma := by
  funext y
  unfold seqAtom
  simp only [NetLimitData.subseq_phi, NetLimitData.subseq_lamInf,
    Function.comp_apply]
  cases hcenter : seqCenter hd D P (L.φ (ψ k)) (gamma : Nat) with
  | none => rfl
  | some c => congr 2


@[simp] theorem seqAtom_none (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : 0 < D) (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (k : Nat)
    (gamma : Fin (pb.A r))
    (hc : seqCenter hd D P (L.φ k) (gamma : Nat) = none) :
    seqAtom hd hD P L pb r k gamma = 0 := by
  simp [seqAtom, hc]


theorem seqAtom_some (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : 0 < D) (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (k : Nat)
    (gamma : Fin (pb.A r)) {c : (X.obj (L.φ k)).M}
    (hc : seqCenter hd D P (L.φ k) (gamma : Nat) = some c) :
    letI : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
    seqAtom hd hD P L pb r k gamma = fun q =>
      gluingBump (L.lamInf (gamma : Nat))
        (hd.lambda_pos hD (L.rInf (gamma : Nat))) ((dist c q) ^ 2) := by
  let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
  simp [seqAtom, hc]

theorem seqAtom_contMDiff (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : 0 < D) (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (k : Nat)
    (hgp : ExponentialRadiusScaleAt (I := I) hd D P L pb r k) (gamma : Fin (pb.A r)) :
    letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    letI : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    ContMDiff I (modelWithCornersSelf Real Real) ∞
      (seqAtom hd hD P L pb r k gamma) := by
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  cases hc : seqCenter hd D P (L.φ k) (gamma : Nat) with
  | none =>
      rw [seqAtom_none hd hD P L pb r k gamma hc]
      exact contMDiff_const
  | some c =>
      let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
      let lam := L.lamInf (gamma : Nat)
      let hlam := hd.lambda_pos hD (L.rInf (gamma : Nat))
      have hR : 4 * lam <
          metricCoerciveExpRadius (I := I) (X.obj (L.φ k)).metric c := by
        simpa only [lam] using hgp gamma c hc
      have heq :
          (fun q => gluingBump lam hlam ((dist c q) ^ 2)) =
            gluingAtom (X.obj (L.φ k)) c lam hlam := by
        funext q
        exact (gluing_atom_eq_dist (I := I)
          (X.obj (L.φ k)) (P (L.φ k)) lam hlam hR).symm
      rw [seqAtom_some hd hD P L pb r k gamma hc]
      rw [heq]
      simpa only [gluingAtom] using
        quadNormal_contMDiff (X.obj (L.φ k)).metric c
          (gluingBump lam hlam) ((gluing_bump_outer_radius_lt lam hlam).trans hR)


theorem seqAtom_Icc (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : 0 < D) (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (k : Nat)
    (gamma : Fin (pb.A r)) (q : (X.obj (L.φ k)).M) :
    seqAtom hd hD P L pb r k gamma q ∈ Set.Icc (0 : Real) 1 := by
  cases hc : seqCenter hd D P (L.φ k) (gamma : Nat) with
  | none => simp [seqAtom, hc]
  | some c =>
      let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
      rw [seqAtom_some hd hD P L pb r k gamma hc]
      exact ⟨(gluingBump _ _).nonneg, (gluingBump _ _).le_one⟩

theorem seqAtom_nonneg (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : 0 < D) (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (k : Nat)
    (gamma : Fin (pb.A r)) (q : (X.obj (L.φ k)).M) :
    0 ≤ seqAtom hd hD P L pb r k gamma q :=
  (seqAtom_Icc hd hD P L pb r k gamma q).1


theorem seqAtom_one (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : 0 < D) (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (k : Nat)
    (gamma : Fin (pb.A r)) {q : (X.obj (L.φ k)).M}
    (hq : q ∈ L.innerBall hd D P pb r k gamma) :
    seqAtom hd hD P L pb r k gamma q = 1 := by
  cases hc : seqCenter hd D P (L.φ k) (gamma : Nat) with
  | none =>
      simp [NetLimitData.innerBall, hc] at hq
  | some c =>
      let lam := L.lamInf (gamma : Nat)
      have hlam : 0 < lam := hd.lambda_pos hD (L.rInf (gamma : Nat))
      let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
      have hdist_lt : dist c q < 3 * lam := by
        simpa only [NetLimitData.innerBall, hc, Metric.mem_ball, dist_comm] using hq
      rw [seqAtom_some hd hD P L pb r k gamma hc]
      apply (gluingBump lam hlam).one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (dist c q)), gluing_bump_inner_radius]
      exact (sq_le_sq₀ dist_nonneg (by positivity)).2 hdist_lt.le

theorem seqAtom_mem_hat (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : 0 < D) (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (k : Nat)
    (gamma : Fin (pb.A r)) {q : (X.obj (L.φ k)).M}
    (hq : seqAtom hd hD P L pb r k gamma q ≠ 0) :
    q ∈ L.hatBall hd D P pb r k gamma := by
  cases hc : seqCenter hd D P (L.φ k) (gamma : Nat) with
  | none =>
      exact False.elim (hq (by simp [seqAtom, hc]))
  | some c =>
      let lam := L.lamInf (gamma : Nat)
      have hlam : 0 < lam := hd.lambda_pos hD (L.rInf (gamma : Nat))
      let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
      have hsupp : (dist c q) ^ 2 ∈
          Function.support (gluingBump lam hlam) := by
        rw [Function.mem_support]
        simpa [seqAtom, hc, lam] using hq
      rw [(gluingBump lam hlam).support_eq, Metric.mem_ball,
        dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (dist c q)),
        gluing_bump_outer_radius] at hsupp
      simp only [NetLimitData.hatBall, hc, Metric.mem_ball]
      rw [dist_comm]
      have hdist0 : 0 ≤ dist c q := dist_nonneg
      nlinarith

theorem seqWeights_weightDataOn (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : 0 < D) (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (k : Nat)
    (i0 : Fin (pb.A r))
    {s : Set (X.obj (L.φ k)).M}
    (hcover : s ⊆ ⋃ gamma : Fin (pb.A r), L.innerBall hd D P pb r k gamma) :
    centerAverage.WeightDataOn s
      (fun gamma : Fin (pb.A r) => L.hatBall hd D P pb r k gamma)
      (rawWeights
        (cutRaw (seqAtom hd hD P L pb r k i0)
          (seqAtom hd hD P L pb r k) i0)) := by
  apply cutWeights_weightDataOn
  · intro x _hx
    exact seqAtom_Icc hd hD P L pb r k i0 x
  · intro x _hx gamma
    exact seqAtom_nonneg hd hD P L pb r k gamma x
  · intro x hx
    obtain ⟨gamma, hgamma⟩ := Set.mem_iUnion.mp (hcover hx)
    refine ⟨gamma, ?_⟩
    rw [seqAtom_one hd hD P L pb r k gamma hgamma]
    exact zero_lt_one
  · intro x _hx hne
    exact lt_of_le_of_ne (seqAtom_nonneg hd hD P L pb r k i0 x) (Ne.symm hne)
  · intro x _hx gamma hne
    exact seqAtom_mem_hat hd hD P L pb r k gamma hne

theorem seqWeights_ev (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : 0 < D) (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (hre : hd.RealizesDistance) (pb : hd.PackingBound D)
    (r : Real) (i0 : Fin (pb.A r)) :
    ∀ᶠ k in Filter.atTop,
      centerAverage.WeightDataOn (L.hatSourceBall hd P r k)
        (fun gamma : Fin (pb.A r) => L.hatBall hd D P pb r k gamma)
        (rawWeights
          (cutRaw (seqAtom hd hD P L pb r k i0)
            (seqAtom hd hD P L pb r k) i0)) := by
  filter_upwards [L.innerBall_cover hd hD P hre pb r] with k hcover
  exact seqWeights_weightDataOn hd hD P L pb r k i0 hcover


private theorem packA_pos (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hre : hd.RealizesDistance) (pb : hd.PackingBound D) {r : Real} (hr : 0 ≤ r) :
    0 < pb.A r := by
  let O := (X.obj 0).basepoint
  have hself : hd.dist 0 O O = 0 := by
    have hz : ENNReal.ofReal (hd.dist 0 O O) = 0 := by
      let : EMetricSpace (X.obj 0).M := (X.obj 0).emetricSpace
      rw [← hre.edist_eq 0 O O, edist_self]
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hz) (hre.dist_nonneg 0 O O)
  have hcard := pb.card_le 0 r ({O} : Finset (X.obj 0).M) (by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst x
    change hd.dist 0 O O ≤ r
    simpa only [hself] using hr) (by
      intro x hx y hy hxy
      rw [Finset.mem_singleton] at hx hy
      exact False.elim (hxy (hx.trans hy.symm)))
  simpa only [Finset.card_singleton, Nat.succ_le_iff] using hcard

noncomputable def baseIndex (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hre : hd.RealizesDistance) (pb : hd.PackingBound D) {r : Real} (hr : 0 ≤ r) :
    Fin (pb.A r) :=
  ⟨0, packA_pos hd hre pb hr⟩


@[simp] theorem baseIndex_val (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hre : hd.RealizesDistance) (pb : hd.PackingBound D) {r : Real} (hr : 0 ≤ r) :
    (baseIndex hd hre pb hr : Nat) = 0 := rfl

theorem seqAtom_base (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : 0 < D) (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (hre : hd.RealizesDistance) (pb : hd.PackingBound D)
    {r : Real} (hr : 0 ≤ r) (k : Nat) :
    seqAtom hd hD P L pb r k (baseIndex hd hre pb hr)
        (X.obj (L.φ k)).basepoint = 1 := by
  apply seqAtom_one hd hD P L pb r k
  let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
  simp only [NetLimitData.innerBall, baseIndex_val, seqCenter_zero, Metric.mem_ball,
    dist_self]
  exact mul_pos (by norm_num) (hd.lambda_pos hD (L.rInf 0))

theorem seqWeights_base (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : 0 < D) (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (hre : hd.RealizesDistance) (pb : hd.PackingBound D)
    {r : Real} (hr : 0 ≤ r) (k : Nat) :
    let i0 := baseIndex hd hre pb hr
    let num := cutRaw (seqAtom hd hD P L pb r k i0)
      (seqAtom hd hD P L pb r k) i0
    rawWeights num (X.obj (L.φ k)).basepoint i0 = 1 ∧
      ∀ j, j ≠ i0 → rawWeights num (X.obj (L.φ k)).basepoint j = 0 := by
  dsimp only
  have hbase := seqAtom_base hd hD P L hre pb hr k
  have hdelta := cutRaw_delta
    (cut := seqAtom hd hD P L pb r k (baseIndex hd hre pb hr))
    (a := seqAtom hd hD P L pb r k) (i0 := baseIndex hd hre pb hr)
    (x := (X.obj (L.φ k)).basepoint) hbase
  apply rawWeights_delta (baseIndex hd hre pb hr) hdelta.2
  rw [hdelta.1, hbase]
  exact one_ne_zero

theorem seqWeights_zero_ev (hd : InjectivityRadiusDecay (I := I) X) {D : Real}
    (hD : 0 < D) (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (hre : hd.RealizesDistance) (pb : hd.PackingBound D)
    {r : Real} (hr : 0 ≤ r) :
    ∀ᶠ k in Filter.atTop,
      centerAverage.WeightDataOn (L.hatSourceBall hd P r k)
        (fun gamma : Fin (pb.A r) => L.hatBall hd D P pb r k gamma)
        (rawWeights
          (cutRaw (seqAtom hd hD P L pb r k (baseIndex hd hre pb hr))
            (seqAtom hd hD P L pb r k) (baseIndex hd hre pb hr))) :=
  seqWeights_ev hd hD P L hre pb r (baseIndex hd hre pb hr)

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/AtomWeights/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Average/Weights/Convergence.lean ======
section


set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff Topology

namespace DifferentialGeometry
namespace CheegerGromovCompactness

universe uX

variable {E' : Type uX} [NormedAddCommGroup E'] [NormedSpace Real E']

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem normWeights_contDiffOn {U : Set E'} {num : ι → E' → Real}
    (hnum : ∀ i, ContDiffOn Real (∞ : WithTop ℕ∞) (num i) U)
    (hne : ∀ x ∈ U, (∑ j, num j x) ≠ 0) (i : ι) :
    ContDiffOn Real (∞ : WithTop ℕ∞) (normWeights num i) U :=
  (hnum i).div (ContDiffOn.sum fun j _ => hnum j) hne

omit [DecidableEq ι] in
theorem normWeightsConvergence {U : Set E'} (hU : IsOpen U)
    {num : Nat → ι → E' → Real} {numinf : ι → E' → Real}
    {δ : Real} (hδ : 0 < δ)
    (hconv : ∀ i, MapCInfConvergenceOnCompacts U (fun k => num k i) (numinf i))
    (hc : ∀ k i, ContDiffOn Real (∞ : WithTop ℕ∞) (num k i) U)
    (hcinf : ∀ i, ContDiffOn Real (∞ : WithTop ℕ∞) (numinf i) U)
    (hlow : ∀ k, ∀ z ∈ U, δ < ∑ j, num k j z)
    (hlowinf : ∀ z ∈ U, δ < ∑ j, numinf j z) (i : ι) :
    MapCInfConvergenceOnCompacts U (fun k => normWeights (num k) i) (normWeights numinf i) := by
  have hpi := mapCInfConvergence_pi hU hconv (fun i k => hc k i) hcinf
  set Lsum : (ι → Real) →L[Real] Real := ∑ j : ι, ContinuousLinearMap.proj j with hLsum
  have hpic : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (fun z (j : ι) => num k j z) U :=
    fun k => contDiffOn_pi.mpr fun j => hc k j
  have hpiinfc : ContDiffOn Real (∞ : WithTop ℕ∞) (fun z (j : ι) => numinf j z) U :=
    contDiffOn_pi.mpr fun j => hcinf j
  have hsum0 := mapCInfConvergence_clm hU Lsum hpi hpic hpiinfc
  have hLapp : ∀ v : ι → Real, Lsum v = ∑ j, v j := by
    intro v
    rw [hLsum, sum_apply]
    exact Finset.sum_congr rfl fun j _ => ContinuousLinearMap.proj_apply j v
  have hsum : MapCInfConvergenceOnCompacts U (fun k z => ∑ j, num k j z)
      (fun z => ∑ j, numinf j z) := by
    refine hsum0.congr hU (fun k z _ => ?_) (fun z _ => ?_)
    · exact (hLapp (fun j => num k j z)).symm
    · exact (hLapp (fun j => numinf j z)).symm
  have hsumc : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (fun z => ∑ j, num k j z) U :=
    fun k => ContDiffOn.sum fun j _ => hc k j
  have hsuminfc : ContDiffOn Real (∞ : WithTop ℕ∞) (fun z => ∑ j, numinf j z) U :=
    ContDiffOn.sum fun j _ => hcinf j
  have hinv := mapCInfConvergence_inv hU hδ hsum hsumc hsuminfc hlow hlowinf
  have hinvc : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (fun z => (∑ j, num k j z)⁻¹) U :=
    fun k => (hsumc k).inv (fun z hz => ne_of_gt (lt_trans hδ (hlow k z hz)))
  have hinvinfc : ContDiffOn Real (∞ : WithTop ℕ∞) (fun z => (∑ j, numinf j z)⁻¹) U :=
    hsuminfc.inv (fun z hz => ne_of_gt (lt_trans hδ (hlowinf z hz)))
  have hmul := mapCInfConvergence_mul hU (hconv i) hinv
    (fun k => hc k i) (hcinf i) hinvc hinvinfc
  refine hmul.congr hU (fun k z _ => ?_) (fun z _ => ?_) <;>
    simp [normWeights, div_eq_mul_inv]

variable {X : Type uX} [NormedAddCommGroup X] [NormedSpace Real X]

omit [Fintype ι] in
theorem cutRaw_contDiffOn {U : Set X} {a : ι -> X -> Real}
    (ha : forall i, ContDiffOn Real (∞ : WithTop ℕ∞) (a i) U)
    (i0 i : ι) :
    ContDiffOn Real (∞ : WithTop ℕ∞) (cutRaw (a i0) a i0 i) U := by
  by_cases hi : i = i0
  · subst i
    have heq : cutRaw (a i0) a i0 i0 = a i0 := by
      funext x
      exact cutRaw_same (a i0) a i0 x
    rw [heq]
    exact ha i0
  · have hkill : ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun x => (1 : Real) - a i0 x) U :=
      (contDiffOn_const (c := (1 : Real))).sub (ha i0)
    refine ContDiffOn.congr (hkill.mul (ha i)) ?_
    intro x _hx
    exact cutRaw_of_ne (a i0) a i0 i x hi

omit [Fintype ι] in
theorem cutRaw_convergence {U : Set X} (hU : IsOpen U)
    {a : Nat -> ι -> X -> Real} {ainf : ι -> X -> Real}
    (hconv : forall i, MapCInfConvergenceOnCompacts U (fun k => a k i) (ainf i))
    (hc : forall k i, ContDiffOn Real (∞ : WithTop ℕ∞) (a k i) U)
    (hcinf : forall i, ContDiffOn Real (∞ : WithTop ℕ∞) (ainf i) U)
    (i0 i : ι) :
    MapCInfConvergenceOnCompacts U
      (fun k => cutRaw (a k i0) (a k) i0 i)
      (cutRaw (ainf i0) ainf i0 i) := by
  by_cases hi : i = i0
  · subst i
    have hseq : (fun k => cutRaw (a k i0) (a k) i0 i0) =
        (fun k => a k i0) := by
      funext k x
      exact cutRaw_same (a k i0) (a k) i0 x
    have hinf : cutRaw (ainf i0) ainf i0 i0 = ainf i0 := by
      funext x
      exact cutRaw_same (ainf i0) ainf i0 x
    rw [hseq, hinf]
    exact hconv i0
  · let oneSub : Real -> Real := fun t => 1 - t
    have hone : ContDiff Real (∞ : WithTop ℕ∞) oneSub :=
      contDiff_const.sub contDiff_id
    have hkill := MapCInfConvergenceOnCompacts.comp_of_finiteDimensional
      hU isOpen_univ (hconv i0)
      (mapCInfConvergence_const (U := (Set.univ : Set Real)) oneSub)
      (fun k => hc k i0) (hcinf i0) (fun _ => hone.contDiffOn) hone.contDiffOn
      (Set.mapsTo_univ _ _) (fun _ => Set.mapsTo_univ _ _)
    have hmul := mapCInfConvergence_mul hU hkill (hconv i)
      (fun k => contDiffOn_const.sub (hc k i0)) (contDiffOn_const.sub (hcinf i0))
      (fun k => hc k i) (hcinf i)
    refine hmul.congr hU (fun k x _ => ?_) (fun x _ => ?_)
    · simp only [oneSub]
      exact cutRaw_of_ne (a k i0) (a k) i0 i x hi
    · simp only [oneSub]
      exact cutRaw_of_ne (ainf i0) ainf i0 i x hi

omit [DecidableEq ι] in
theorem rawWeights_convergence {U : Set X} (hU : IsOpen U)
    {num : Nat -> ι -> X -> Real} {numinf : ι -> X -> Real}
    {delta : Real} (hdelta : 0 < delta)
    (hconv : forall i, MapCInfConvergenceOnCompacts U (fun k => num k i) (numinf i))
    (hc : forall k i, ContDiffOn Real (∞ : WithTop ℕ∞) (num k i) U)
    (hcinf : forall i, ContDiffOn Real (∞ : WithTop ℕ∞) (numinf i) U)
    (hlow : forall k, forall z, z ∈ U -> delta < ∑ j, num k j z)
    (hlowinf : forall z, z ∈ U -> delta < ∑ j, numinf j z) (i : ι) :
    MapCInfConvergenceOnCompacts U
      (fun k z => rawWeights (num k) z i) (fun z => rawWeights numinf z i) := by
  change MapCInfConvergenceOnCompacts U
    (fun k => normWeights (num k) i) (normWeights numinf i)
  exact normWeightsConvergence hU hdelta hconv hc hcinf hlow hlowinf i

omit [NormedAddCommGroup X] [NormedSpace Real X] in
theorem cutRaw_sum_half {a : ι -> X -> Real} {i0 : ι} {x : X}
    (hbase : a i0 x ∈ Set.Icc (0 : Real) 1)
    (hnn : forall i, 0 <= a i x) (hcover : exists i, a i x = 1) :
    (1 / 2 : Real) <= ∑ i, cutRaw (a i0) a i0 i x := by
  have hrawnn : forall i, 0 <= cutRaw (a i0) a i0 i x :=
    fun i => cutRaw_nonneg hbase hnn i
  by_cases hhalf : (1 / 2 : Real) <= a i0 x
  · exact hhalf.trans (by
      simpa only [cutRaw_same] using
        (Finset.single_le_sum (fun j _ => hrawnn j) (Finset.mem_univ i0)))
  · obtain ⟨j, hj⟩ := hcover
    have hji : j ≠ i0 := by
      intro h
      subst j
      linarith
    have hjraw : (1 / 2 : Real) <= cutRaw (a i0) a i0 j x := by
      rw [cutRaw_of_ne (a i0) a i0 j x hji, hj, mul_one]
      linarith
    exact hjraw.trans
      (Finset.single_le_sum (fun q _ => hrawnn q) (Finset.mem_univ j))

theorem cutWeights_convergence {U : Set X} (hU : IsOpen U)
    {a : Nat -> ι -> X -> Real} {ainf : ι -> X -> Real}
    (hconv : forall i, MapCInfConvergenceOnCompacts U (fun k => a k i) (ainf i))
    (hc : forall k i, ContDiffOn Real (∞ : WithTop ℕ∞) (a k i) U)
    (hcinf : forall i, ContDiffOn Real (∞ : WithTop ℕ∞) (ainf i) U)
    (i0 : ι)
    (hbase : forall k z, z ∈ U -> a k i0 z ∈ Set.Icc (0 : Real) 1)
    (hnn : forall k z, z ∈ U -> forall i, 0 <= a k i z)
    (hcover : forall k z, z ∈ U -> exists i, a k i z = 1)
    (i : ι) :
    MapCInfConvergenceOnCompacts U
      (fun k z => rawWeights (cutRaw (a k i0) (a k) i0) z i)
      (fun z => rawWeights (cutRaw (ainf i0) ainf i0) z i) := by
  have hraw : forall j, MapCInfConvergenceOnCompacts U
      (fun k => cutRaw (a k i0) (a k) i0 j)
      (cutRaw (ainf i0) ainf i0 j) :=
    fun j => cutRaw_convergence hU hconv hc hcinf i0 j
  have hrawc : forall k j, ContDiffOn Real (∞ : WithTop ℕ∞)
      (cutRaw (a k i0) (a k) i0 j) U :=
    fun k j => cutRaw_contDiffOn (fun q => hc k q) i0 j
  have hrawcinf : forall j, ContDiffOn Real (∞ : WithTop ℕ∞)
      (cutRaw (ainf i0) ainf i0 j) U :=
    fun j => cutRaw_contDiffOn hcinf i0 j
  have hlow : forall k, forall z, z ∈ U ->
      (1 / 4 : Real) < ∑ j, cutRaw (a k i0) (a k) i0 j z := by
    intro k z hz
    have hhalf := cutRaw_sum_half (hbase k z hz) (hnn k z hz) (hcover k z hz)
    linarith
  have hlowinf : forall z, z ∈ U ->
      (1 / 4 : Real) < ∑ j, cutRaw (ainf i0) ainf i0 j z := by
    intro z hz
    have hsum : Filter.Tendsto
        (fun k => ∑ j, cutRaw (a k i0) (a k) i0 j z) Filter.atTop
        (nhds (∑ j, cutRaw (ainf i0) ainf i0 j z)) :=
      tendsto_finsetSum Finset.univ fun j _ => tendsto_of_cInf (hraw j) hz
    have hhalf : (1 / 2 : Real) <= ∑ j, cutRaw (ainf i0) ainf i0 j z :=
      ge_of_tendsto hsum (Filter.Eventually.of_forall fun k =>
        cutRaw_sum_half (hbase k z hz) (hnn k z hz) (hcover k z hz))
    linarith
  exact rawWeights_convergence hU (by norm_num : (0 : Real) < 1 / 4)
    hraw hrawc hrawcinf hlow hlowinf i


end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Average/Weights/Convergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Existence.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle
open scoped Manifold ContDiff BigOperators Topology

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MetricSpace M]
variable {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [PseudoMetricSpace N]

section Constructors

variable {M' : Type u} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
  [T2Space M'] [T2Space (TangentBundle I M')] [SigmaCompactSpace M']
  [ConnectedSpace M'] [T3Space M']


def MapMetricApproximationOn.ofBounds
    {N' : Type u} [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I ∞ N']
    (K : Set M') (eps : ℝ) (p : ℕ) (F : M' → N')
    (g : SmoothRiemannianMetric I M') (h : SmoothRiemannianMetric I N')
    (hpb : SmoothPullbackMetricTensor (I := I) F h)
    (heps : 0 < eps) (heps1 : eps < 1)
    (hsmooth : ContMDiffOn I I (∞ : WithTop ℕ∞) F K)
    (hc0 : ∀ x ∈ K, metricTensorErrorNorm (I := I) hpb.tensor g x ≤ eps)
    (hcov : ∀ a : ℕ, 1 ≤ a → a ≤ p → ∀ x ∈ K,
      tensor02CovDerivNormWith (I := I) a hpb.tensor g g x ≤ eps) :
    MapMetricApproximationOn (I := I) K eps p F g h where
  eps_pos := heps
  eps_lt_one := heps1
  smoothOn := hsmooth
  pullback := hpb.tensor
  pullback_apply := fun x _ v => hpb.tensor_apply x v
  c0_small := hc0
  cov_deriv_small := hcov

def MapMetricApproximationOn.ofZeroOrderBounds
    {N' : Type u} [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I ∞ N']
    (K : Set M') (eps : ℝ) (F : M' → N')
    (g : SmoothRiemannianMetric I M') (h : SmoothRiemannianMetric I N')
    (hpb : SmoothPullbackMetricTensor (I := I) F h)
    (heps : 0 < eps) (heps1 : eps < 1)
    (hsmooth : ContMDiffOn I I (∞ : WithTop ℕ∞) F K)
    (hc0 : ∀ x ∈ K, metricTensorErrorNorm (I := I) hpb.tensor g x ≤ eps) :
    MapMetricApproximationOn (I := I) K eps 0 F g h :=
  MapMetricApproximationOn.ofBounds K eps 0 F g h hpb heps heps1 hsmooth hc0
    (by intro a ha ha0 x hx; omega)

def PartialDiffeomorphMetricApproximation.ofBounds
    {N' : Type u} [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I ∞ N']
    [T2Space N'] (K : Set M') (eps : ℝ) (p : ℕ)
    (Φ : PartialDiffeomorph I I M' N' (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M') (h : SmoothRiemannianMetric I N')
    (hsub : K ⊆ Φ.source)
    (heps : 0 < eps) (heps1 : eps < 1)
    (hpbF : SmoothPullbackMetricTensor (I := I) (Φ : M' → N') h)
    (hsmoothF : ContMDiffOn I I (∞ : WithTop ℕ∞) (Φ : M' → N') K)
    (hc0F : ∀ x ∈ K, metricTensorErrorNorm (I := I) hpbF.tensor g x ≤ eps)
    (hcovF : ∀ a : ℕ, 1 ≤ a → a ≤ p → ∀ x ∈ K,
      tensor02CovDerivNormWith (I := I) a hpbF.tensor g g x ≤ eps)
    (hpbR : SmoothPullbackMetricTensor (I := I) (Φ.symm : N' → M') g)
    (hsmoothR : ContMDiffOn I I (∞ : WithTop ℕ∞) (Φ.symm : N' → M') ((Φ : M' → N') '' K))
    (hc0R : ∀ y ∈ (Φ : M' → N') '' K,
      metricTensorErrorNorm (I := I) hpbR.tensor h y ≤ eps)
    (hcovR : ∀ a : ℕ, 1 ≤ a → a ≤ p → ∀ y ∈ (Φ : M' → N') '' K,
      tensor02CovDerivNormWith (I := I) a hpbR.tensor h h y ≤ eps) :
    PartialDiffeomorphMetricApproximation (I := I) K eps p Φ g h where
  source_sub := hsub
  forward := MapMetricApproximationOn.ofBounds K eps p (Φ : M' → N') g h hpbF heps heps1
    hsmoothF hc0F hcovF
  reverse := MapMetricApproximationOn.ofBounds ((Φ : M' → N') '' K) eps p
    (Φ.symm : N' → M') h g hpbR heps heps1 hsmoothR hc0R hcovR

def PartialDiffeomorphMetricApproximation.ofZeroOrderBounds
    {N' : Type u} [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I ∞ N']
    [T2Space N'] (K : Set M') (eps : ℝ)
    (Φ : PartialDiffeomorph I I M' N' (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M') (h : SmoothRiemannianMetric I N')
    (hsub : K ⊆ Φ.source)
    (heps : 0 < eps) (heps1 : eps < 1)
    (hpbF : SmoothPullbackMetricTensor (I := I) (Φ : M' → N') h)
    (hsmoothF : ContMDiffOn I I (∞ : WithTop ℕ∞) (Φ : M' → N') K)
    (hc0F : ∀ x ∈ K, metricTensorErrorNorm (I := I) hpbF.tensor g x ≤ eps)
    (hpbR : SmoothPullbackMetricTensor (I := I) (Φ.symm : N' → M') g)
    (hsmoothR : ContMDiffOn I I (∞ : WithTop ℕ∞) (Φ.symm : N' → M') ((Φ : M' → N') '' K))
    (hc0R : ∀ y ∈ (Φ : M' → N') '' K,
      metricTensorErrorNorm (I := I) hpbR.tensor h y ≤ eps) :
    PartialDiffeomorphMetricApproximation (I := I) K eps 0 Φ g h where
  source_sub := hsub
  forward := MapMetricApproximationOn.ofZeroOrderBounds K eps (Φ : M' → N') g h
    hpbF heps heps1 hsmoothF hc0F
  reverse := MapMetricApproximationOn.ofZeroOrderBounds ((Φ : M' → N') '' K) eps
    (Φ.symm : N' → M') h g hpbR heps heps1 hsmoothR hc0R

end Constructors

section

open Set Manifold

variable {M'' : Type u} [TopologicalSpace M''] [ChartedSpace H M''] [IsManifold I ∞ M'']
  [T2Space M''] [T2Space (TangentBundle I M'')] [SigmaCompactSpace M'']
  [ConnectedSpace M''] [T3Space M'']
  [MetricSpace M''] [Nonempty M'']
variable {N'' : Type u} [TopologicalSpace N''] [ChartedSpace H N'']
  [nManifold : IsManifold I ∞ N'']
  [T2Space N''] [T2Space (TangentBundle I N'')] [SigmaCompactSpace N'']
  [ConnectedSpace N''] [T3Space N'']

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space (TangentBundle I M'')] [SigmaCompactSpace M''] [ConnectedSpace M''] [T3Space M'']
  [T2Space (TangentBundle I N'')] [SigmaCompactSpace N''] [ConnectedSpace N''] [T3Space N''] in
theorem exists_partial_diffeomorph_metric_approximation_of_bounds
    (g : SmoothRiemannianMetric I M'') (h : SmoothRiemannianMetric I N'')
    (Ok : M'') (Oℓ : N'') (r ε : ℝ) (p : ℕ) (U : Set M'')
    (hU : IsOpen U) (hOkU : Ok ∈ U) (hKU : Metric.closedBall Ok r ⊆ U)
    (F : M'' → N'')
    (hloc : IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞) F U)
    (hinj : Set.InjOn F U) (hbase : F Ok = Oℓ)
    (heps : 0 < ε) (heps1 : ε < 1)
    (hpbF : SmoothPullbackMetricTensor (I := I) F h)
    (hsmoothF : ContMDiffOn I I (∞ : WithTop ℕ∞) F (Metric.closedBall Ok r))
    (hc0F : ∀ x ∈ Metric.closedBall Ok r,
      metricTensorErrorNorm (I := I) hpbF.tensor g x ≤ ε)
    (hcovF : ∀ a : ℕ, 1 ≤ a → a ≤ p → ∀ x ∈ Metric.closedBall Ok r,
      tensor02CovDerivNormWith (I := I) a hpbF.tensor g g x ≤ ε)
    (hpbR : SmoothPullbackMetricTensor (I := I) (Function.invFunOn F U) g)
    (hsmoothR : ContMDiffOn I I (∞ : WithTop ℕ∞) (Function.invFunOn F U)
      (F '' Metric.closedBall Ok r))
    (hc0R : ∀ y ∈ F '' Metric.closedBall Ok r,
      metricTensorErrorNorm (I := I) hpbR.tensor h y ≤ ε)
    (hcovR : ∀ a : ℕ, 1 ≤ a → a ≤ p → ∀ y ∈ F '' Metric.closedBall Ok r,
      tensor02CovDerivNormWith (I := I) a hpbR.tensor h h y ≤ ε) :
    ∃ Phi : PartialDiffeomorph I I M'' N'' (∞ : WithTop ℕ∞),
      Metric.closedBall Ok r ⊆ Phi.source ∧
      Phi Ok = Oℓ ∧
      Nonempty (PartialDiffeomorphMetricApproximation (I := I) (Metric.closedBall Ok r) ε p Phi g h) := by
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) N'' := by
    change IsManifold I ∞ N''
    exact nManifold
  exact
    exists_partial_diffeomorph_metric_approximation g h Ok Oℓ r ε p U hU hOkU hKU F hloc
      hinj hbase
      (MapMetricApproximationOn.ofBounds (Metric.closedBall Ok r) ε p F g h hpbF heps heps1
        hsmoothF hc0F hcovF)
      (MapMetricApproximationOn.ofBounds (F '' Metric.closedBall Ok r) ε p
        (Function.invFunOn F U) h g hpbR heps heps1 hsmoothR hc0R hcovR)

omit [Module.Finite ℝ E] in
omit [T2Space (TangentBundle I M'')] [ConnectedSpace M''] [T3Space M'']
    [T2Space (TangentBundle I N'')] [ConnectedSpace N''] [T3Space N''] in
omit [FiniteDimensional ℝ E] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space (TangentBundle I M'')] [SigmaCompactSpace M''] [ConnectedSpace M''] [T3Space M''] [T2Space (TangentBundle I N'')] [SigmaCompactSpace N''] [ConnectedSpace N''] [T3Space N''] in
theorem exists_partial_diffeomorph_metric_approximation_of_zero_order_bounds
    [Module.Finite ℝ E]
    (g : SmoothRiemannianMetric I M'') (h : SmoothRiemannianMetric I N'')
    (Ok : M'') (Oℓ : N'') (r ε : ℝ) (U : Set M'')
    (hU : IsOpen U) (hOkU : Ok ∈ U) (hKU : Metric.closedBall Ok r ⊆ U)
    (F : M'' → N'')
    (hloc : IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞) F U)
    (hinj : Set.InjOn F U) (hbase : F Ok = Oℓ)
    (heps : 0 < ε) (heps1 : ε < 1)
    (hpbF : SmoothPullbackMetricTensor (I := I) F h)
    (hsmoothF : ContMDiffOn I I (∞ : WithTop ℕ∞) F (Metric.closedBall Ok r))
    (hc0F : ∀ x ∈ Metric.closedBall Ok r,
      metricTensorErrorNorm (I := I) hpbF.tensor g x ≤ ε)
    (hpbR : SmoothPullbackMetricTensor (I := I) (Function.invFunOn F U) g)
    (hsmoothR : ContMDiffOn I I (∞ : WithTop ℕ∞) (Function.invFunOn F U)
      (F '' Metric.closedBall Ok r))
    (hc0R : ∀ y ∈ F '' Metric.closedBall Ok r,
      metricTensorErrorNorm (I := I) hpbR.tensor h y ≤ ε) :
    ∃ Phi : PartialDiffeomorph I I M'' N'' (∞ : WithTop ℕ∞),
      Metric.closedBall Ok r ⊆ Phi.source ∧
      Phi Ok = Oℓ ∧
      Nonempty (PartialDiffeomorphMetricApproximation (I := I) (Metric.closedBall Ok r) ε 0 Phi g h) :=
  exists_partial_diffeomorph_metric_approximation_of_bounds g h Ok Oℓ r ε 0 U hU hOkU hKU F hloc hinj hbase heps heps1
    hpbF hsmoothF hc0F (by intro a ha ha0 x hx; omega)
    hpbR hsmoothR hc0R (by intro a ha ha0 y hy; omega)

end

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/Existence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/AtomWeights/Convergence.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set
open scoped ContDiff Topology

namespace DifferentialGeometry
namespace CheegerGromovCompactness

section OriginMetric

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] in
theorem quadNormal_expMapDiffeo_apply
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (beta gamma : Y.M)
    (f : ContDiffBump (0 : Real)) {z : E}
    (hsrc :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      expMapDiffeo (I := I) Y.metric beta z ∈
        (normalChartAt (I := I) Y.metric gamma).source) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    quadNormal Y.metric gamma f (expMapDiffeo (I := I) Y.metric beta z) =
      f (normalCoordMetric (I := I) Y gamma 0
        (normalTransition (I := I) Y beta gamma z)
        (normalTransition (I := I) Y beta gamma z)) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [quadNormal_of_mem Y.metric gamma f hsrc,
    normal_coord_metric_zero (I := I) Y gamma]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem gluingAtom_expMapDiffeo_apply
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (beta gamma : Y.M)
    (lam : Real) (hlam : 0 < lam) {z : E}
    (hsrc :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      expMapDiffeo (I := I) Y.metric beta z ∈
        (normalChartAt (I := I) Y.metric gamma).source) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    gluingAtom Y gamma lam hlam (expMapDiffeo (I := I) Y.metric beta z) =
      gluingBump lam hlam
        (normalCoordMetric (I := I) Y gamma 0
          (normalTransition (I := I) Y beta gamma z)
          (normalTransition (I := I) Y beta gamma z)) := by
  exact quadNormal_expMapDiffeo_apply (I := I) Y beta gamma (gluingBump lam hlam) hsrc

noncomputable def gluingAtomOn
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (beta gamma : Y.M)
    (lam : Real) (hlam : 0 < lam) (c : NormalChartAt (I := I) Y beta)
    (z : E) : Real :=
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space Y.M := Y.t2
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  gluingAtom Y gamma lam hlam (c.hom z)

noncomputable def gluingAtomChart
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (beta gamma : Y.M)
    (lam : Real) (hlam : 0 < lam) (z : E) : Real :=
  gluingAtomOn (I := I) Y beta gamma lam hlam
    (c2RadiusNormalBallChart (I := I) Y beta) z

noncomputable def seqAtomOn
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (chart : NormalChartFamily (I := I) X)
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M) (gamma : Fin (pb.A r))
    (k : Nat) (z : E) : Real :=
  letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  letI : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  seqAtom hd hD P L pb r k gamma
    ((chart (L.φ k) (beta k)).hom z)

noncomputable def seqAtomChart
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M) (gamma : Fin (pb.A r))
    (k : Nat) (z : E) : Real :=
  letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  letI : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  seqAtom hd hD P L pb r k gamma
    (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)

omit [CompleteSpace E] in
@[simp] theorem seqAtomOn_subseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (chart : NormalChartFamily (I := I) X)
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M) (gamma : Fin (pb.A r))
    {ψ : Nat -> Nat} (hψ : StrictMono ψ) (k : Nat) :
    seqAtomOn (I := I) chart hd hD P (L.subseq hψ) pb r
        (fun j => beta (ψ j)) gamma k =
      seqAtomOn (I := I) chart hd hD P L pb r beta gamma (ψ k) := by
  unfold seqAtomOn
  simp only [seqAtom_subseq]
  rfl

@[simp] theorem seqAtomChart_subseq
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M) (gamma : Fin (pb.A r))
    {ψ : Nat -> Nat} (hψ : StrictMono ψ) (k : Nat) :
    seqAtomChart (I := I) hd hD P (L.subseq hψ) pb r
        (fun j => beta (ψ j)) gamma k =
      seqAtomChart (I := I) hd hD P L pb r beta gamma (ψ k) := by
  exact seqAtomOn_subseq (I := I) (c2RadiusNormalChartFamily (I := I) X)
    hd hD P L pb r beta gamma hψ k

theorem seqAtomOn_smooth
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (chart : NormalChartFamily (I := I) X)
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (k : Nat)
    (hgp : ExponentialRadiusScaleAt (I := I) hd D P L pb r k)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M) (gamma : Fin (pb.A r))
    {U : Set E}
    (hUx :
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      U ⊆ Metric.ball (0 : E) (chart (L.φ k) (beta k)).radius) :
    ContDiffOn Real (∞ : WithTop ℕ∞)
      (seqAtomOn (I := I) chart hd hD P L pb r beta gamma k) U := by
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  rw [← contMDiffOn_iff_contDiffOn]
  change ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (seqAtom hd hD P L pb r k gamma ∘
        fun z => (chart (L.φ k) (beta k)).hom z) U
  exact (seqAtom_contMDiff (I := I) hd hD P L pb r k hgp gamma).comp_contMDiffOn
    ((chart (L.φ k) (beta k)).smooth_to.mono hUx)

theorem seqAtomChart_smooth
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (k : Nat)
    (hgp : ExponentialRadiusScaleAt (I := I) hd D P L pb r k)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M) (gamma : Fin (pb.A r))
    {U : Set E}
    (hUx :
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      U ⊆ Metric.ball (0 : E)
        (expMapC2Radius (I := I) (X.obj (L.φ k)).metric (beta k))) :
    ContDiffOn Real (∞ : WithTop ℕ∞)
      (seqAtomChart (I := I) hd hD P L pb r beta gamma k) U := by
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  rw [← contMDiffOn_iff_contDiffOn]
  change ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (seqAtom hd hD P L pb r k gamma ∘
        fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z) U
  exact (seqAtom_contMDiff (I := I) hd hD P L pb r k hgp gamma).comp_contMDiffOn
    ((exp_map_diffeo_cont_mdiff_on_exp_ball (I := I) (X.obj (L.φ k)) (beta k)).mono hUx)

theorem seqAtom_live_convergence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    (hgp : ∀ k, ExponentialRadiusScaleAt (I := I) hd D P L pb r k)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M) (gamma : Fin (pb.A r))
    {U : Set E} (hU : IsOpen U) {ainf : E -> Real}
    (hgamma : L.alive (gamma : Nat) = true)
    (hconv : MapCInfConvergenceOnCompacts U
      (fun k => gluingAtomChart (I := I) (X.obj (L.φ k)) (beta k)
        (seqCenterD hd P L k (gamma : Nat)) (L.lamInf (gamma : Nat))
        (hd.lambda_pos hD (L.rInf (gamma : Nat)))) ainf) :
    MapCInfConvergenceOnCompacts U
      (fun k => seqAtomChart (I := I) hd hD P L pb r beta gamma k) ainf := by
  refine hconv.congr_eventually hU ?_ fun _ _ => rfl
  filter_upwards [seqCenterD_live hd P L (gamma : Nat) hgamma] with k hk
  intro z _hz
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  let : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
  let q := expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z
  have hR : 4 * L.lamInf (gamma : Nat) <
      metricCoerciveExpRadius (I := I) (X.obj (L.φ k)).metric
        (seqCenterD hd P L k (gamma : Nat)) :=
    hgp k gamma (seqCenterD hd P L k (gamma : Nat)) hk
  change seqAtom hd hD P L pb r k gamma q =
    gluingAtom (X.obj (L.φ k)) (seqCenterD hd P L k (gamma : Nat))
      (L.lamInf (gamma : Nat))
      (hd.lambda_pos hD (L.rInf (gamma : Nat))) q
  rw [seqAtom_some hd hD P L pb r k gamma hk]
  exact (gluing_atom_eq_dist (I := I) (X.obj (L.φ k)) (P (L.φ k))
    (L.lamInf (gamma : Nat))
    (hd.lambda_pos hD (L.rInf (gamma : Nat))) hR).symm

theorem seqAtom_dead_convergence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M) (gamma : Fin (pb.A r))
    {U : Set E} (hU : IsOpen U) (hgamma : L.alive (gamma : Nat) = false) :
    MapCInfConvergenceOnCompacts U
      (fun k => seqAtomChart (I := I) hd hD P L pb r beta gamma k)
      (fun _ => 0) := by
  have hzero : MapCInfConvergenceOnCompacts U
      (fun _ : Nat => fun _ : E => (0 : Real)) (fun _ => 0) :=
    mapCInfConvergence_const (fun _ : E => (0 : Real))
  refine hzero.congr_eventually hU ?_ fun _ _ => rfl
  filter_upwards [seqCenter_dead hd P L (gamma : Nat) hgamma] with k hk
  intro z _hz
  simp [seqAtomChart,     seqAtom_none hd hD P L pb r k gamma hk]

theorem atom_disjoint_convergence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M) (alpha gamma : Fin (pb.A r))
    {U : Set E} (hU : IsOpen U)
    (hsource : ∀ᶠ k in Filter.atTop,
      letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      Set.MapsTo
        (fun z => expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z)
        U (L.hatBall hd D P pb r k alpha))
    (hdisjoint : ∀ᶠ k in Filter.atTop,
      ¬ BInter hd D P L.lamInf (alpha : Nat) (gamma : Nat) (L.φ k)) :
    MapCInfConvergenceOnCompacts U
      (fun k => seqAtomChart (I := I) hd hD P L pb r beta gamma k)
      (fun _ => 0) := by
  have hzero : MapCInfConvergenceOnCompacts U
      (fun _ : Nat => fun _ : E => (0 : Real)) (fun _ => 0) :=
    mapCInfConvergence_const (fun _ : E => (0 : Real))
  refine hzero.congr_eventually hU ?_ fun _ _ => rfl
  filter_upwards [hsource, hdisjoint] with k hsourceK hdisjointK
  intro z hz
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  by_contra hne
  apply hdisjointK
  change seqAtom hd hD P L pb r k gamma
      (expMapDiffeo (I := I) (X.obj (L.φ k)).metric (beta k) z) ≠ 0 at hne
  exact L.binter_of_mem_hat hd hD P pb r k (hsourceK hz)
    (seqAtom_mem_hat hd hD P L pb r k gamma hne)

theorem seqAtoms_convergence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    (hgp : ∀ k, ExponentialRadiusScaleAt (I := I) hd D P L pb r k)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M) {U : Set E} (hU : IsOpen U)
    (ainf : Fin (pb.A r) -> E -> Real)
    (hlive : ∀ gamma : Fin (pb.A r), L.alive (gamma : Nat) = true ->
      MapCInfConvergenceOnCompacts U
        (fun k => gluingAtomChart (I := I) (X.obj (L.φ k)) (beta k)
          (seqCenterD hd P L k (gamma : Nat)) (L.lamInf (gamma : Nat))
          (hd.lambda_pos hD (L.rInf (gamma : Nat)))) (ainf gamma)) :
    ∀ gamma : Fin (pb.A r),
      MapCInfConvergenceOnCompacts U
        (fun k => seqAtomChart (I := I) hd hD P L pb r beta gamma k)
        (if L.alive (gamma : Nat) = true then ainf gamma else fun _ => 0) := by
  intro gamma
  cases hgamma : L.alive (gamma : Nat) with
  | false =>
      simpa only [hgamma, Bool.false_eq_true, ↓reduceIte] using
        seqAtom_dead_convergence (I := I) hd hD P L pb r beta gamma hU hgamma
  | true =>
      simpa only [hgamma, ↓reduceIte] using
        seqAtom_live_convergence (I := I) hd hD P L pb r hgp beta gamma hU hgamma
          (hlive gamma hgamma)

omit [NeZero (Module.finrank ℝ E)] in
theorem gluing_atom_converges {ι : Type*} [Fintype ι]
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (center : ι -> forall k : Nat, (X.obj k).M)
    (beta : forall k : Nat, (X.obj k).M)
    (lam : ι -> Real) (hlam : forall i, 0 < lam i)
    {U : Set E} (hU : IsOpen U)
    {gInf : E -> (ι -> (E →L[Real] E →L[Real] Real))}
    (hg : MapCInfConvergenceOnCompacts U
      (fun k _ i => normalCoordMetric (I := I) (X.obj k) (center i k) 0) gInf)
    (hginf : ContDiffOn Real (∞ : WithTop ℕ∞) gInf U)
    {Jinf : ι -> E -> E}
    (hJ : forall i, MapCInfConvergenceOnCompacts U
      (fun k => normalTransition (I := I) (X.obj k) (beta k) (center i k))
      (Jinf i))
    (hJc : forall i k, ContDiffOn Real (∞ : WithTop ℕ∞)
      (normalTransition (I := I) (X.obj k) (beta k) (center i k)) U)
    (hJinfc : forall i, ContDiffOn Real (∞ : WithTop ℕ∞) (Jinf i) U)
    (hsrc : forall i k z, z ∈ U ->
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
      letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
      letI : T2Space (X.obj k).M := (X.obj k).t2
      letI : T2Space (TangentBundle I (X.obj k).M) := (X.obj k).t2TangentBundle
      expMapDiffeo (I := I) (X.obj k).metric (beta k) z ∈
        (normalChartAt (I := I) (X.obj k).metric (center i k)).source)
    (i : ι) :
    MapCInfConvergenceOnCompacts U
      (fun k => gluingAtomChart (I := I) (X.obj k) (beta k) (center i k)
        (lam i) (hlam i))
      (fun z => gluingBump (lam i) (hlam i)
        (gInf z i (Jinf i z) (Jinf i z))) := by
  have hraw := quadPiBump_convergence hU hg (hJ i)
    (fun _ => contDiffOn_const) hginf (hJc i) (hJinfc i)
    i (gluingBump (lam i) (hlam i)) (gluingBump (lam i) (hlam i)).contDiff
  refine hraw.congr hU (fun k z hz => ?_) (fun _ _ => rfl)
  simpa only [gluingAtomChart, gluingAtomOn, c2_radius_normal_ball_chart_apply] using
    (gluingAtom_expMapDiffeo_apply (I := I) (X.obj k) (beta k) (center i k)
      (lam i) (hlam i) (hsrc i k z hz))

omit [NeZero (Module.finrank ℝ E)] in
theorem existsOriginMetric
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (input : NormalCoordMetricBounds (I := I) X)
    (c : forall k : Nat, (X.obj k).M) :
    exists (phi : Nat -> Nat)
        (gInf : E -> (E →L[Real] E →L[Real] Real)),
      StrictMono phi ∧ ContDiffOn Real (∞ : WithTop ℕ∞) gInf Set.univ ∧
        MapCInfConvergenceOnCompacts Set.univ
          (fun k _ => normalCoordMetric (I := I) (X.obj (phi k)) (c (phi k)) 0)
          gInf ∧
        forall z : E, forall v : E,
          (1 / 2 : Real) * ‖v‖ ^ 2 <= gInf z v v ∧
            gInf z v v <= 2 * ‖v‖ ^ 2 := by
  let g0 : Nat -> E -> (E →L[Real] E →L[Real] Real) :=
    fun k _ => normalCoordMetric (I := I) (X.obj k) (c k) 0
  have hzero : forall k, (0 : E) ∈ Metric.ball 0 (input.radius k (c k)) := by
    intro k
    rw [Metric.mem_ball, dist_self]
    exact input.radius_pos k (c k)
  have hsmooth : forall k, ContDiffOn Real (∞ : WithTop ℕ∞) (g0 k) Set.univ :=
    fun _ => contDiffOn_const
  have hbdd : forall r : Nat, forall K : Set E, IsCompact K -> K ⊆ Set.univ ->
      exists M : Real, forall k : Nat, forall x, x ∈ K ->
        ‖iteratedFDeriv Real r (g0 k) x‖ <= M := by
    intro r K _hK _hKU
    refine ⟨input.metricC 0, fun k x _hx => ?_⟩
    by_cases hr : r = 0
    · subst r
      simpa only [g0, norm_iteratedFDeriv_zero] using
        (input.metric_deriv k 0 (c k) 0 (hzero k))
    · simp only [g0, iteratedFDeriv_const_of_ne hr, Pi.zero_apply, norm_zero]
      exact input.metricC_nonneg 0
  have hequiv : forall k : Nat, forall z, z ∈ (Set.univ : Set E) -> forall v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 <= g0 k z v v ∧
        g0 k z v v <= 2 * ‖v‖ ^ 2 := by
    intro k _z _hz v
    exact input.metric_equiv k (c k) 0 (hzero k) v
  simpa only [g0, Set.mem_univ, forall_const] using
    (exists_smooth_bilinear_form_limit_subsequence_on (E := E) isOpen_univ g0
      hsmooth hbdd (1 / 2) 2 hequiv)

omit [NeZero (Module.finrank ℝ E)] in
theorem existsMetric0Univ {ι : Type*} [Fintype ι]
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (input : NormalCoordMetricBounds (I := I) X)
    (c : ι -> forall k : Nat, (X.obj k).M) :
    exists (phi : Nat -> Nat)
        (gInf : E -> (ι -> (E →L[Real] E →L[Real] Real))),
      StrictMono phi ∧ ContDiffOn Real (∞ : WithTop ℕ∞) gInf Set.univ ∧
        MapCInfConvergenceOnCompacts Set.univ
          (fun k _ i => normalCoordMetric (I := I) (X.obj (phi k))
            (c i (phi k)) 0)
          gInf := by
  let g0 : Nat -> E -> (ι -> (E →L[Real] E →L[Real] Real)) :=
    fun k _ i => normalCoordMetric (I := I) (X.obj k) (c i k) 0
  have hzero : forall k i,
      (0 : E) ∈ Metric.ball 0 (input.radius k (c i k)) := by
    intro k i
    rw [Metric.mem_ball, dist_self]
    exact input.radius_pos k (c i k)
  have hsmooth : forall k, ContDiffOn Real (∞ : WithTop ℕ∞) (g0 k) Set.univ :=
    fun _ => contDiffOn_const
  have hbdd : forall r : Nat, forall K : Set E, IsCompact K -> K ⊆ Set.univ ->
      exists M : Real, forall k : Nat, forall x, x ∈ K ->
        ‖iteratedFDeriv Real r (g0 k) x‖ <= M := by
    intro r K _hK _hKU
    refine ⟨input.metricC 0, fun k x _hx => ?_⟩
    by_cases hr : r = 0
    · subst r
      rw [norm_iteratedFDeriv_zero, pi_norm_le_iff_of_nonneg (input.metricC_nonneg 0)]
      intro i
      simpa only [g0, norm_iteratedFDeriv_zero] using
        (input.metric_deriv k 0 (c i k) 0 (hzero k i))
    · simp only [g0, iteratedFDeriv_const_of_ne hr, Pi.zero_apply, norm_zero]
      exact input.metricC_nonneg 0
  obtain ⟨phi, gInf, hphi, hginf, hconv⟩ :=
    exists_cInf_subseq_on isOpen_univ g0 hsmooth hbdd
  simpa only [g0] using ⟨phi, gInf, hphi, hginf, hconv⟩

theorem existsLiveMetric0
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (input : NormalCoordMetricBounds (I := I) X)
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real}
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) :
    exists (psi : Nat -> Nat)
        (gInf : E -> (LiveSlot L pb r -> (E →L[Real] E →L[Real] Real))),
      StrictMono psi ∧ ContDiffOn Real (∞ : WithTop ℕ∞) gInf Set.univ ∧
        MapCInfConvergenceOnCompacts Set.univ
          (fun k _ gamma => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
            (seqCenterD hd P L (psi k) (gamma.1 : Nat)) 0)
          gInf := by
  classical
  let X' := X.subseq L.φ
  let input' : NormalCoordMetricBounds (I := I) X' := input.subseq L.φ
  let c : LiveSlot L pb r -> forall k : Nat, (X'.obj k).M :=
    fun gamma k => seqCenterD hd P L k (gamma.1 : Nat)
  obtain ⟨psi, gInf, hpsi, hginf, hconv⟩ :=
    existsMetric0Univ (I := I) input' c
  refine ⟨psi, gInf, hpsi, hginf, ?_⟩
  simpa only [X', c, PointedRiemannianSeq.subseq] using hconv

theorem liveMetric0_equiv
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (input : NormalCoordMetricBounds (I := I) X)
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real}
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    {psi : Nat → Nat}
    {gInf : E → (LiveSlot L pb r → (E →L[Real] E →L[Real] Real))}
    (hconv : MapCInfConvergenceOnCompacts Set.univ
      (fun k _ gamma => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD hd P L (psi k) (gamma.1 : Nat)) 0)
      gInf) :
    ∀ gamma : LiveSlot L pb r, ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf 0 gamma v v ∧
        gInf 0 gamma v v ≤ 2 * ‖v‖ ^ 2 := by
  intro gamma v
  have htendAll : Filter.Tendsto
      (fun k gamma => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD hd P L (psi k) (gamma.1 : Nat)) 0)
      Filter.atTop (𝓝 (gInf 0)) :=
    tendsto_of_cInf hconv (Set.mem_univ 0)
  have htend : Filter.Tendsto
      (fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD hd P L (psi k) (gamma.1 : Nat)) 0)
      Filter.atTop (𝓝 (gInf 0 gamma)) :=
    (tendsto_pi_nhds.mp htendAll) gamma
  have hcont : Continuous
      (fun c : E →L[Real] E →L[Real] Real => c v v) := by
    fun_prop
  have htendv : Filter.Tendsto
      (fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD hd P L (psi k) (gamma.1 : Nat)) 0 v v)
      Filter.atTop (𝓝 (gInf 0 gamma v v)) :=
    (hcont.tendsto (gInf 0 gamma)).comp htend
  have hzero : ∀ k : Nat, (0 : E) ∈ Metric.ball 0
      (input.radius (L.φ (psi k))
        (seqCenterD hd P L (psi k) (gamma.1 : Nat))) := by
    intro k
    rw [Metric.mem_ball, dist_self]
    exact input.radius_pos _ _
  exact ⟨
    ge_of_tendsto htendv (Filter.Eventually.of_forall fun k =>
      (input.metric_equiv (L.φ (psi k))
        (seqCenterD hd P L (psi k) (gamma.1 : Nat)) 0 (hzero k) v).1),
    le_of_tendsto htendv (Filter.Eventually.of_forall fun k =>
      (input.metric_equiv (L.φ (psi k))
        (seqCenterD hd P L (psi k) (gamma.1 : Nat)) 0 (hzero k) v).2)⟩

end OriginMetric

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/AtomWeights/Convergence.lean ======
