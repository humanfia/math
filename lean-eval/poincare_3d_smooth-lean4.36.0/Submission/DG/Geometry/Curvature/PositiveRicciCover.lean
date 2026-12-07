-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/SphericalCover.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/PositiveRicci/Compactness/RoundLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/PositiveRicci/Classification.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/PositiveRicci/Hamilton.lean, DifferentialGeometry/Geometry/Curvature/PositiveRicciCover.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Sphere.Quotient.PositiveSpaceForm
import Submission.DG.Geometry.Curvature.Metric.Conditions
import Submission.DG.Topology.ThreeManifold.Closed
import Submission.DG.Topology.Covering.Smooth.LocalDiffeomorph
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Open
import Submission.DG.Topology.Covering.FiniteFundamentalGroup
import Submission.DG.Topology.FundamentalGroup.Sphere
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.Compactness.SmoothFlowLimit
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.PositiveRicci.LimitRoundness
import Submission.DG.Geometry.Metric.Sphere.Quotient.SpaceForm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/SphericalCover.lean ======
section


noncomputable section
open Metric Manifold
open scoped ContDiff

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [SigmaCompactSpace M]

theorem exists_spherical_cover_of_admits_constant_positive_sectional_curvature
    (hM : isClosedThreeManifold (I := 𝓡 3) (M := M))
    (hconst : admitsConstantPositiveSectionalCurvature (I := 𝓡 3) (M := M)) :
    (∃ p : SphereThree → M, IsCoveringMap p ∧ Function.Surjective p ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p) ∧
      ∀ x : M, Finite (FundamentalGroup M x) := by
  let : CompactSpace M := hM.1
  let : ConnectedSpace M := hM.2.1
  let : Inhabited M := Classical.inhabited_of_nonempty inferInstance
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  let : Riemannian.Topology.SemilocallySimplyConnectedSpace M :=
    Riemannian.Topology.manifold_semilocallySimplyConnectedSpace (I := 𝓡 3) (M := M)
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨by norm_num⟩
  obtain ⟨g, c, hc, hsec⟩ := hconst
  obtain ⟨d, _⟩ := sphereCover_one (A := EuclideanSpace ℝ (Fin 4)) (n := 3)
    (by norm_num) g c hc hsec (sphereBasisPt 0) (sphereBasisPt 1)
    (sphereBasisPt_ne (by decide)) (sphereBasisPt_ne_neg (by decide))
  let p : SphereThree → M := Riemannian.Topology.UniversalCover.proj ∘ d
  have hp : IsCoveringMap p :=
    (Riemannian.Topology.UniversalCover.proj_isCoveringMap (X := M)).comp_homeomorph
      d.toHomeomorph
  have hproj : Function.Surjective
      (Riemannian.Topology.UniversalCover.proj : Riemannian.Topology.UniversalCover M → M) := by
    let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
    intro x
    exact ⟨⟨x, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath default x)⟩, rfl⟩
  have hs : Function.Surjective p := hproj.comp d.surjective
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p :=
    DifferentialGeometry.isLocalDiffeomorph_comp
      (Riemannian.Topology.UniversalCover.proj_localDiffeo (I := 𝓡 3) (M := M))
      d.isLocalDiffeomorph
  exact ⟨⟨p, hp, hs, hl⟩,
    finite_fundamentalGroup_of_compact_simplyConnected_cover p hp hs⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/SphericalCover.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/PositiveRicci/Compactness/RoundLimit.lean ======
section


open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow
namespace HamiltonPositiveRicci

open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

def hamiltonCGHLimitOfSmoothCGH
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (origIndex : Nat -> Nat) (horig : StrictMono origIndex)
    (toOrig : forall i : Nat,
      letI : TopologicalSpace (X.term i).M := (X.term i).topology
      letI : ChartedSpace H (X.term i).M := (X.term i).charted
      (X.term i).M ≃ₘ⟮I, I⟯ M)
    (L : PointedFlowData.{u, uE, uH} (I := I) X.D)
    (subseq : Nat -> Nat) (hsubseq : StrictMono subseq)
    (hconv : SmoothCGHConverges (I := I) X L subseq)
    (hcomplete : forall t : Real, t ∈ X.D.carrier ->
      MetricComplete (I := I) (L.atTime (I := I) t)) :
    HamiltonCGHLimit (I := I) M where
  N := L.M
  topology := L.topology
  charted := L.charted
  smooth := L.smooth
  smooth_plus := by
    let : TopologicalSpace L.M := L.topology
    let : ChartedSpace H L.M := L.charted
    let : IsManifold I ∞ L.M := L.smooth
    change IsManifold I ∞ L.M
    infer_instance
  sigmaCompact := L.sigmaCompact
  t2 := L.t2
  t2TangentBundle := L.t2TangentBundle
  basepoint := L.basepoint
  D := X.D
  S := L.S
  isSolution := L.isSolution
  sourceTerm := X.term
  origIndex := origIndex
  origStrict := horig
  cghSubseq := subseq
  cghStrict := hsubseq
  cgh := hconv
  sourceToOrig := toOrig
  limitComplete := hcomplete

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem HamiltonSourceLink.realizes
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (Q : HamiltonBlowup M) (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    (hsource : HamiltonSourceLink (I := I) (M := M) P Q hsel X)
    (L : PointedFlowData.{u, uE, uH} (I := I) X.D)
    (subseq : Nat -> Nat) (hsubseq : StrictMono subseq)
    (hconv : SmoothCGHConverges (I := I) X L subseq)
    (hcomplete : forall t : Real, t ∈ X.D.carrier ->
      MetricComplete (I := I) (L.atTime (I := I) t)) :
    HamiltonSourceRealization (I := I) (M := M) P Q hsel
      (hamiltonCGHLimitOfSmoothCGH (I := I) (M := M) X hsource.origIndex hsource.strictMono
        hsource.toOrig L subseq hsubseq hconv hcomplete) := by
  refine
    { time_mem := ?_
      basepoint_map := ?_
      metric_eq := ?_ }
  · intro i t ht
    exact hsource.time_mem i t ht
  · intro i
    with_unfolding_all
      exact hsource.basepoint_map i
  · intro i t ht
    with_unfolding_all
      exact hsource.metric_eq i t ht

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem base_scalar_convergence_of_smooth_cgh
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D}
    {subseq : Nat -> Nat}
    (hsource : HamiltonSourceLink (I := I) (M := M) P Q hsel X)
    (h0 : (0 : Real) ∈ X.D.carrier)
    (hsubseq : StrictMono subseq)
    (hconv : SmoothCGHConverges (I := I) X L subseq)
    (hcomplete : forall t : Real, t ∈ X.D.carrier ->
      MetricComplete (I := I) (L.atTime (I := I) t)) :
    hamiltonLimitBaseScalarConvergence (I := I) (M := M) P Q
      (hamiltonCGHLimitOfSmoothCGH (I := I) (M := M) X hsource.origIndex hsource.strictMono
        hsource.toOrig L subseq hsubseq hconv hcomplete) := by
  classical
  have hscalar := hconv.scalar_converges 0 h0 L.basepoint
  refine hscalar.congr' ?_
  filter_upwards with k
  let : TopologicalSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).topology
  let : ChartedSpace H (X.term (subseq k)).M :=
    (X.term (subseq k)).charted
  let : IsManifold I ∞ (X.term (subseq k)).M :=
    (X.term (subseq k)).smooth
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1)
      (X.term (subseq k)).M := by
    change IsManifold I ∞ (X.term (subseq k)).M
    infer_instance
  let : SigmaCompactSpace (X.term (subseq k)).M :=
    (X.term (subseq k)).sigmaCompact
  let : T2Space (X.term (subseq k)).M :=
    (X.term (subseq k)).t2
  calc
    (X.term (subseq k)).S.scalar 0 (hconv.spatial.maps.map k (L.atTime 0).basepoint)
        = (X.term (subseq k)).S.scalar 0 (X.term (subseq k)).basepoint := by
          simp [PointedCGHMaps.map, hconv.spatial.maps.basepoint_map k]
    _ = hamiltonRescaledScalar (I := I) P Q (hsource.origIndex (subseq k)) 0
        (Q.point (hsource.origIndex (subseq k))) := by
          simpa using hsource.baseScalar (subseq k)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem tracefree_ricci_decay_at_zero_of_smooth_cgh
    {omega : Real} (h0omega : 0 < omega)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hscalar :
      forall t : Real, t ∈ P.D.carrier ->
        forall x : M, 0 < P.S.scalar t x)
    (hpinch : hamiltonPinchingEstimate (I := I) P)
    (L : HamiltonCGHLimit (I := I) M)
    (h0 : (0 : Real) ∈ L.D.carrier)
    (hreal : HamiltonSourceRealization (I := I) (M := M) P Q hsel L) :
    limitTracefreeRicciDecayAt (I := I) L 0 := by
  classical
  let : TopologicalSpace L.N := L.topology
  let : ChartedSpace H L.N := L.charted
  let : IsManifold I ∞ L.N := L.smooth
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) L.N := L.smooth_plus
  let : SigmaCompactSpace L.N := L.sigmaCompact
  let : T2Space L.N := L.t2
  rcases hamilton_rescaled_tracefree_ricci_norm_sq_at_zero_bound (I := I) P Q hsel hscalar hpinch with
    ⟨epsilon, C, hepsilon, _hepsilon1, _hC, hbound⟩
  have hconv :
      FunctionPullbackTendsto (I := I) L.cgh.spatial.maps
        (fun k _t x =>
          letI : TopologicalSpace (L.sourceTerm (L.cghSubseq k)).M :=
            (L.sourceTerm (L.cghSubseq k)).topology
          letI : ChartedSpace H (L.sourceTerm (L.cghSubseq k)).M :=
            (L.sourceTerm (L.cghSubseq k)).charted
          letI : IsManifold I ∞ (L.sourceTerm (L.cghSubseq k)).M :=
            (L.sourceTerm (L.cghSubseq k)).smooth
          letI : IsManifold I ((∞ : WithTop ℕ∞) + 1)
              (L.sourceTerm (L.cghSubseq k)).M := by
            change IsManifold I ∞ (L.sourceTerm (L.cghSubseq k)).M
            infer_instance
          letI : SigmaCompactSpace (L.sourceTerm (L.cghSubseq k)).M :=
            (L.sourceTerm (L.cghSubseq k)).sigmaCompact
          letI : T2Space (L.sourceTerm (L.cghSubseq k)).M :=
            (L.sourceTerm (L.cghSubseq k)).t2
          DifferentialGeometry.PDE.RicciFlow.traceFreeRicciNormSq
            (L.sourceTerm (L.cghSubseq k)).S.scalar
            (DifferentialGeometry.PDE.RicciFlow.ricciNorm (I := I)
              (L.sourceTerm (L.cghSubseq k)).S) 0 x)
        (fun _t x =>
          DifferentialGeometry.PDE.RicciFlow.traceFreeRicciNormSq
            L.S.scalar
            (DifferentialGeometry.PDE.RicciFlow.ricciNorm (I := I) L.S)
            0 x) := by
    intro _t _ht x
    have hsc := L.cgh.scalar_converges 0 h0 x
    have hric := L.cgh.ricciNorm_converges 0 h0 x
    simpa only [
      DifferentialGeometry.PDE.RicciFlow.traceFreeRicciNormSq,
      DifferentialGeometry.PDE.RicciFlow.traceFreeRicciNormSqOf,
      DifferentialGeometry.PDE.RicciFlow.traceFreeRicciNormSqAtOf] using
      hric.sub ((hsc.pow 2).div_const 3)
  have hdecay :=
    hamilton_rescaled_pinching_error_tendsto_zero (I := I) h0omega P hD Q hsel L
      (C := C) hepsilon
  have hsmall :=
    FunctionPullbackTendsto.le_of_bound0 (I := I) hconv
      (fun _t _x k =>
        C * hamiltonBlowupScale (I := I) P Q (L.subseq k) ^ (-epsilon))
      (by
        intro _t x
        refine ⟨hdecay, Filter.Eventually.of_forall ?_⟩
        intro k
        let i : Nat := L.cghSubseq k
        let : TopologicalSpace (L.sourceTerm i).M :=
          (L.sourceTerm i).topology
        let : ChartedSpace H (L.sourceTerm i).M :=
          (L.sourceTerm i).charted
        let : IsManifold I ∞ (L.sourceTerm i).M :=
          (L.sourceTerm i).smooth
        let : IsManifold I ((∞ : WithTop ℕ∞) + 1)
            (L.sourceTerm i).M := by
          change IsManifold I ∞ (L.sourceTerm i).M
          infer_instance
        let : SigmaCompactSpace (L.sourceTerm i).M :=
          (L.sourceTerm i).sigmaCompact
        let : T2Space (L.sourceTerm i).M :=
          (L.sourceTerm i).t2
        have hcross :
            DifferentialGeometry.PDE.RicciFlow.traceFreeRicciNormSq
                (L.sourceTerm i).S.scalar
                (DifferentialGeometry.PDE.RicciFlow.ricciNorm (I := I)
                  (L.sourceTerm i).S)
                0 (L.cgh.spatial.maps.map k x) =
              DifferentialGeometry.PDE.RicciFlow.traceFreeRicciNormSq
                (hamiltonRescaledSolution (I := I) P Q hsel (L.origIndex i)).scalar
                (DifferentialGeometry.PDE.RicciFlow.ricciNorm (I := I)
                (hamiltonRescaledSolution (I := I) P Q hsel (L.origIndex i)))
                0
                (L.sourceToOrig i (L.cgh.spatial.maps.map k x)) := by
          simp only [
            DifferentialGeometry.PDE.RicciFlow.traceFreeRicciNormSq,
            DifferentialGeometry.PDE.RicciFlow.traceFreeRicciNormSqOf,
            DifferentialGeometry.PDE.RicciFlow.ricciNorm,
            DifferentialGeometry.PDE.RicciFlow.SolutionOn.scalar,
            DifferentialGeometry.PDE.RicciFlow.SolutionOn.ricci,
            DifferentialGeometry.PDE.RicciFlow.SolutionOn.family_metric,
            DifferentialGeometry.PDE.RicciFlow.SolutionFamily.scalar,
            DifferentialGeometry.PDE.RicciFlow.SolutionFamily.ricci]
          rw [hreal.metric_eq i 0 h0]
          exact
            trace_free_ricci_norm_sq_cross (I := I) (J := I)
              ((hamiltonRescaledSolution (I := I) P Q hsel
                (L.origIndex i)).base.metric 0)
              (L.sourceToOrig i) (L.cgh.spatial.maps.map k x)
        rw [hcross]
        simpa [i, HamiltonCGHLimit.subseq] using
          hbound (L.origIndex i)
            (L.sourceToOrig i (L.cgh.spatial.maps.map k x)))
  exact hsmall 0 h0

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem round_at_zero_of_smooth_cgh
    {omega : Real} (h0omega : 0 < omega)
    (hdim : Module.finrank Real E = 3)
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hscalar :
      forall t : Real, t ∈ P.D.carrier ->
        forall x : M, 0 < P.S.scalar t x)
    (hpinch : hamiltonPinchingEstimate (I := I) P)
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    (hsource : HamiltonSourceLink (I := I) (M := M) P Q hsel X)
    (h0 : (0 : Real) ∈ X.D.carrier)
    (L : PointedFlowData.{u, uE, uH} (I := I) X.D)
    (subseq : Nat -> Nat) (hsubseq : StrictMono subseq)
    (hconv : SmoothCGHConverges (I := I) X L subseq)
    (hcomplete : forall t : Real, t ∈ X.D.carrier ->
      MetricComplete (I := I) (L.atTime (I := I) t))
    (hconnected :
      letI : TopologicalSpace L.M := L.topology
      ConnectedSpace L.M) :
    let Lh := hamiltonCGHLimitOfSmoothCGH (I := I) (M := M) X hsource.origIndex
      hsource.strictMono hsource.toOrig L subseq hsubseq hconv hcomplete
    limitRoundAt (I := I) (M := M) Lh 0 := by
  classical
  let Lh := hamiltonCGHLimitOfSmoothCGH (I := I) (M := M) X hsource.origIndex
    hsource.strictMono hsource.toOrig L subseq hsubseq hconv hcomplete
  have h0h : (0 : Real) ∈ Lh.D.carrier := by
    simpa [Lh, hamiltonCGHLimitOfSmoothCGH] using h0
  have hreal : HamiltonSourceRealization (I := I) (M := M) P Q hsel Lh := by
    simpa [Lh] using
      (HamiltonSourceLink.realizes (I := I) (M := M) P Q hsel hsource
        L subseq hsubseq hconv hcomplete)
  have hdecay : limitTracefreeRicciDecayAt (I := I) (M := M) Lh 0 :=
    tracefree_ricci_decay_at_zero_of_smooth_cgh (I := I) (M := M) h0omega P hD Q hsel hscalar
      hpinch Lh h0h hreal
  have htf : limitTracefreeRicciZeroAt (I := I) (M := M) Lh 0 :=
    tracefree_zero_of_decay (I := I) (M := M) hdim hdecay
  have heinstein : limitEinsteinAt (I := I) (M := M) Lh 0 :=
    limit_einstein_of_tracefree_ricci_zero (I := I) (M := M) hdim htf
  have hbaseConvergence : hamiltonLimitBaseScalarConvergence (I := I) (M := M) P Q Lh := by
    simpa [Lh] using
      (base_scalar_convergence_of_smooth_cgh (I := I) (M := M) P Q hsel hsource
        h0 hsubseq hconv hcomplete)
  have hbaseOne : limitBaseScalarOne (I := I) (M := M) Lh :=
    limit_base_scalar_one (I := I) (M := M) P Q hsel hbaseConvergence
  let : TopologicalSpace Lh.N := Lh.topology
  let : ChartedSpace H Lh.N := Lh.charted
  let : IsManifold I ∞ Lh.N := Lh.smooth
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) Lh.N := Lh.smooth_plus
  let : SigmaCompactSpace Lh.N := Lh.sigmaCompact
  let : T2Space Lh.N := Lh.t2
  let : T2Space (TangentBundle I Lh.N) := Lh.t2TangentBundle
  have hbaseEq : Lh.S.scalar 0 Lh.basepoint = 1 := by
    simpa [limitBaseScalarOne] using hbaseOne
  have hbasePos : 0 < Lh.S.scalar 0 Lh.basepoint := by
    rw [hbaseEq]
    exact one_pos
  have hconn : hamiltonLimitConnected (I := I) (M := M) Lh := by
    with_unfolding_all
      exact hconnected
  have hbdry : hamiltonLimitBoundaryless (I := I) := by
    simpa [Lh, hamiltonCGHLimitOfSmoothCGH, hamiltonLimitBoundaryless] using
      (inferInstance : I.Boundaryless)
  exact limit_round_base (I := I) (M := M) hdim hconn hbdry
    hbasePos heinstein

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem smooth_flow_limit_connected
    {X : PointedFlowSeq (I := I)}
    {mc : MetricCompactLimit (I := I) (X.atZero (I := I))}
    (d : SmoothFlowLimitSubsequence (I := I) X mc)
    (hconn : letI : TopologicalSpace mc.limit.M := mc.limit.topology
      ConnectedSpace mc.limit.M) :
    letI : TopologicalSpace d.limit.L.M := d.limit.L.topology
    ConnectedSpace d.limit.L.M := by
  have hAt0 : letI : TopologicalSpace (d.limit.L.atTime (I := I) 0).M :=
      (d.limit.L.atTime (I := I) 0).topology
      ConnectedSpace (d.limit.L.atTime (I := I) 0).M := by
    rw [d.limit.atTime_zero]
    exact hconn
  with_unfolding_all
    exact hAt0

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem smooth_flow_limit_converges
    {X : PointedFlowSeq (I := I)}
    {mc : MetricCompactLimit (I := I) (X.atZero (I := I))}
    (d : SmoothFlowLimitSubsequence (I := I) X mc) :
    Nonempty (SmoothCGHConverges (I := I) X d.limit.L
      (mc.compSubseq d.φ d.strictMono).subseq) :=
  ⟨SmoothCGHConverges.ofRestrictPullback (I := I)
    d.limit.maps d.limit.metric d.limit.scalar d.limit.ricci d.limit.ricciNorm
    d.limit.source_sigmaCompact
    d.limit.refMetric
    (letI : TopologicalSpace d.limit.L.M := d.limit.L.topology
     letI : ChartedSpace H d.limit.L.M := d.limit.L.charted
     letI : IsManifold I ∞ d.limit.L.M := d.limit.L.smooth
     letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) d.limit.L.M := by
       change IsManifold I ∞ d.limit.L.M
       infer_instance
     letI : SigmaCompactSpace d.limit.L.M := d.limit.L.sigmaCompact
     letI : T2Space d.limit.L.M := d.limit.L.t2
     d.limit.L.S.family.metric) d.limit.convergence⟩

omit [SigmaCompactSpace M] in
theorem constant_positive_sectional_curvature_of_smooth_cgh
    {omega : Real} (h0omega : 0 < omega)
    (hM : isClosedThreeManifold (I := I) (M := M))
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hscalar :
      forall t : Real, t ∈ P.D.carrier ->
        forall x : M, 0 < P.S.scalar t x)
    (hpinch : hamiltonPinchingEstimate (I := I) P)
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    (hsource : HamiltonSourceLink (I := I) (M := M) P Q hsel X)
    (h0 : (0 : Real) ∈ X.D.carrier)
    (L : PointedFlowData.{u, uE, uH} (I := I) X.D)
    (subseq : Nat -> Nat) (hsubseq : StrictMono subseq)
    (hconv : SmoothCGHConverges (I := I) X L subseq)
    (hcomplete : forall t : Real, t ∈ X.D.carrier ->
      MetricComplete (I := I) (L.atTime (I := I) t))
    (hconnected :
      letI : TopologicalSpace L.M := L.topology
      ConnectedSpace L.M) :
    admitsConstantPositiveSectionalCurvature (I := I) (M := M) := by
  let Lh := hamiltonCGHLimitOfSmoothCGH (I := I) (M := M) X hsource.origIndex
    hsource.strictMono hsource.toOrig L subseq hsubseq hconv hcomplete
  have hround : limitRoundAt (I := I) (M := M) Lh 0 := by
    simpa only [Lh] using
      (round_at_zero_of_smooth_cgh (I := I) (M := M) h0omega hM.2.2.2 P hD Q hsel
        hscalar hpinch hsource h0 L subseq hsubseq hconv hcomplete hconnected)
  have h0h : (0 : Real) ∈ Lh.D.carrier := by
    change (0 : Real) ∈ X.D.carrier
    exact h0
  have hconn : hamiltonLimitConnected (I := I) (M := M) Lh := by
    change (letI : TopologicalSpace L.M := L.topology; ConnectedSpace L.M)
    exact hconnected
  simpa only [admitsConstantPositiveSectionalCurvature] using
    (limit_to_orig (I := I) (M := M) hM h0h hconn hround)


end HamiltonPositiveRicci
end RicciFlow
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/PositiveRicci/Compactness/RoundLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/PositiveRicci/Classification.lean ======
section


open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow
namespace HamiltonPositiveRicci

open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

theorem hamilton_constant_positive_sectional_curvature_of_injectivity_radius_bound
    {omega : Real} (h0omega : 0 < omega)
    (hM : isClosedThreeManifold (I := I) (M := M))
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hrm : hamiltonRiemannCurvatureBound (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    (hscalar : forall t : Real, t ∈ P.D.carrier →
      forall x : M, 0 < P.S.scalar t x)
    (hpinch : hamiltonPinchingEstimate (I := I) P)
    (hinj : FlowScaleInjectivityBound (I := I)
      (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow)) :
    admitsConstantPositiveSectionalCurvature (I := I) (M := M) := by
  classical
  let X := hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow
  change FlowScaleInjectivityBound (I := I) X at hinj
  have hcpl : SeqMetricComplete (I := I) (X.atZero (I := I)) := by
    refine ⟨?_⟩
    intro k
    change MetricComplete (I := I) ((X.term k).atTime (I := I) 0)
    dsimp only [MetricComplete, PointedFlowData.atTime]
    refine @complete_of_compact (X.term k).M ?_ ?_
    with_unfolding_all
      exact hM.1
  have hconn : forall k : Nat,
      letI : TopologicalSpace ((X.atZero (I := I)).obj k).M :=
        ((X.atZero (I := I)).obj k).topology
      ConnectedSpace ((X.atZero (I := I)).obj k).M := by
    intro k
    change @ConnectedSpace (X.term k).M (X.term k).topology
    with_unfolding_all
      exact hM.2.1
  let hderiv : FlowCompactnessBounds (I := I) X :=
    hamiltonSourceCompactnessBounds (I := I) h0omega hM.1 P hD Q hsel hrm hwindow
  let seed : MetricCompactSeed (I := I) (X.atZero (I := I)) :=
    metricCompactSeedOfBoundedGeometry (I := I) (X.atZero (I := I))
      hcpl hderiv.atZeroGeom hinj hconn
  have hd : Nonempty (BoundedGeometryNormalChartData (I := I) (X.atZero (I := I)) seed.decay) :=
    nonempty_bounded_geometry_normal_chart_data (I := I) (X.atZero (I := I))
      hcpl hconn hderiv.atZeroGeom seed.decay seed.realizes
  let canon : CanonicalMetricCompactness (I := I) (X.atZero (I := I)) :=
    seed.higherRegularityCanonicalMetricCompactness (Classical.choice hd) hcpl hconn
  have hcanonConn :
      letI : TopologicalSpace canon.compactness.limit.M := canon.compactness.limit.topology
      ConnectedSpace canon.compactness.limit.M := by
    simpa only [canon] using
      seed.higher_regularity_canonical_metric_compactness_connected (Classical.choice hd) hcpl hconn
  obtain ⟨d, hlimCpl⟩ :=
    exists_hamilton_smooth_flow_limit_subsequence (I := I) h0omega hM.1 P hD Q hsel hrm
      hwindow canon
  have hlimitConn :
      letI : TopologicalSpace d.limit.L.M := d.limit.L.topology
      ConnectedSpace d.limit.L.M :=
    smooth_flow_limit_connected (I := I) d hcanonConn
  have hzero : (0 : Real) ∈ X.D.carrier := by
    change (0 : Real) ∈ Set.Icc (-(hamiltonReferenceRadius ^ 2)) 0
    exact ⟨neg_nonpos.mpr (sq_nonneg hamiltonReferenceRadius), le_rfl⟩
  let mc := canon.compactness.compSubseq d.φ d.strictMono
  exact constant_positive_sectional_curvature_of_smooth_cgh
    (I := I) (M := M) h0omega hM P hD Q hsel hscalar hpinch
    (hamiltonSourceLink (I := I) h0omega P hD Q hsel hwindow)
    hzero d.limit.L mc.subseq mc.strictMono
    (Classical.choice (smooth_flow_limit_converges (I := I) d)) hlimCpl hlimitConn

theorem hamilton_constant_positive_sectional_curvature_of_volume_noncollapse
    {omega : Real} (h0omega : 0 < omega)
    (hM : isClosedThreeManifold (I := I) (M := M))
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hrm : hamiltonRiemannCurvatureBound (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    (hscalar : forall t : Real, t ∈ P.D.carrier →
      forall x : M, 0 < P.S.scalar t x)
    (hpinch : hamiltonPinchingEstimate (I := I) P)
    (V : FlowNoncollapsingScale (I := I)
      (hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow))
    (hvol : IsFlowNoncollapsingScaleBound (I := I) V) :
    admitsConstantPositiveSectionalCurvature (I := I) (M := M) := by
  classical
  let X := hamiltonSourceSequence (I := I) h0omega P hD Q hsel hwindow
  change FlowNoncollapsingScale (I := I) X at V
  change IsFlowNoncollapsingScaleBound (I := I) V at hvol
  have hcpl : SeqMetricComplete (I := I) (X.atZero (I := I)) := by
    refine ⟨?_⟩
    intro k
    change MetricComplete (I := I) ((X.term k).atTime (I := I) 0)
    dsimp only [MetricComplete, PointedFlowData.atTime]
    refine @complete_of_compact (X.term k).M ?_ ?_
    with_unfolding_all
      exact hM.1
  have hconn : forall k : Nat,
      letI : TopologicalSpace ((X.atZero (I := I)).obj k).M :=
        ((X.atZero (I := I)).obj k).topology
      ConnectedSpace ((X.atZero (I := I)).obj k).M := by
    intro k
    change @ConnectedSpace (X.term k).M (X.term k).topology
    with_unfolding_all
      exact hM.2.1
  let hderiv : FlowCompactnessBounds (I := I) X :=
    hamiltonSourceCompactnessBounds (I := I) h0omega hM.1 P hD Q hsel hrm hwindow
  have hinj : FlowScaleInjectivityBound (I := I) X :=
    flowInjOfVol (I := I) X hcpl hconn hderiv.atZeroGeom V hvol
  exact hamilton_constant_positive_sectional_curvature_of_injectivity_radius_bound
    (I := I) (M := M) h0omega hM P hD Q hsel hrm hwindow
    hscalar hpinch hinj

theorem hamilton_constant_positive_sectional_curvature_of_pinching
    {omega : Real} (h0omega : 0 < omega)
    (hM : isClosedThreeManifold (I := I) (M := M))
    {g0 : SmoothRiemannianMetric I M}
    (P : HamiltonFiniteTimeFlow (I := I) (M := M) g0)
    (hD : P.D =
      DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen
        0 omega h0omega)
    (Q : HamiltonBlowup M)
    (hsel : hamiltonBlowupPointSelection (I := I) P Q)
    (hrm : hamiltonRiemannCurvatureBound (I := I) P Q)
    (hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius)
    (hscalar : ∀ t : Real, t ∈ P.D.carrier →
      ∀ x : M, 0 < P.S.scalar t x)
    (hpinch : hamiltonPinchingEstimate (I := I) P) :
    admitsConstantPositiveSectionalCurvature (I := I) (M := M) := by
  obtain ⟨V, hV⟩ :=
    exists_hamilton_vol (I := I) h0omega hM P hD Q hsel hrm hwindow
  exact hamilton_constant_positive_sectional_curvature_of_volume_noncollapse
    (I := I) (M := M) h0omega hM P hD Q hsel hrm hwindow
    hscalar hpinch V hV

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem hamilton_admits_constant_positive_sectional_curvature
    (hM : isClosedThreeManifold (I := I) (M := M))
    (hpos : admitsPositiveRicci (I := I) (M := M)) :
    admitsConstantPositiveSectionalCurvature (I := I) (M := M) := by
  let : I.Boundaryless := hM.2.2.1
  let : NeZero (Module.finrank Real E) := ⟨by
    rw [hM.2.2.2]; norm_num⟩
  rcases hpos with ⟨g0, hg0⟩
  let : CompactSpace M := hM.1
  rcases exists_hamilton_finite_time_flow_on_closed_open
      (I := I) (M := M) hM g0 hg0 with
    ⟨omega, h0omega, P, hD⟩
  have hnonnegative : hamiltonRicciNonnegative (I := I) P omega :=
    hamilton_ricci_nonnegative (I := I) (M := M) h0omega hM hg0 P hD
  have hscalarBlow : hamiltonScalarBlowup (I := I) P :=
    hamilton_scalar_blowup (I := I) (M := M) h0omega hM P hD hnonnegative
  rcases exists_hamilton_blowup_point_sequence
      (I := I) (M := M) h0omega P hD hscalarBlow with
    ⟨Q, hsel⟩
  have hric : hamiltonRescaledRicciNonnegative (I := I) P Q :=
    hamilton_rescaled_ricci_nonnegative
      (I := I) (M := M) h0omega hM g0 hg0 P hD Q hsel
  have hpinch : hamiltonPinchingEstimate (I := I) P :=
    hamilton_pinching_implies_pinch_estimate
      (I := I) (M := M) h0omega hM g0 hg0 P hD
  have hrm : hamiltonRiemannCurvatureBound (I := I) P Q :=
    hamilton_rescaled_curvature_bound (I := I) (M := M) hM g0 P Q hsel hric
  have hwindow : hamiltonWindow (I := I) P Q hamiltonReferenceRadius :=
    hamilton_reference_radius_window (I := I) P Q hsel
  have hscalar :
      ∀ t : Real, t ∈ P.D.carrier → ∀ x : M, 0 < P.S.scalar t x :=
    hamilton_scalar_positive (I := I) (M := M) h0omega hM g0 hg0 P hD
  exact hamilton_constant_positive_sectional_curvature_of_pinching
    (I := I) (M := M) h0omega hM P hD Q hsel hrm hwindow
    hscalar hpinch


end HamiltonPositiveRicci
end RicciFlow
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/PositiveRicci/Classification.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/PositiveRicci/Hamilton.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow
namespace HamiltonPositiveRicci

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] in
theorem hamilton_positive_ricci
    (hM : isClosedThreeManifold (I := I) (M := M))
    (hpos : admitsPositiveRicci (I := I) (M := M)) :
    admitsConstantPositiveSectionalCurvature (I := I) (M := M) ∧
      isSphericalSpaceForm (I := I) (M := M) := by
  have : I.Boundaryless := hM.2.2.1
  have : NeZero (Module.finrank Real E) := ⟨by
    rw [hM.2.2.2]; norm_num⟩
  have hconst :
      admitsConstantPositiveSectionalCurvature (I := I) (M := M) :=
    hamilton_admits_constant_positive_sectional_curvature
      (I := I) (M := M) hM hpos
  exact ⟨hconst,
    (constant_positive_sectional_curvature_iff_spherical_space_form
      (I := I) (M := M) hM).1 hconst⟩


end HamiltonPositiveRicci
end RicciFlow
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/PositiveRicci/Hamilton.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/PositiveRicciCover.lean ======
section


open Manifold
open scoped ContDiff

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [SigmaCompactSpace M]

theorem exists_spherical_cover_of_admits_positive_ricci
    (hM : isClosedThreeManifold (I := 𝓡 3) (M := M))
    (hpos : admitsPositiveRicci (I := 𝓡 3) (M := M)) :
    (∃ p : SphereThree → M, IsCoveringMap p ∧ Function.Surjective p ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p) ∧
      ∀ x : M, Finite (FundamentalGroup M x) := by
  exact exists_spherical_cover_of_admits_constant_positive_sectional_curvature hM
    (DifferentialGeometry.PDE.RicciFlow.HamiltonPositiveRicci.hamilton_positive_ricci
      (I := 𝓡 3) (M := M) hM hpos).1

end DifferentialGeometry.Geometry
end
-- ====== end DifferentialGeometry/Geometry/Curvature/PositiveRicciCover.lean ======
