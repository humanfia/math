-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Construction/ScaleSelection.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Construction/ChartSolution.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DistanceComparison.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Convergence/InverseVelocity.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Convergence/StageRoot.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageComparison/Map.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageComparison/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.CenterOfMass.StrictDistance.BoundedGeometry
import Submission.DG.Geometry.Compactness.CheegerGromov.CenterOfMass.Construction.Branch
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.AtomWeights.Convergence
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.ChartFamily
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Metric.Proper
import Submission.DG.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalCoordinates.TransitionBounds
import Submission.DG.Geometry.Comparison.Convexity.Geodesic
import Submission.DG.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.InverseVelocityConvergence
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.DiagonalInverse.Convergence
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Construction.Fill
import Submission.DG.Analysis.Calculus.Inverse.MovingImplicit
import Submission.DG.Topology.UniformConvergence
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.MetricCompactness.Assumptions
import Submission.DG.Analysis.Calculus.Inverse.DerivativePerturbation
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Construction.Support
import Submission.DG.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.Hessian
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.Flow
import Submission.DG.Topology.Manifold.InverseFunctionTheorem.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Construction/ScaleSelection.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold NNReal Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

namespace BoundedGeometryNormalChartData

omit [CompleteSpace E] in
theorem exists_center_of_mass_scale
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hre : hd.RealizesDistance)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ aMin : Real, 0 < aMin ∧
      ∀ {D : Real} (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
        (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real),
        ∃ q : LiveSlot L pb r → NNReal,
          ∃ δ : LiveSlot L pb r → Real,
            (∀ gamma : LiveSlot L pb r,
              let Rgamma := L.rInf (gamma.1 : Nat) + 1
              let rho := aMin * hd.mu Rgamma
              0 < q gamma ∧ 0 < δ gamma ∧ 0 < rho ∧
                2 * rho < (q gamma : Real) ∧
                6 * (q gamma : Real) < d.phaseRadius Rgamma ∧
                3 * d.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
                  (2 / 3 : Real) * (q gamma : Real) ∧
                PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) < T ∧
                N * (T - PhaseFlow.phaseErr
                    (d.phaseK (2 * q gamma)))⁻¹ *
                    PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) < 1 / 24) ∧
            ∀ᶠ n in Filter.atTop, ∀ gamma : LiveSlot L pb r,
              let Rgamma := L.rInf (gamma.1 : Nat) + 1
              let rho := aMin * hd.mu Rgamma
              let x := seqCenterD hd P L n (gamma.1 : Nat)
              letI : TopologicalSpace (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).topology
              letI : ChartedSpace H (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).charted
              letI : IsManifold I ∞ (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).smooth
              letI : SigmaCompactSpace (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).sigmaCompact
              letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
              letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
                (X.obj (L.φ n)).t2TangentBundle
              ∃ e : OpenPartialHomeomorph (E × E) (E × E),
                IsNormalDiag (I := I) (X.obj (L.φ n))
                    (hcomplete.complete (L.φ n)) (hconn (L.φ n))
                    x (q gamma) (δ gamma) e (c := d.chart (L.φ n) x) ∧
                  NormalDiagFence (I := I) (X.obj (L.φ n))
                    x (q gamma) e (c := d.chart (L.φ n) x) ∧
                  ApproximatesLinearOn
                    (e.symm : E × E → E × E)
                    ((PhaseFlow.freeDiagCLE (E := E)).symm :
                      (E × E) →L[Real] (E × E))
                    e.target
                    (N * (T - PhaseFlow.phaseErr
                      (d.phaseK (2 * q gamma)))⁻¹ *
                      PhaseFlow.phaseErr (d.phaseK (2 * q gamma))) ∧
                  rho ≤ (d.chart (L.φ n) x).radius / 4 := by
  classical
  let N : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊
  let T : NNReal := N⁻¹
  obtain ⟨aq, aδ, aMin, haq, haδ, haMin, hscale⟩ :=
    d.exists_min_scale hcomplete hconn
  refine ⟨aMin, haMin, ?_⟩
  intro D P L pb r
  have hslot : ∀ gamma : LiveSlot L pb r,
      ∃ (q : NNReal) (δ : Real),
        let Rgamma := L.rInf (gamma.1 : Nat) + 1
        let rho := aMin * hd.mu Rgamma
        0 < q ∧ 0 < δ ∧ 0 < rho ∧ 2 * rho < (q : Real) ∧
          6 * (q : Real) < d.phaseRadius Rgamma ∧
          3 * d.metricC 1 * (2 * (q : Real)) ^ 2 ≤
            (2 / 3 : Real) * (q : Real) ∧
          PhaseFlow.phaseErr (d.phaseK (2 * q)) < T ∧
          N * (T - PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
              PhaseFlow.phaseErr (d.phaseK (2 * q)) < 1 / 24 ∧
          ∀ k (x : (X.obj k).M),
            hd.dist k x (X.obj k).basepoint ≤ Rgamma →
            letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
            letI : ChartedSpace H (X.obj k).M := (X.obj k).charted
            letI : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
            letI : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
            letI : T2Space (X.obj k).M := (X.obj k).t2
            letI : T2Space (TangentBundle I (X.obj k).M) :=
              (X.obj k).t2TangentBundle
            ∃ e : OpenPartialHomeomorph (E × E) (E × E),
              IsNormalDiag (I := I) (X.obj k) (hcomplete.complete k)
                  (hconn k) x q δ e (c := d.chart k x) ∧
                NormalDiagFence (I := I) (X.obj k) x q e
                  (c := d.chart k x) ∧
                ApproximatesLinearOn
                  (e.symm : E × E → E × E)
                  ((PhaseFlow.freeDiagCLE (E := E)).symm :
                    (E × E) →L[Real] (E × E))
                  e.target
                  (N * (T - PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
                    PhaseFlow.phaseErr (d.phaseK (2 * q))) ∧
                rho ≤ (d.chart k x).radius / 4 := by
    intro gamma
    let Rgamma := L.rInf (gamma.1 : Nat) + 1
    have hR : 0 ≤ Rgamma := by
      dsimp only [Rgamma]
      nlinarith [(L.rInf_mem (gamma.1 : Nat)).1]
    obtain ⟨q, δ, hq, hδ, _hqeq, _hδlower, hqWide, hqAcc,
        herr, hinvErr, hqMin, hbranch⟩ := hscale Rgamma hR
    refine ⟨q, δ, ?_⟩
    dsimp only
    refine ⟨hq, hδ, mul_pos haMin (hd.mu_pos Rgamma), hqMin,
      hqWide, hqAcc, herr, hinvErr, ?_⟩
    intro k x hx
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact
    let : T2Space (X.obj k).M := (X.obj k).t2
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    obtain ⟨e, he, hf, happrox, _hradius⟩ := hbranch k x hx
    have hphase :
        d.phaseRadius Rgamma ≤ (d.chart k x).radius / 4 := by
      rw [phaseRadius, d.radius_eq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd.mu_antitone hx) d.ratio_pos.le)
        (by norm_num)
    have hrhoPhase :
        aMin * hd.mu Rgamma < d.phaseRadius Rgamma := by
      nlinarith
    exact ⟨e, he, hf, happrox, (le_of_lt hrhoPhase).trans hphase⟩
  choose q δ hdata using hslot
  refine ⟨q, δ, ?_, ?_⟩
  · intro gamma
    rcases hdata gamma with
      ⟨hq, hδ, hrho, hqMin, hqWide, hqAcc, herr, hinvErr, _hbranch⟩
    exact ⟨hq, hδ, hrho, hqMin, hqWide, hqAcc, herr, hinvErr⟩
  filter_upwards [liveCenters_rInf hd P hre L pb r] with n hn
  intro gamma
  rcases hdata gamma with
    ⟨_hq, _hδ, _hrho, _hqMin, _hqWide, _hqAcc, _herr, _hinvErr,
      hbranch⟩
  exact hbranch (L.φ n) (seqCenterD hd P L n (gamma.1 : Nat))
    (hn gamma).le

end BoundedGeometryNormalChartData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Construction/ScaleSelection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Construction/ChartSolution.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold NNReal Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def HasLiveChartCenterSolution
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) {D : Real}
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real) (n : Nat)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L pb r → NNReal) (δ : LiveSlot L pb r → Real)
    (alpha : LiveSlot L pb r)
    (mu : Fin (pb.A r) → Real)
    (points : Fin (pb.A r) → (X.obj (L.φ n)).M)
    (join : (X.obj (L.φ n)).M → (X.obj (L.φ n)).M → Real →
      (X.obj (L.φ n)).M)
    (x : (X.obj (L.φ n)).M) (rad : Real)
    (hcm :
      letI : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
      letI : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
      letI : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
      letI : IsManifold I 1 (X.obj (L.φ n)).M := IsManifold.of_le
        (I := I) (M := (X.obj (L.φ n)).M) (n := ∞) (by decide)
      letI : SigmaCompactSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).sigmaCompact
      letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
      letI : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
      letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
        (X.obj (L.φ n)).t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
        Manifold.metrizableSpace I (X.obj (L.φ n)).M
      letI : T3Space (X.obj (L.φ n)).M := inferInstance
      letI : RiemannianBundle
          (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
        (X.obj (L.φ n)).riemBundle (I := I)
      letI : (z : (X.obj (L.φ n)).M) →
          InnerProductSpace Real (TangentSpace I z) :=
        (X.obj (L.φ n)).riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
          (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
        (X.obj (L.φ n)).riemBundle_cont (I := I)
      letI : EMetricSpace (X.obj (L.φ n)).M :=
        (X.obj (L.φ n)).emetricSpace (I := I)
      letI : CompleteSpace (X.obj (L.φ n)).M :=
        MetricComplete.complete (I := I) (X.obj (L.φ n))
          (hcomplete.complete (L.φ n))
      letI : MetricSpace (X.obj (L.φ n)).M :=
        HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
      CenterOfMassConditions (I := I) (X.obj (L.φ n)).metric mu points join x rad) : Prop :=
  HasChartCenterOfMassSolution (I := I) (X.obj (L.φ n))
    (hcomplete.complete (L.φ n)) (hconn (L.φ n))
    (seqCenterD hd P L n (alpha.1 : Nat))
    (d.chart (L.φ n) (seqCenterD hd P L n (alpha.1 : Nat)))
    (q := q alpha) (delta := δ alpha) mu points join x rad hcm

namespace BoundedGeometryNormalChartData

theorem has_live_chart_center_solution_of_cage
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) {D aMin : Real}
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (hre : hd.RealizesDistance) (L : NetLimitData hd D P)
    (pb : hd.PackingBound D) (r : Real) (k : Nat)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L pb r → NNReal) (δ : LiveSlot L pb r → Real)
    (hqdata : ∀ gamma : LiveSlot L pb r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * hd.mu Rgamma
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rho ∧
        2 * rho < (q gamma : Real) ∧
        6 * (q gamma : Real) < d.phaseRadius Rgamma ∧
        3 * d.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
          (2 / 3 : Real) * (q gamma : Real) ∧
        PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) <
          ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊⁻¹ ∧
        ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊ *
            (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊⁻¹ -
              PhaseFlow.phaseErr (d.phaseK (2 * q gamma)))⁻¹ *
            PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) < 1 / 24)
    (hbranch : ∀ gamma : LiveSlot L pb r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * hd.mu Rgamma
      let x0 := seqCenterD hd P L k (gamma.1 : Nat)
      letI : TopologicalSpace (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).topology
      letI : ChartedSpace H (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).charted
      letI : IsManifold I ∞ (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).smooth
      letI : SigmaCompactSpace (X.obj (L.φ k)).M :=
        (X.obj (L.φ k)).sigmaCompact
      letI : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
      letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
        (X.obj (L.φ k)).t2TangentBundle
      ∃ e : OpenPartialHomeomorph (E × E) (E × E),
        IsNormalDiag (I := I) (X.obj (L.φ k))
            (hcomplete.complete (L.φ k)) (hconn (L.φ k))
            x0 (q gamma) (δ gamma) e (c := d.chart (L.φ k) x0) ∧
          NormalDiagFence (I := I) (X.obj (L.φ k))
            x0 (q gamma) e (c := d.chart (L.φ k) x0) ∧
          ApproximatesLinearOn
            (e.symm : E × E → E × E)
            ((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))
            e.target
            (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))‖₊ *
              (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                  (E × E) →L[Real] (E × E))‖₊⁻¹ -
                PhaseFlow.phaseErr (d.phaseK (2 * q gamma)))⁻¹ *
              PhaseFlow.phaseErr (d.phaseK (2 * q gamma))) ∧
          rho ≤ (d.chart (L.φ k) x0).radius / 4)
    (alpha : LiveSlot L pb r) :
    letI : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
    letI : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
    letI : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
    letI : IsManifold I 1 (X.obj (L.φ k)).M := IsManifold.of_le
      (I := I) (M := (X.obj (L.φ k)).M) (n := ∞) (by decide)
    letI : SigmaCompactSpace (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).sigmaCompact
    letI : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
    letI : ConnectedSpace (X.obj (L.φ k)).M := hconn (L.φ k)
    letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ k)).M :=
      Manifold.metrizableSpace I (X.obj (L.φ k)).M
    letI : T3Space (X.obj (L.φ k)).M := inferInstance
    letI : RiemannianBundle
        (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
      (X.obj (L.φ k)).riemBundle (I := I)
    letI : (z : (X.obj (L.φ k)).M) →
        InnerProductSpace Real (TangentSpace I z) :=
      (X.obj (L.φ k)).riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
      (X.obj (L.φ k)).riemBundle_cont (I := I)
    letI : EMetricSpace (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).emetricSpace (I := I)
    letI : CompleteSpace (X.obj (L.φ k)).M :=
      MetricComplete.complete (I := I) (X.obj (L.φ k))
        (hcomplete.complete (L.φ k))
    letI : MetricSpace (X.obj (L.φ k)).M :=
      HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ k)).M)
    ∀ (mu : Fin (pb.A r) → Real)
        (points : Fin (pb.A r) → (X.obj (L.φ k)).M)
        (join : (X.obj (L.φ k)).M → (X.obj (L.φ k)).M → Real →
          (X.obj (L.φ k)).M)
        (x : (X.obj (L.φ k)).M) (rad : Real),
      ∀ h : CenterOfMassConditions (I := I) (X.obj (L.φ k)).metric
          mu points join x rad,
        ∑ i, mu i = 1 →
        x ∈ NetLimitData.hatBall (I := I) (X := X)
          hd D P L pb r k alpha.1 →
        ENNReal.ofReal
            (4 * L.lamInf (alpha.1 : Nat) + 2 * rad) <
          ENNReal.ofReal
            ((aMin * hd.mu (L.rInf (alpha.1 : Nat) + 1)) / 2) →
        HasLiveChartCenterSolution (I := I) d P L pb r k hcomplete hconn q δ alpha
          mu points join x rad h := by
  classical
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : IsManifold I 1 (X.obj (L.φ k)).M := IsManifold.of_le
    (I := I) (M := (X.obj (L.φ k)).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).sigmaCompact
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : ConnectedSpace (X.obj (L.φ k)).M := hconn (L.φ k)
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj (L.φ k)).M :=
    Manifold.metrizableSpace I (X.obj (L.φ k)).M
  let : T3Space (X.obj (L.φ k)).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ k)).riemBundle (I := I)
  let : (z : (X.obj (L.φ k)).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj (L.φ k)).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj (L.φ k)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ k)).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).emetricSpace (I := I)
  let : CompleteSpace (X.obj (L.φ k)).M :=
    MetricComplete.complete (I := I) (X.obj (L.φ k))
      (hcomplete.complete (L.φ k))
  let : MetricSpace (X.obj (L.φ k)).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ k)).M)
  intro mu points join x rad h hsum hxhat hradCage
  let x0 := seqCenterD hd P L k (alpha.1 : Nat)
  let rho0 := aMin * hd.mu (L.rInf (alpha.1 : Nat) + 1)
  rcases hqdata alpha with
    ⟨hq, _hδ, hρ, hρq, _hqWide, _hqAcc, _herr, hinvErr⟩
  rcases hbranch alpha with ⟨e, he, hf, happrox, hρInner⟩
  have hproper :
      (letI : MetricSpace (X.obj (L.φ k)).M := (P (L.φ k)).ms
       dist x x0) < 4 * L.lamInf (alpha.1 : Nat) := by
    simpa only [x0] using hat_dist_centerD hd P L pb r hxhat
  have hhd : hd.dist (L.φ k) x x0 <
      4 * L.lamInf (alpha.1 : Nat) := by
    rw [← ProperMetricOn.dist_eq hd hre P (L.φ k) x x0]
    exact hproper
  have hed : riemannianEDist I x x0 =
      ENNReal.ofReal (hd.dist (L.φ k) x x0) := by
    have : IsRiemannianManifold I (X.obj (L.φ k)).M :=
      ⟨fun _ _ => rfl⟩
    have hrealize := hre.edist_eq (L.φ k) x x0
    rw [← IsRiemannianManifold.out (I := I) x x0]
    exact hrealize
  have hpq : dist x0 x ≤ 4 * L.lamInf (alpha.1 : Nat) := by
    rw [dist_comm, HopfRinow.riemMetric_dist_eq, hed,
      ENNReal.toReal_ofReal (hre.dist_nonneg (L.φ k) x x0)]
    exact hhd.le
  let y := centerOfMass (I := I) (X.obj (L.φ k)).metric
    mu points join x rad h
  have hyMem : y ∈ Metric.closedBall x (2 * rad) := by
    simpa only [y] using centerOfMass.mem (I := I) h
  have hyDist : dist x0 y ≤
      4 * L.lamInf (alpha.1 : Nat) + 2 * rad := by
    calc
      dist x0 y ≤ dist x0 x + dist x y := dist_triangle _ _ _
      _ ≤ 4 * L.lamInf (alpha.1 : Nat) + 2 * rad := by
        have hxy : dist x y ≤ 2 * rad := by
          simpa only [dist_comm] using Metric.mem_closedBall.mp hyMem
        linarith
  have hptDist (i : Fin (pb.A r)) : dist x0 (points i) <
      4 * L.lamInf (alpha.1 : Nat) + 2 * rad := by
    calc
      dist x0 (points i) ≤ dist x0 x + dist x (points i) := dist_triangle _ _ _
      _ < 4 * L.lamInf (alpha.1 : Nat) + rad := by
        linarith [h.points_mem i]
      _ < 4 * L.lamInf (alpha.1 : Nat) + 2 * rad := by
        linarith [h.r_pos]
  have hriem_eq (a b : (X.obj (L.φ k)).M) :
      riemannianEDist I a b = ENNReal.ofReal (dist a b) := by
    rw [HopfRinow.riemMetric_dist_eq]
    exact (ENNReal.ofReal_toReal
      (riemannianEDist_ne_top (I := I) a b)).symm
  have hpairs : ∀ i, max (riemannianEDist I x0 y)
        (riemannianEDist I x0 (points i)) < ENNReal.ofReal (rho0 / 2) := by
    intro i
    rw [max_lt_iff, hriem_eq, hriem_eq]
    constructor
    · exact (ENNReal.ofReal_le_ofReal hyDist).trans_lt
        (by simpa only [rho0] using hradCage)
    · exact (ENNReal.ofReal_lt_ofReal_iff
        (by nlinarith [h.r_pos, show 0 ≤ dist x0 x from dist_nonneg])).2
          (hptDist i) |>.trans
            (by simpa only [rho0] using hradCage)
  have hc4 : (d.chart (L.φ k) x0).radius / 4 ≤
      (d.chart (L.φ k) x0).radius := by
    nlinarith [(d.chart (L.φ k) x0).radius_pos]
  have hsub4 : Metric.ball (0 : E) ((d.chart (L.φ k) x0).radius / 4) ⊆
      Metric.ball (0 : E) (d.chart (L.φ k) x0).radius :=
    Metric.ball_subset_ball hc4
  let mb : (d.chart (L.φ k) x0).MetricBounds (X.obj (L.φ k)).metric :=
    { C := d.metricC
      C_nonneg := d.metricC_nonneg
      radius := (d.chart (L.φ k) x0).radius / 4
      radius_pos := by linarith [(d.chart (L.φ k) x0).radius_pos]
      equiv := fun z hz v => (d.metricBounds (L.φ k) x0).equiv z (hsub4 hz) v
      deriv := fun q z hz => (d.metricBounds (L.φ k) x0).deriv q z (hsub4 hz) }
  have hmb : mb.radius = (d.chart (L.φ k) x0).radius / 4 := rfl
  have hsol := SeqBallNormalChartData.center_of_mass_satisfies_normal_coordinate_equation
    (SeqBallNormalChartData.ofBoundedGeometryNormalChartData d)
    (L.φ k) (hcomplete.complete (L.φ k))
    (hconn (L.φ k)) x0 hq he hf happrox
    (by
      exact hinvErr.trans (by norm_num)) mb mu points join x rad hsum h hmb hρ hρq
      hρInner hpairs
  exact ⟨hq, e, he, hf, by
    simpa only [x0, y, rho0,
      SeqBallNormalChartData.ofBoundedGeometryNormalChartData] using hsol⟩

theorem exists_live_chart_center_solutions
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hre : hd.RealizesDistance)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M) :
    let N : NNReal :=
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊
    let T : NNReal := N⁻¹
    ∃ aMin : Real, 0 < aMin ∧
      ∀ {D : Real} (hD : 0 < D)
        (hphys : 8 * Real.exp hd.C < aMin * D)
        (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
        (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real),
        ∃ q : LiveSlot L pb r → NNReal,
          ∃ δ : LiveSlot L pb r → Real,
            (∀ gamma : LiveSlot L pb r,
              let Rgamma := L.rInf (gamma.1 : Nat) + 1
              let rho := aMin * hd.mu Rgamma
              0 < q gamma ∧ 0 < δ gamma ∧ 0 < rho ∧
                2 * rho < (q gamma : Real) ∧
                6 * (q gamma : Real) < d.phaseRadius Rgamma ∧
                3 * d.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
                  (2 / 3 : Real) * (q gamma : Real) ∧
                PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) < T ∧
                N * (T - PhaseFlow.phaseErr
                    (d.phaseK (2 * q gamma)))⁻¹ *
                    PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) < 1 / 24) ∧
            ∀ᶠ n in Filter.atTop,
              letI : TopologicalSpace (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).topology
              letI : ChartedSpace H (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).charted
              letI : IsManifold I ∞ (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).smooth
              letI : IsManifold I 1 (X.obj (L.φ n)).M := IsManifold.of_le
                (I := I) (M := (X.obj (L.φ n)).M) (n := ∞) (by decide)
              letI : SigmaCompactSpace (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).sigmaCompact
              letI : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
              letI : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
              letI : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
                (X.obj (L.φ n)).t2TangentBundle
              letI : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
                Manifold.metrizableSpace I (X.obj (L.φ n)).M
              letI : T3Space (X.obj (L.φ n)).M := inferInstance
              letI : RiemannianBundle
                  (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
                (X.obj (L.φ n)).riemBundle (I := I)
              letI : (z : (X.obj (L.φ n)).M) →
                  InnerProductSpace Real (TangentSpace I z) :=
                (X.obj (L.φ n)).riemInner (I := I)
              letI : IsContinuousRiemannianBundle E
                  (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
                (X.obj (L.φ n)).riemBundle_cont (I := I)
              letI : EMetricSpace (X.obj (L.φ n)).M :=
                (X.obj (L.φ n)).emetricSpace (I := I)
              letI : CompleteSpace (X.obj (L.φ n)).M :=
                MetricComplete.complete (I := I) (X.obj (L.φ n))
                  (hcomplete.complete (L.φ n))
              letI : MetricSpace (X.obj (L.φ n)).M :=
                HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
              (∀ gamma : LiveSlot L pb r,
                let Rgamma := L.rInf (gamma.1 : Nat) + 1
                let rho := aMin * hd.mu Rgamma
                let x0 := seqCenterD hd P L n (gamma.1 : Nat)
                ∃ e : OpenPartialHomeomorph (E × E) (E × E),
                  IsNormalDiag (I := I) (X.obj (L.φ n))
                      (hcomplete.complete (L.φ n)) (hconn (L.φ n))
                      x0 (q gamma) (δ gamma) e
                      (c := d.chart (L.φ n) x0) ∧
                    NormalDiagFence (I := I) (X.obj (L.φ n))
                      x0 (q gamma) e (c := d.chart (L.φ n) x0) ∧
                    ApproximatesLinearOn
                      (e.symm : E × E → E × E)
                      ((PhaseFlow.freeDiagCLE (E := E)).symm :
                        (E × E) →L[Real] (E × E))
                      e.target
                      (N * (T - PhaseFlow.phaseErr
                        (d.phaseK (2 * q gamma)))⁻¹ *
                        PhaseFlow.phaseErr (d.phaseK (2 * q gamma))) ∧
                    rho ≤ (d.chart (L.φ n) x0).radius / 4) ∧
              ∀ (alpha : LiveSlot L pb r)
                (s : Set (X.obj (L.φ n)).M)
                (hs : s ⊆ NetLimitData.hatBall (I := I) (X := X)
                  hd D P L pb r n alpha.1)
                (mu : (X.obj (L.φ n)).M → Fin (pb.A r) → Real)
                (hmu : centerAverage.WeightDataOn s
                  (fun _ : Fin (pb.A r) => Set.univ) mu)
                (pointsSeq : Nat → Nat → (X.obj (L.φ n)).M →
                  Fin (pb.A r) → (X.obj (L.φ n)).M)
                (hpts : ∀ gamma : Fin (pb.A r), ∀ epsilon : Real,
                  0 < epsilon → ∃ N : Nat,
                    ∀ a ≥ N, ∀ b ≥ N,
                      ∀ x ∈ s, mu x gamma ≠ 0 →
                        dist x (pointsSeq a b x gamma) < epsilon),
                  ∃ radSeq : Nat → Nat → (X.obj (L.φ n)).M → Real,
                    (∀ a b x, x ∈ s → 0 < radSeq a b x) ∧
                    (∀ a b x, x ∈ s → ∀ gamma, mu x gamma ≠ 0 →
                      dist x (pointsSeq a b x gamma) < radSeq a b x) ∧
                    (∀ epsilon > 0, ∃ N : Nat,
                      ∀ a ≥ N, ∀ b ≥ N,
                        ∀ x ∈ s, radSeq a b x < epsilon) ∧
                    ∃ N : Nat, ∀ a ≥ N, ∀ b ≥ N,
                      ∀ x ∈ s,
                        let join := minJoin (I := I) (X.obj (L.φ n)).metric
                          (normal_enorm (I := I) (X.obj (L.φ n)))
                        let points := centerAverage.activeFill mu (pointsSeq a b)
                          (fun y => y) x
                        ∃ hcm : CenterOfMassConditions (I := I)
                            (X.obj (L.φ n)).metric (mu x) points join x
                            (radSeq a b x),
                          HasLiveChartCenterSolution (I := I) d P L pb r n hcomplete hconn
                            q δ alpha (mu x) points join x (radSeq a b x) hcm := by
  classical
  let N : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊
  let T : NNReal := N⁻¹
  obtain ⟨aMin, haMin, hmin⟩ :=
    d.exists_center_of_mass_scale hre hcomplete hconn
  refine ⟨aMin, haMin, ?_⟩
  intro D hD hphys P L pb r
  obtain ⟨q, δ, hqdata, hbranch⟩ := hmin P L pb r
  refine ⟨q, δ, ?_, ?_⟩
  · simpa only [N, T] using hqdata
  filter_upwards [hbranch] with n hn
  let : TopologicalSpace (X.obj (L.φ n)).M := (X.obj (L.φ n)).topology
  let : ChartedSpace H (X.obj (L.φ n)).M := (X.obj (L.φ n)).charted
  let : IsManifold I ∞ (X.obj (L.φ n)).M := (X.obj (L.φ n)).smooth
  let : IsManifold I 1 (X.obj (L.φ n)).M := IsManifold.of_le
    (I := I) (M := (X.obj (L.φ n)).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj (L.φ n)).M :=
    (X.obj (L.φ n)).sigmaCompact
  let : T2Space (X.obj (L.φ n)).M := (X.obj (L.φ n)).t2
  let : ConnectedSpace (X.obj (L.φ n)).M := hconn (L.φ n)
  let : T2Space (TangentBundle I (X.obj (L.φ n)).M) :=
    (X.obj (L.φ n)).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj (L.φ n)).M :=
    Manifold.metrizableSpace I (X.obj (L.φ n)).M
  let : T3Space (X.obj (L.φ n)).M := inferInstance
  let : RiemannianBundle
      (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ n)).riemBundle (I := I)
  let : (z : (X.obj (L.φ n)).M) →
      InnerProductSpace Real (TangentSpace I z) :=
    (X.obj (L.φ n)).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : (X.obj (L.φ n)).M ↦ TangentSpace I z) :=
    (X.obj (L.φ n)).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj (L.φ n)).M :=
    (X.obj (L.φ n)).emetricSpace (I := I)
  let : CompleteSpace (X.obj (L.φ n)).M :=
    MetricComplete.complete (I := I) (X.obj (L.φ n))
      (hcomplete.complete (L.φ n))
  let : MetricSpace (X.obj (L.φ n)).M :=
    HopfRinow.riemMetricSpace (I := I) (M := (X.obj (L.φ n)).M)
  refine ⟨?_, ?_⟩
  · simpa only [N, T] using hn
  intro alpha s hs mu hmu pointsSeq hpts
  obtain ⟨radSeq, hpos, hactive, htail⟩ :=
    centerAverage.exists_active_radius
      (s := s) (target := fun x => x)
      (μSeq := fun _ _ => mu) (pointsSeq := pointsSeq) hpts
  refine ⟨radSeq, ?_, ?_, htail, ?_⟩
  · intro a b x _hx
    exact hpos a b x
  · intro a b x hx gamma hne
    exact hactive a b x hx gamma hne
  · have htail3 : ∀ epsilon > 0, ∃ N : Nat,
        ∀ a ≥ N, ∀ b ≥ N, ∀ x ∈ s,
          3 * radSeq a b x < epsilon := by
      intro epsilon hepsilon
      obtain ⟨N0, hN0⟩ :=
        htail (epsilon / 3) (div_pos hepsilon (by norm_num))
      refine ⟨N0, ?_⟩
      intro a ha b hb x hx
      nlinarith [hN0 a ha b hb x hx]
    obtain ⟨N0, hN0⟩ := eventually_cage_radius_bound hd hD haMin hphys P L pb r n
      s (fun a b x => 3 * radSeq a b x) htail3
    refine ⟨N0, ?_⟩
    intro a ha b hb x hx
    let points := centerAverage.activeFill mu (pointsSeq a b) (fun y => y) x
    let join := minJoin (I := I) (X.obj (L.φ n)).metric
      (normal_enorm (I := I) (X.obj (L.φ n)))
    let x0 := seqCenterD hd P L n (alpha.1 : Nat)
    let rho0 := aMin * hd.mu (L.rInf (alpha.1 : Nat) + 1)
    rcases hqdata alpha with
      ⟨hq, _hδ, hρ, hρq, _hqWide, hqAcc, _herr, hinvErr⟩
    rcases hn alpha with ⟨e, he, hf, happrox, hρInner⟩
    have hproper :
        (letI : MetricSpace (X.obj (L.φ n)).M := (P (L.φ n)).ms
         dist x x0) < 4 * L.lamInf (alpha.1 : Nat) := by
      simpa only [x0] using hat_dist_centerD hd P L pb r (hs hx)
    have hhd : hd.dist (L.φ n) x x0 <
        4 * L.lamInf (alpha.1 : Nat) := by
      rw [← ProperMetricOn.dist_eq hd hre P (L.φ n) x x0]
      exact hproper
    have hed : riemannianEDist I x x0 =
        ENNReal.ofReal (hd.dist (L.φ n) x x0) := by
      have : IsRiemannianManifold I (X.obj (L.φ n)).M :=
        ⟨fun _ _ => rfl⟩
      have hrealize := hre.edist_eq (L.φ n) x x0
      rw [← IsRiemannianManifold.out (I := I) x x0]
      exact hrealize
    have hpq : dist x0 x ≤ 4 * L.lamInf (alpha.1 : Nat) := by
      rw [dist_comm, HopfRinow.riemMetric_dist_eq, hed,
        ENNReal.toReal_ofReal (hre.dist_nonneg (L.φ n) x x0)]
      exact hhd.le
    have hptsFilled : ∀ gamma, dist x (points gamma) < radSeq a b x := by
      simpa only [points] using centerAverage.activeFill_close
        (g := (X.obj (L.φ n)).metric) (μ := mu) (points := pointsSeq a b)
          (qstar := fun y => y) (x := x) (hpos a b x)
          (hactive a b x hx)
    have hcage6 : ENNReal.ofReal
          (4 * L.lamInf (alpha.1 : Nat) + 6 * radSeq a b x) <
        ENNReal.ofReal (rho0 / 2) := by
      have hc := hN0 a ha b hb x hx alpha
      have heq : 4 * L.lamInf (alpha.1 : Nat) +
          2 * (3 * radSeq a b x) =
          4 * L.lamInf (alpha.1 : Nat) + 6 * radSeq a b x := by
        ring
      rw [heq] at hc
      simpa only [rho0] using hc
    have hstrict : StrictDistanceConvexity (I := I) (X.obj (L.φ n)).metric
        points join x (radSeq a b x) := by
      simpa only [points, join, x0, rho0] using
        d.strict_distance_convexity (L.φ n) (hcomplete.complete (L.φ n))
          (hconn (L.φ n)) x0 hq he hf happrox hinvErr hqAcc
          points x (radSeq a b x) (4 * L.lamInf (alpha.1 : Nat))
          hρInner hρ hρq (hpos a b x) hpq hptsFilled hcage6
    have hcm : CenterOfMassConditions (I := I) (X.obj (L.φ n)).metric
        (mu x) points join x (radSeq a b x) := by
      simpa only [points, join] using
        centerAverage.inputOfFillSelf (I := I)
          (g := (X.obj (L.φ n)).metric) (μ := mu)
          (points := pointsSeq a b) (join := join) (r := radSeq a b)
          (qstar := fun y => y) x
          (inferInstance : CompleteSpace (X.obj (L.φ n)).M)
          (hpos a b x)
          (hactive a b x hx) (hmu.nonneg x hx) (hmu.pos x hx) hstrict
    have hradCage : ENNReal.ofReal
          (4 * L.lamInf (alpha.1 : Nat) + 2 * radSeq a b x) <
        ENNReal.ofReal (rho0 / 2) := by
      apply (ENNReal.ofReal_le_ofReal ?_).trans_lt hcage6
      nlinarith [hpos a b x]
    refine ⟨hcm, ?_⟩
    have hout := d.has_live_chart_center_solution_of_cage
      P hre L pb r n hcomplete hconn
      q δ hqdata hn alpha (mu x) points join x (radSeq a b x) hcm
      (hmu.sum_one x hx) (hs hx) hradCage
    simpa only [points, join] using hout

end BoundedGeometryNormalChartData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/CenterOfMass/Construction/ChartSolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DistanceComparison.lean ======
section



open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E]
variable [NormedSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank Real E)] in
theorem MetricIsometry.normal_transition_dist_le
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I)) (x y : Y.M)
    {U V : Set E}
    (hx : NormalCoordMetricEquivOn (I := I) Y x U)
    (hy : NormalCoordMetricEquivOn (I := I) Y y V) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ∀ {u v : E},
      (∀ z ∈ segment Real u v,
        z ∈ (expMapDiffeo (I := I) Y.metric x).source) →
      (∀ z ∈ segment Real u v,
        expMapDiffeo (I := I) Y.metric x z ∈
          (normalChartAt (I := I) Y.metric y).source) →
      segment Real u v ⊆ U →
      Set.MapsTo (normalTransition (I := I) Y x y)
        (segment Real u v) V →
      dist (normalTransition (I := I) Y x y u)
          (normalTransition (I := I) Y x y v) ≤ 2 * dist u v := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro u v hsrc htgt hU hV
  let T := normalTransition (I := I) Y x y
  have hdiff : ∀ z ∈ segment Real u v, DifferentiableAt Real T z := by
    intro z hz
    have hdx : MDifferentiableAt 𝓘(Real, E) I
        (expMapDiffeo (I := I) Y.metric x) z :=
      ((expMapDiffeo (I := I) Y.metric x).contMDiffOn_toFun.mdifferentiableOn
        one_ne_zero z (hsrc z hz)).mdifferentiableAt
          ((expMapDiffeo (I := I) Y.metric x).open_source.mem_nhds (hsrc z hz))
    have hcy : MDifferentiableAt I 𝓘(Real, E)
        (normalChartAt (I := I) Y.metric y)
        (expMapDiffeo (I := I) Y.metric x z) :=
      ((normalChartAt (I := I) Y.metric y).contMDiffOn_toFun.mdifferentiableOn
        one_ne_zero _ (htgt z hz)).mdifferentiableAt
          ((normalChartAt (I := I) Y.metric y).open_source.mem_nhds (htgt z hz))
    apply mdifferentiableAt_iff_differentiableAt.mp
    change MDifferentiableAt 𝓘(Real, E) 𝓘(Real, E)
      ((normalChartAt (I := I) Y.metric y).toPartialEquiv ∘
        (expMapDiffeo (I := I) Y.metric x).toPartialEquiv) z
    exact hcy.comp z hdx
  have hbound : ∀ z ∈ segment Real u v, ‖fderiv Real T z‖ ≤ 2 := by
    intro z hz
    exact MetricIsometry.normal_fderiv_le_two (I := I) Y x y hx hy
      (hsrc z hz) (htgt z hz) (hU hz) (hV hz)
  have hmean := (convex_segment u v).norm_image_sub_le_of_norm_fderiv_le
    hdiff hbound (left_mem_segment Real u v) (right_mem_segment Real u v)
  calc
    dist (normalTransition (I := I) Y x y u)
        (normalTransition (I := I) Y x y v) =
        ‖T v - T u‖ := by rw [dist_eq_norm, norm_sub_rev]
    _ ≤ 2 * ‖v - u‖ := hmean
    _ = 2 * dist u v := by rw [← dist_eq_norm, dist_comm]

section ProviderDistance

variable {F : Type uE} [NormedAddCommGroup F] [InnerProductSpace Real F]
variable [FiniteDimensional Real F] [CompleteSpace F]
variable [NeZero (Module.finrank Real F)]
variable {H' : Type uH} [TopologicalSpace H']
variable {J : ModelWithCorners Real F H'} [J.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ F)] in
omit [CompleteSpace F] [J.Boundaryless] in
theorem NormalBallChart.MetricEquivOn.hom_dist_le
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := J))
    (P : ProperMetricOn (I := J) Y) {c : Y.M} :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H' Y.M := Y.charted
    letI : IsManifold J ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle J Y.M) := Y.t2TangentBundle
    letI : MetricSpace Y.M := P.ms
    ∀ (chi : NormalBallChart (I := J) c) {U : Set F},
      chi.MetricEquivOn Y.metric U →
      U ⊆ chi.hom.source →
      ∀ {u v : F}, segment Real u v ⊆ U →
        dist (chi.hom u) (chi.hom v) ≤ Real.sqrt 2 * dist u v := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H' Y.M := Y.charted
  let : IsManifold J ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle J Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := P.ms
  intro chi U h hUsrc u v hseg
  let : RiemannianBundle (fun y : Y.M => TangentSpace J y) :=
    ⟨Y.metric.toRiemannianMetric⟩
  let eta := ContinuousAffineMap.lineMap (R := Real) u v
  let gamma : Real → Y.M := chi.hom ∘ eta
  have hetaU : MapsTo eta (Set.Icc (0 : Real) 1) U := by
    intro t ht
    apply hseg
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  have hetaSource : MapsTo eta (Set.Icc (0 : Real) 1) chi.hom.source :=
    fun _ ht => hUsrc (hetaU ht)
  have hetaSmooth : ContMDiffOn 𝓘(Real, Real) 𝓘(Real, F) 1 eta
      (Set.Icc (0 : Real) 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact eta.contDiff.contDiffOn
  have hgammaSmooth : ContMDiffOn 𝓘(Real, Real) J 1 gamma
      (Set.Icc (0 : Real) 1) :=
    chi.hom.contMDiffOn.comp hetaSmooth hetaSource
  have hgammaZero : gamma 0 = chi.hom u := by
    simp only [gamma, Function.comp_apply, eta,
      ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero]
  have hgammaOne : gamma 1 = chi.hom v := by
    simp only [gamma, Function.comp_apply, eta,
      ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_one]
  have hpoint : ∀ t ∈ Set.Icc (0 : Real) 1,
      ‖mfderiv 𝓘(Real, Real) J gamma t 1‖ₑ ≤
        ENNReal.ofReal (Real.sqrt 2 * dist u v) := by
    intro t ht
    have heDiff : MDifferentiableAt 𝓘(Real, F) J chi.hom (eta t) :=
      chi.hom.mdifferentiableAt one_ne_zero (hetaSource ht)
    have hetaDiff : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, F) eta t := by
      rw [mdifferentiableAt_iff_differentiableAt]
      exact eta.differentiableAt
    have hchain : mfderiv 𝓘(Real, Real) J gamma t 1 =
        mfderiv 𝓘(Real, F) J chi.hom (eta t)
          (mfderiv 𝓘(Real, Real) 𝓘(Real, F) eta t 1) := by
      rw [show gamma = chi.hom ∘ eta from rfl,
        mfderiv_comp t heDiff hetaDiff]
      rfl
    have hetaDeriv : mfderiv 𝓘(Real, Real) 𝓘(Real, F) eta t 1 = v - u := by
      rw [mfderiv_eq_fderiv]
      rw [eta.fderiv]
      change ((AffineMap.lineMap u v).linear : Real →ₗ[Real] F) 1 = v - u
      rw [AffineMap.lineMap_linear]
      simp
    rw [hchain, hetaDeriv, ← ofReal_norm,
      norm_eq_sqrt_real_inner]
    refine ENNReal.ofReal_le_ofReal ?_
    have hub := (h (eta t) (hetaU ht) (v - u)).2
    calc
      Real.sqrt (Y.metric.inner (chi.hom (eta t))
          (mfderiv 𝓘(Real, F) J chi.hom (eta t) (v - u))
          (mfderiv 𝓘(Real, F) J chi.hom (eta t) (v - u))) =
          Real.sqrt (chi.metric Y.metric (eta t) (v - u) (v - u)) := by
            rw [chi.metric_apply]
      _ ≤ Real.sqrt (2 * ‖v - u‖ ^ 2) := Real.sqrt_le_sqrt hub
      _ = Real.sqrt 2 * dist u v := by
        rw [Real.sqrt_mul (by norm_num : (0 : Real) ≤ 2),
          Real.sqrt_sq (norm_nonneg (v - u)), dist_eq_norm, norm_sub_rev]
  have hriem : Manifold.riemannianEDist J (chi.hom u) (chi.hom v) ≤
      ENNReal.ofReal (Real.sqrt 2 * dist u v) := by
    have hpath : Manifold.riemannianEDist J (chi.hom u) (chi.hom v) ≤
        Manifold.pathELength J gamma 0 1 :=
      Manifold.riemannianEDist_le_pathELength hgammaSmooth hgammaZero
        hgammaOne zero_le_one
    refine hpath.trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    calc
      ∫⁻ t in Set.Icc (0 : Real) 1,
          ‖mfderiv 𝓘(Real, Real) J gamma t 1‖ₑ ≤
          ∫⁻ _ in Set.Icc (0 : Real) 1,
            ENNReal.ofReal (Real.sqrt 2 * dist u v) :=
        MeasureTheory.setLIntegral_mono' measurableSet_Icc hpoint
      _ = ENNReal.ofReal (Real.sqrt 2 * dist u v) *
          MeasureTheory.volume (Set.Icc (0 : Real) 1) :=
        MeasureTheory.setLIntegral_const _ _
      _ = ENNReal.ofReal (Real.sqrt 2 * dist u v) := by
        rw [Real.volume_Icc]
        norm_num
  have hreal : Manifold.riemannianEDist J (chi.hom u) (chi.hom v) =
      ENNReal.ofReal (dist (chi.hom u) (chi.hom v)) := by
    rw [← P.realizes (chi.hom u) (chi.hom v)]
    let : EMetricSpace Y.M := Y.emetricSpace (I := J)
    exact (IsRiemannianManifold.out (I := J) (chi.hom u) (chi.hom v)).symm
  rw [hreal] at hriem
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hriem

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace F] in
theorem NormalBallChart.MetricEquivOn.inv_dist_le
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := J))
    (hcomplete : MetricComplete (I := J) Y)
    (hconn :
      letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (hEnorm :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H' Y.M := Y.charted
      letI : IsManifold J ∞ Y.M := Y.smooth
      letI : RiemannianBundle (fun x : Y.M ↦ TangentSpace J x) :=
        Y.riemBundle (I := J)
      ∀ (x : Y.M) (v : TangentSpace J x),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (Y.metric.inner x v v)))
    {c : Y.M} (chi : NormalChartAt (I := J) Y c) {U : Set F}
    (h :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H' Y.M := Y.charted
      letI : IsManifold J ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle J Y.M) := Y.t2TangentBundle
      chi.MetricEquivOn Y.metric U)
    {x y : Y.M}
    (hjoin :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H' Y.M := Y.charted
      letI : IsManifold J ∞ Y.M := Y.smooth
      letI : IsManifold J 1 Y.M := IsManifold.of_le
        (I := J) (M := Y.M) (n := ∞) (by decide)
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : ConnectedSpace Y.M := hconn
      letI : T2Space (TangentBundle J Y.M) := Y.t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace Y.M :=
        Manifold.metrizableSpace J Y.M
      letI : T3Space Y.M := inferInstance
      letI : RiemannianBundle (fun z : Y.M ↦ TangentSpace J z) :=
        Y.riemBundle (I := J)
      letI : (z : Y.M) → InnerProductSpace Real (TangentSpace J z) :=
        Y.riemInner (I := J)
      letI : IsContinuousRiemannianBundle F
          (fun z : Y.M ↦ TangentSpace J z) := Y.riemBundle_cont (I := J)
      letI : EMetricSpace Y.M := Y.emetricSpace (I := J)
      letI : CompleteSpace Y.M :=
        MetricComplete.complete (I := J) Y hcomplete
      Set.MapsTo (minJoin (I := J) Y.metric hEnorm x y)
        (Set.Icc (0 : Real) 1)
        (chi.hom.target ∩ chi.inv ⁻¹' U)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H' Y.M := Y.charted
    letI : IsManifold J ∞ Y.M := Y.smooth
    letI : IsManifold J 1 Y.M := IsManifold.of_le
      (I := J) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle J Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace J Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun z : Y.M ↦ TangentSpace J z) :=
      Y.riemBundle (I := J)
    letI : (z : Y.M) → InnerProductSpace Real (TangentSpace J z) :=
      Y.riemInner (I := J)
    letI : IsContinuousRiemannianBundle F
        (fun z : Y.M ↦ TangentSpace J z) := Y.riemBundle_cont (I := J)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := J)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := J) Y hcomplete
    dist (chi.inv x) (chi.inv y) ≤
      Real.sqrt 2 * (riemannianEDist J x y).toReal := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H' Y.M := Y.charted
  let : IsManifold J ∞ Y.M := Y.smooth
  let : IsManifold J 1 Y.M := IsManifold.of_le
    (I := J) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle J Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace J Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun z : Y.M ↦ TangentSpace J z) :=
    Y.riemBundle (I := J)
  let : (z : Y.M) → InnerProductSpace Real (TangentSpace J z) :=
    Y.riemInner (I := J)
  let : IsContinuousRiemannianBundle F
      (fun z : Y.M ↦ TangentSpace J z) := Y.riemBundle_cont (I := J)
  let : EMetricSpace Y.M := Y.emetricSpace (I := J)
  let : CompleteSpace Y.M := MetricComplete.complete (I := J) Y hcomplete
  let w : TangentSpace J x := minimizingVec (I := J) Y.metric hEnorm x y
  let gamma : Real → Y.M := minJoin (I := J) Y.metric hEnorm x y
  let eta : Real → F := chi.inv ∘ gamma
  let d : Real := (riemannianEDist J x y).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hgammaCont : Continuous gamma := by
    simpa only [gamma] using minJoin_cont (I := J) Y.metric hEnorm x y
  have hdiff : ∀ t ∈ Set.Icc (0 : Real) 1,
      DifferentiableAt Real eta t := by
    intro t ht
    have hgammaDiff : MDifferentiableAt 𝓘(Real, Real) J gamma t := by
      have hs := intrinsicGeodesic_contMDiffOn
        (I := J) Y.metric hEnorm x w
      have hm := hs.mdifferentiableOn one_ne_zero t (Set.mem_univ t)
      change MDifferentiableAt 𝓘(Real, Real) J
        (intrinsicGeodesic (I := J) Y.metric hEnorm x w) t
      exact hm.mdifferentiableAt (isOpen_univ.mem_nhds (Set.mem_univ t))
    have hinvDiff : MDifferentiableAt J 𝓘(Real, F) chi.inv (gamma t) :=
      (chi.hom.symm.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _
        (hjoin ht).1).mdifferentiableAt
          (chi.hom.open_target.mem_nhds (hjoin ht).1)
    exact mdifferentiableAt_iff_differentiableAt.mp
      (by simpa only [eta] using hinvDiff.comp t hgammaDiff)
  have hbound : ∀ t ∈ Set.Icc (0 : Real) 1,
      ‖deriv eta t‖ ≤ Real.sqrt 2 * d := by
    intro t ht
    have hgammaDiff : MDifferentiableAt 𝓘(Real, Real) J gamma t := by
      have hs := intrinsicGeodesic_contMDiffOn
        (I := J) Y.metric hEnorm x w
      have hm := hs.mdifferentiableOn one_ne_zero t (Set.mem_univ t)
      change MDifferentiableAt 𝓘(Real, Real) J
        (intrinsicGeodesic (I := J) Y.metric hEnorm x w) t
      exact hm.mdifferentiableAt (isOpen_univ.mem_nhds (Set.mem_univ t))
    have hinvDiff : MDifferentiableAt J 𝓘(Real, F) chi.inv (gamma t) :=
      (chi.hom.symm.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _
        (hjoin ht).1).mdifferentiableAt
          (chi.hom.open_target.mem_nhds (hjoin ht).1)
    have hetaDiff : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, F) eta t := by
      simpa only [eta] using hinvDiff.comp t hgammaDiff
    have hetaSource : eta t ∈ chi.hom.source :=
      chi.hom.map_target (hjoin ht).1
    have hhomDiff : MDifferentiableAt 𝓘(Real, F) J chi.hom (eta t) :=
      (chi.hom.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _ hetaSource)
        |>.mdifferentiableAt (chi.hom.open_source.mem_nhds hetaSource)
    have hnear : ∀ᶠ s in nhds t, gamma s ∈ chi.hom.target :=
      hgammaCont.continuousAt.eventually
        (chi.hom.open_target.mem_nhds (hjoin ht).1)
    have heq : chi.hom ∘ eta =ᶠ[nhds t] gamma := by
      filter_upwards [hnear] with s hs
      change chi.hom (chi.hom.symm (gamma s)) = gamma s
      exact chi.hom.right_inv hs
    have hcomp :
        (mfderiv 𝓘(Real, F) J chi.hom (eta t)).comp
            (mfderiv 𝓘(Real, Real) 𝓘(Real, F) eta t) =
          mfderiv 𝓘(Real, Real) J gamma t := by
      have hpoint : chi.hom (eta t) = gamma t := by
        change chi.hom (chi.hom.symm (gamma t)) = gamma t
        exact chi.hom.right_inv (hjoin ht).1
      have hpointComp : ((chi.hom : F → Y.M) ∘ eta) t = gamma t := by
        simpa only [Function.comp_apply] using hpoint
      have hderiv := Filter.EventuallyEq.mfderiv_eq
        (I := 𝓘(Real, Real)) (I' := J) heq
      rw [mfderiv_comp t hhomDiff hetaDiff] at hderiv
      rw [hpointComp] at hderiv
      rw [hpoint] at hderiv ⊢
      have hcast :
          (tangentSpaceCast J (gamma t) (gamma t) :
            TangentSpace J (gamma t) →L[Real] TangentSpace J (gamma t)) =
          ContinuousLinearMap.id Real _ := by
        apply ContinuousLinearMap.ext
        intro v
        rfl
      rw [hcast] at hderiv
      simpa only [ContinuousLinearMap.id_comp] using hderiv
    have hetaVelocity : mfderiv 𝓘(Real, Real) 𝓘(Real, F) eta t 1 =
        deriv eta t := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv
    have hvel : mfderiv 𝓘(Real, F) J chi.hom (eta t) (deriv eta t) =
        mfderiv 𝓘(Real, Real) J gamma t 1 := by
      have hv := DFunLike.congr_fun hcomp (1 : Real)
      change (mfderiv 𝓘(Real, F) J chi.hom (eta t))
          (mfderiv 𝓘(Real, Real) 𝓘(Real, F) eta t 1) =
        mfderiv 𝓘(Real, Real) J gamma t 1 at hv
      rw [hetaVelocity] at hv
      exact hv
    have hlaunch : Y.metric.inner x w w = d ^ 2 := by
      have hnonneg : 0 ≤ Y.metric.inner x w w :=
        gInner_self_nonneg (I := J) Y.metric x w
      calc
        Y.metric.inner x w w = (Real.sqrt (Y.metric.inner x w w)) ^ 2 :=
          (Real.sq_sqrt hnonneg).symm
        _ = d ^ 2 := by
          rw [minimizingVec_len (I := J) Y.metric hEnorm x y]
    have hspeed : Y.metric.inner (gamma t)
          (mfderiv 𝓘(Real, Real) J gamma t 1)
          (mfderiv 𝓘(Real, Real) J gamma t 1) = d ^ 2 := by
      calc
        _ = Y.metric.inner x w w := by
          change Y.metric.inner
            (intrinsicGeodesic (I := J) Y.metric hEnorm x w t)
              (mfderiv 𝓘(Real, Real) J
                (intrinsicGeodesic (I := J) Y.metric hEnorm x w) t 1)
              (mfderiv 𝓘(Real, Real) J
                (intrinsicGeodesic (I := J) Y.metric hEnorm x w) t 1) =
            Y.metric.inner x w w
          exact intrinsicGeodesic_speedSq_eq (I := J) Y.metric hEnorm x w t
        _ = d ^ 2 := hlaunch
    have hbase : chi.hom (eta t) = gamma t := heq.self_of_nhds
    have hmetric : chi.metric Y.metric (eta t)
          (deriv eta t) (deriv eta t) = d ^ 2 := by
      rw [chi.metric_apply, hbase]
      exact (congrArg
        (fun v => Y.metric.inner (gamma t) v v) hvel).trans hspeed
    have hlower := (h (eta t) (hjoin ht).2 (deriv eta t)).1
    rw [hmetric] at hlower
    have hsq : ‖deriv eta t‖ ^ 2 ≤
        (Real.sqrt 2 * d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2)]
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) hd)
  have hmean := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := eta) hdiff hbound (convex_Icc (0 : Real) 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hgamma_zero : gamma 0 = x := by
    dsimp only [gamma]
    exact minJoin_zero (I := J) Y.metric hEnorm x y
  have hgamma_one : gamma 1 = y := by
    dsimp only [gamma]
    exact minJoin_one (I := J) Y.metric hEnorm x y
  have heta_zero : eta 0 = chi.inv x := by
    dsimp only [eta, Function.comp_apply]
    rw [hgamma_zero]
  have heta_one : eta 1 = chi.inv y := by
    dsimp only [eta, Function.comp_apply]
    rw [hgamma_one]
  have hend : dist (chi.inv x) (chi.inv y) = ‖eta 1 - eta 0‖ := by
    rw [heta_zero, heta_one, dist_eq_norm]
    exact norm_sub_rev _ _
  rw [hend]
  norm_num at hmean
  simpa only [d] using hmean

end ProviderDistance

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank Real E)] in
theorem NormalCoordMetricEquivOn.symm_dist_le
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (P : ProperMetricOn (I := I) Y) {c : Y.M} {U : Set E}
    (h : NormalCoordMetricEquivOn (I := I) Y c U)
    (hUtgt :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      U ⊆ (normalChartAt (I := I) Y.metric c).target)
    {u v : E} (hseg : segment Real u v ⊆ U) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : MetricSpace Y.M := P.ms
    dist ((normalChartAt (I := I) Y.metric c).symm u)
        ((normalChartAt (I := I) Y.metric c).symm v) ≤
      Real.sqrt 2 * dist u v := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := P.ms
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    ⟨Y.metric.toRiemannianMetric⟩
  let e := expMapDiffeo (I := I) Y.metric c
  let eta := ContinuousAffineMap.lineMap (R := Real) u v
  let gamma : Real → Y.M := e ∘ eta
  have hetaU : MapsTo eta (Set.Icc (0 : Real) 1) U := by
    intro t ht
    apply hseg
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  have hetaSource : MapsTo eta (Set.Icc (0 : Real) 1) e.source := by
    intro t ht
    simpa only [e, normalChartAt_target_eq] using hUtgt (hetaU ht)
  have hetaSmooth : ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) 1 eta (Set.Icc (0 : Real) 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact eta.contDiff.contDiffOn
  have hgammaSmooth : ContMDiffOn 𝓘(Real, Real) I 1 gamma (Set.Icc (0 : Real) 1) :=
    e.contMDiffOn.comp hetaSmooth hetaSource
  have hgammaZero : gamma 0 = e u := by
    simp only [gamma, Function.comp_apply, eta, ContinuousAffineMap.coe_lineMap_eq,
      AffineMap.lineMap_apply_zero]
  have hgammaOne : gamma 1 = e v := by
    simp only [gamma, Function.comp_apply, eta, ContinuousAffineMap.coe_lineMap_eq,
      AffineMap.lineMap_apply_one]
  have hpoint : ∀ t ∈ Set.Icc (0 : Real) 1,
      ‖mfderiv 𝓘(Real, Real) I gamma t 1‖ₑ ≤
        ENNReal.ofReal (Real.sqrt 2 * dist u v) := by
    intro t ht
    have heDiff : MDifferentiableAt 𝓘(Real, E) I e (eta t) :=
      e.mdifferentiableAt one_ne_zero (hetaSource ht)
    have hetaDiff : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, E) eta t := by
      rw [mdifferentiableAt_iff_differentiableAt]
      exact eta.differentiableAt
    have hchain : mfderiv 𝓘(Real, Real) I gamma t 1 =
        mfderiv 𝓘(Real, E) I e (eta t)
          (mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta t 1) := by
      rw [show gamma = e ∘ eta from rfl, mfderiv_comp t heDiff hetaDiff]
      rfl
    have hetaDeriv : mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta t 1 = v - u := by
      rw [mfderiv_eq_fderiv]
      rw [eta.fderiv]
      change ((AffineMap.lineMap u v).linear : Real →ₗ[Real] E) 1 = v - u
      rw [AffineMap.lineMap_linear]
      simp
    rw [hchain, hetaDeriv, ← ofReal_norm, norm_eq_sqrt_real_inner]
    refine ENNReal.ofReal_le_ofReal ?_
    have hub := (h (eta t) (hetaU ht) (v - u)).2
    calc
      Real.sqrt (Y.metric.inner (e (eta t))
          (mfderiv 𝓘(Real, E) I e (eta t) (v - u))
          (mfderiv 𝓘(Real, E) I e (eta t) (v - u)))
          = Real.sqrt (normalCoordMetric (I := I) Y c (eta t) (v - u) (v - u)) := by
              rw [normal_coord_metric_apply (I := I)]
      _ ≤ Real.sqrt (2 * ‖v - u‖ ^ 2) := Real.sqrt_le_sqrt hub
      _ = Real.sqrt 2 * dist u v := by
          rw [Real.sqrt_mul (by norm_num : (0 : Real) ≤ 2),
            Real.sqrt_sq (norm_nonneg (v - u)), dist_eq_norm]
          rw [norm_sub_rev]
  have hriem : Manifold.riemannianEDist I (e u) (e v) ≤
      ENNReal.ofReal (Real.sqrt 2 * dist u v) := by
    have hpath : Manifold.riemannianEDist I (e u) (e v) ≤
        Manifold.pathELength I gamma 0 1 :=
      Manifold.riemannianEDist_le_pathELength hgammaSmooth hgammaZero hgammaOne zero_le_one
    refine hpath.trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    calc
      ∫⁻ t in Set.Icc (0 : Real) 1, ‖mfderiv 𝓘(Real, Real) I gamma t 1‖ₑ
          ≤ ∫⁻ _ in Set.Icc (0 : Real) 1,
              ENNReal.ofReal (Real.sqrt 2 * dist u v) :=
        MeasureTheory.setLIntegral_mono' measurableSet_Icc hpoint
      _ = ENNReal.ofReal (Real.sqrt 2 * dist u v) *
            MeasureTheory.volume (Set.Icc (0 : Real) 1) :=
        MeasureTheory.setLIntegral_const _ _
      _ = ENNReal.ofReal (Real.sqrt 2 * dist u v) := by
        rw [Real.volume_Icc]
        norm_num
  have hreal : Manifold.riemannianEDist I (e u) (e v) =
      ENNReal.ofReal (dist (e u) (e v)) := by
    rw [← P.realizes (e u) (e v)]
    let : EMetricSpace Y.M := Y.emetricSpace (I := I)
    exact (IsRiemannianManifold.out (I := I) (e u) (e v)).symm
  rw [hreal] at hriem
  have hdist : dist (e u) (e v) ≤ Real.sqrt 2 * dist u v :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hriem
  exact hdist

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem NormalCoordMetricEquivOn.chart_dist_le
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : MetricComplete (I := I) Y)
    (hconn :
      letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (hEnorm :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : RiemannianBundle (fun x : Y.M => TangentSpace I x) :=
        Y.riemBundle (I := I)
      ∀ (x : Y.M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (Y.metric.inner x v v)))
    {c : Y.M} {U : Set E}
    (h : NormalCoordMetricEquivOn (I := I) Y c U)
    {x y : Y.M}
    (hjoin :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : IsManifold I 1 Y.M := IsManifold.of_le
        (I := I) (M := Y.M) (n := ∞) (by decide)
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : ConnectedSpace Y.M := hconn
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace Y.M :=
        Manifold.metrizableSpace I Y.M
      letI : T3Space Y.M := inferInstance
      letI : RiemannianBundle (fun z : Y.M => TangentSpace I z) :=
        Y.riemBundle (I := I)
      letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
        Y.riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
          (fun z : Y.M => TangentSpace I z) := Y.riemBundle_cont (I := I)
      letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
      letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
      Set.MapsTo (minJoin (I := I) Y.metric hEnorm x y)
        (Set.Icc (0 : Real) 1)
        ((normalChartAt (I := I) Y.metric c).source ∩
          (normalChartAt (I := I) Y.metric c) ⁻¹' U)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun z : Y.M => TangentSpace I z) :=
      Y.riemBundle (I := I)
    letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : Y.M => TangentSpace I z) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
    dist (normalChartAt (I := I) Y.metric c x)
        (normalChartAt (I := I) Y.metric c y) ≤
      Real.sqrt 2 * (riemannianEDist I x y).toReal := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun z : Y.M => TangentSpace I z) :=
    Y.riemBundle (I := I)
  let : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : Y.M => TangentSpace I z) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := MetricComplete.complete (I := I) Y hcomplete
  let w : TangentSpace I x := minimizingVec (I := I) Y.metric hEnorm x y
  let gamma : Real → Y.M := minJoin (I := I) Y.metric hEnorm x y
  let chi := normalChartAt (I := I) Y.metric c
  let e := expMapDiffeo (I := I) Y.metric c
  let eta : Real → E := chi ∘ gamma
  let d : Real := (riemannianEDist I x y).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hgammaCont : Continuous gamma := by
    simpa only [gamma] using minJoin_cont (I := I) Y.metric hEnorm x y
  have hdiff : ∀ t ∈ Set.Icc (0 : Real) 1,
      DifferentiableAt Real eta t := by
    intro t ht
    have hgammaDiff : MDifferentiableAt 𝓘(Real, Real) I gamma t := by
      have hs := intrinsicGeodesic_contMDiffOn
        (I := I) Y.metric hEnorm x w
      have hm := hs.mdifferentiableOn one_ne_zero t (Set.mem_univ t)
      change MDifferentiableAt 𝓘(Real, Real) I
        (intrinsicGeodesic (I := I) Y.metric hEnorm x w) t
      exact hm.mdifferentiableAt (isOpen_univ.mem_nhds (Set.mem_univ t))
    have hchiDiff : MDifferentiableAt I 𝓘(Real, E) chi (gamma t) :=
      (chi.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _
        (hjoin ht).1).mdifferentiableAt
          (chi.open_source.mem_nhds (hjoin ht).1)
    exact mdifferentiableAt_iff_differentiableAt.mp
      (by simpa only [eta] using hchiDiff.comp t hgammaDiff)
  have hbound : ∀ t ∈ Set.Icc (0 : Real) 1,
      ‖deriv eta t‖ ≤ Real.sqrt 2 * d := by
    intro t ht
    have hgammaDiff : MDifferentiableAt 𝓘(Real, Real) I gamma t := by
      have hs := intrinsicGeodesic_contMDiffOn
        (I := I) Y.metric hEnorm x w
      have hm := hs.mdifferentiableOn one_ne_zero t (Set.mem_univ t)
      change MDifferentiableAt 𝓘(Real, Real) I
        (intrinsicGeodesic (I := I) Y.metric hEnorm x w) t
      exact hm.mdifferentiableAt (isOpen_univ.mem_nhds (Set.mem_univ t))
    have hchiDiff : MDifferentiableAt I 𝓘(Real, E) chi (gamma t) :=
      (chi.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _
        (hjoin ht).1).mdifferentiableAt
          (chi.open_source.mem_nhds (hjoin ht).1)
    have hetaDiff : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, E) eta t := by
      simpa only [eta] using hchiDiff.comp t hgammaDiff
    have hetaSource : eta t ∈ e.source := by
      rw [← normalChartAt_target_eq (I := I)]
      exact chi.map_source (hjoin ht).1
    have heDiff : MDifferentiableAt 𝓘(Real, E) I e (eta t) :=
      (e.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _ hetaSource).mdifferentiableAt
        (e.open_source.mem_nhds hetaSource)
    have hnear : ∀ᶠ s in nhds t, gamma s ∈ chi.source :=
      hgammaCont.continuousAt.eventually (chi.open_source.mem_nhds (hjoin ht).1)
    have heq : e ∘ eta =ᶠ[nhds t] gamma := by
      filter_upwards [hnear] with s hs
      change chi.symm (chi (gamma s)) = gamma s
      exact chi.left_inv hs
    have hcomp :
        (mfderiv 𝓘(Real, E) I e (eta t)).comp
            (mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta t) =
          mfderiv 𝓘(Real, Real) I gamma t := by
      have hpoint : e (eta t) = gamma t := by
        change chi.symm (chi (gamma t)) = gamma t
        exact chi.left_inv (hjoin ht).1
      have hpointComp : ((e : E → Y.M) ∘ eta) t = gamma t := by
        simpa only [Function.comp_apply] using hpoint
      have hderiv := Filter.EventuallyEq.mfderiv_eq
        (I := 𝓘(Real, Real)) (I' := I) heq
      rw [mfderiv_comp t heDiff hetaDiff] at hderiv
      rw [hpointComp] at hderiv
      rw [hpoint] at hderiv ⊢
      have hcast :
          (tangentSpaceCast I (gamma t) (gamma t) :
            TangentSpace I (gamma t) →L[Real] TangentSpace I (gamma t)) =
          ContinuousLinearMap.id Real _ := by
        apply ContinuousLinearMap.ext
        intro v
        rfl
      rw [hcast] at hderiv
      simpa only [ContinuousLinearMap.id_comp] using hderiv
    have hetaVelocity : mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta t 1 =
        deriv eta t := by
      rw [mfderiv_eq_fderiv]
      change (fderiv Real eta t : Real →L[Real] E) 1 = deriv eta t
      exact fderiv_apply_one_eq_deriv
    have hvel : mfderiv 𝓘(Real, E) I e (eta t) (deriv eta t) =
        mfderiv 𝓘(Real, Real) I gamma t 1 := by
      have hv := DFunLike.congr_fun hcomp (1 : Real)
      change (mfderiv 𝓘(Real, E) I e (eta t))
          (mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta t 1) =
        mfderiv 𝓘(Real, Real) I gamma t 1 at hv
      rw [hetaVelocity] at hv
      exact hv
    have hlaunch : Y.metric.inner x w w = d ^ 2 := by
      have hnonneg : 0 ≤ Y.metric.inner x w w :=
        gInner_self_nonneg (I := I) Y.metric x w
      calc
        Y.metric.inner x w w = (Real.sqrt (Y.metric.inner x w w)) ^ 2 :=
          (Real.sq_sqrt hnonneg).symm
        _ = d ^ 2 := by
          rw [minimizingVec_len (I := I) Y.metric hEnorm x y]
    have hspeed : Y.metric.inner (gamma t)
          (mfderiv 𝓘(Real, Real) I gamma t 1)
          (mfderiv 𝓘(Real, Real) I gamma t 1) = d ^ 2 := by
      calc
        _ = Y.metric.inner x w w := by
          change Y.metric.inner
            (intrinsicGeodesic (I := I) Y.metric hEnorm x w t)
              (mfderiv 𝓘(Real, Real) I
                (intrinsicGeodesic (I := I) Y.metric hEnorm x w) t 1)
              (mfderiv 𝓘(Real, Real) I
                (intrinsicGeodesic (I := I) Y.metric hEnorm x w) t 1) =
            Y.metric.inner x w w
          exact intrinsicGeodesic_speedSq_eq (I := I) Y.metric hEnorm x w t
        _ = d ^ 2 := hlaunch
    have hbase : e (eta t) = gamma t := by
      exact heq.self_of_nhds
    have hmetric : normalCoordMetric (I := I) Y c (eta t)
          (deriv eta t) (deriv eta t) = d ^ 2 := by
      rw [normal_coord_metric_apply (I := I), hbase]
      change Y.metric.inner (gamma t)
          (mfderiv 𝓘(Real, E) I e (eta t) (deriv eta t))
          (mfderiv 𝓘(Real, E) I e (eta t) (deriv eta t)) = d ^ 2
      rw [hvel]
      exact hspeed
    have hlower := (h (eta t) (hjoin ht).2 (deriv eta t)).1
    rw [hmetric] at hlower
    have hsq : ‖deriv eta t‖ ^ 2 ≤
        (Real.sqrt 2 * d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2)]
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) hd)
  have hmean := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := eta) hdiff hbound (convex_Icc (0 : Real) 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hgamma_zero : gamma 0 = x := by
    dsimp only [gamma]
    exact minJoin_zero (I := I) Y.metric hEnorm x y
  have hgamma_one : gamma 1 = y := by
    dsimp only [gamma]
    exact minJoin_one (I := I) Y.metric hEnorm x y
  have heta_zero : eta 0 = chi x := by
    dsimp only [eta, Function.comp_apply]
    rw [hgamma_zero]
  have heta_one : eta 1 = chi y := by
    dsimp only [eta, Function.comp_apply]
    rw [hgamma_one]
  have hend : dist (chi x) (chi y) = ‖eta 1 - eta 0‖ := by
    rw [heta_zero, heta_one, dist_eq_norm]
    exact norm_sub_rev _ _
  rw [hend]
  norm_num at hmean
  simpa only [d] using hmean

end CheegerGromovCompactness
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/NormalCoordinates/DistanceComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Convergence/InverseVelocity.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace DifferentialGeometry
namespace CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

theorem invVelocitySub_convergence_on
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (alpha : LiveSlot L inp.pack r)
    (kn ln : Nat → Nat) {S : Set E} (hS : IsOpen S)
    (weightInf : E → Fin (inp.pack.A r) → Real)
    {chart : NormalChartFamily (I := I) X}
    (hcfgC : ∀ m, ContDiffOn Real (∞ : WithTop ℕ∞)
      (stageConfigurationSub inp P L hr phi hphi alpha (kn m) (ln m)
        (chart := chart)) S)
    (hcfgInfC : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun z => (weightInf z,
        fun _ : Fin (inp.pack.A r) => z)) S)
    (hcfg : MapCInfConvergenceOnCompacts S
      (fun m => stageConfigurationSub inp P L hr phi hphi alpha (kn m) (ln m)
        (chart := chart))
      (fun z => (weightInf z, fun _ : Fin (inp.pack.A r) => z)))
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (eInf : OpenPartialHomeomorph (E × E) (E × E))
    {V : Set (E × E)} (hV : IsOpen V)
    (heC : ∀ᶠ m in atTop, ContDiffOn Real ∞
      ((e m).symm : E × E → E × E) V)
    (heInfC : ContDiffOn Real ∞
      (eInf.symm : E × E → E × E) V)
    (hinv : MapCInfConvergenceOnCompacts V
      (fun m ↦ ((e m).symm : E × E → E × E)) eInf.symm)
    {D : Set (E × E)} (hD : IsOpen D)
    (hfst : MapsTo (fun q : E × E => q.1) D S)
    (hmap : ∀ᶠ m in atTop, ∀ q, q ∈ D →
      ∀ gamma : Fin (inp.pack.A r),
        (q.2, (stageConfigurationSub inp P L hr phi hphi alpha
          (kn m) (ln m) q.1 (chart := chart)).2 gamma) ∈ V)
    (hmapInf : ∀ q, q ∈ D → (q.2, q.1) ∈ V) :
    MapCInfConvergenceOnCompacts D
      (fun m q => invVelocitySum (e m)
        (stageConfigurationSub inp P L hr phi hphi alpha
          (kn m) (ln m) q.1 (chart := chart)).1
        (stageConfigurationSub inp P L hr phi hphi alpha
          (kn m) (ln m) q.1 (chart := chart)).2 q.2)
      (fun q => invVelocitySum eInf
        (weightInf q.1) (fun _ => q.1) q.2) := by
  have hcfgD : MapCInfConvergenceOnCompacts D
      (fun m q => stageConfigurationSub inp P L hr phi hphi alpha
        (kn m) (ln m) q.1 (chart := chart))
      (fun q => (weightInf q.1,
        fun _ : Fin (inp.pack.A r) => q.1)) :=
    hcfg.precomp hD hS contDiff_fst.contDiffOn hfst hcfgC hcfgInfC
  have hcfgDC : ∀ m, ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun q : E × E => stageConfigurationSub inp P L hr phi hphi alpha
        (kn m) (ln m) q.1 (chart := chart)) D :=
    fun m => (hcfgC m).comp contDiff_fst.contDiffOn hfst
  have hcfgInfDC : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun q : E × E => (weightInf q.1,
        fun _ : Fin (inp.pack.A r) => q.1)) D :=
    hcfgInfC.comp contDiff_fst.contDiffOn hfst
  have hctr : MapCInfConvergenceOnCompacts D
      (fun _ : Nat => fun q : E × E => q.2) (fun q : E × E => q.2) :=
    mapCInfConvergence_const (fun q : E × E => q.2)
  exact NormalBranchHessian.invVelocityConfiguration_tail
    (ι := Fin (inp.pack.A r)) (U := D) (V := V)
    (e := e) (eInf := eInf)
    (configuration := fun m q => stageConfigurationSub inp P L hr phi hphi alpha
      (kn m) (ln m) q.1 (chart := chart))
    (configurationInf := fun q => (weightInf q.1,
      fun _ : Fin (inp.pack.A r) => q.1))
    (ctr := fun _ : Nat => fun q : E × E => q.2)
    (ctrInf := fun q : E × E => q.2)
    hD hV hinv hcfgD hctr heC heInfC hcfgDC hcfgInfDC
    (fun _ => contDiff_snd.contDiffOn) contDiff_snd.contDiffOn
    hmap (fun q hq _ => hmapInf q hq)

theorem invVelocitySub_convergence
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (alpha : LiveSlot L inp.pack r)
    (kn ln : Nat → Nat) {S : Set E} (hS : IsOpen S)
    (weightInf : E → Fin (inp.pack.A r) → Real)
    {chart : NormalChartFamily (I := I) X}
    (hcfgC : ∀ m, ContDiffOn Real (∞ : WithTop ℕ∞)
      (stageConfigurationSub inp.toSeedWithDivisor P L hr phi hphi alpha (kn m) (ln m)
        (chart := chart)) S)
    (hcfgInfC : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun z => (weightInf z,
        fun _ : Fin (inp.pack.A r) => z)) S)
    (hcfg : MapCInfConvergenceOnCompacts S
      (fun m => stageConfigurationSub inp.toSeedWithDivisor P L hr phi hphi alpha (kn m) (ln m)
        (chart := chart))
      (fun z => (weightInf z, fun _ : Fin (inp.pack.A r) => z)))
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (eInf : OpenPartialHomeomorph (E × E) (E × E))
    (hinvData : ∃ delta0 : Real, 0 < delta0 ∧
      (∀ n, ContDiffOn Real ∞
        ((e n).symm : E × E → E × E) (Metric.ball 0 delta0)) ∧
      ContDiffOn Real ∞ (eInf.symm : E × E → E × E)
        (Metric.ball 0 delta0) ∧
      MapCInfConvergenceOnCompacts (Metric.ball 0 delta0)
        (fun n ↦ ((e n).symm : E × E → E × E)) eInf.symm)
    (nn : Nat → Nat) (hnn : Tendsto nn atTop atTop) :
    ∃ delta0 : Real, 0 < delta0 ∧
      ∀ (D : Set (E × E)), IsOpen D →
        MapsTo (fun q : E × E => q.1) D S →
        (∀ m q, q ∈ D → ∀ gamma : Fin (inp.pack.A r),
          (q.2, (stageConfigurationSub inp.toSeedWithDivisor P L hr phi hphi alpha
            (kn m) (ln m) q.1 (chart := chart)).2 gamma) ∈
              Metric.ball 0 delta0) →
        (∀ q, q ∈ D → (q.2, q.1) ∈ Metric.ball 0 delta0) →
        MapCInfConvergenceOnCompacts D
          (fun m q => invVelocitySum (e (nn m))
            (stageConfigurationSub inp.toSeedWithDivisor P L hr phi hphi alpha
              (kn m) (ln m) q.1 (chart := chart)).1
            (stageConfigurationSub inp.toSeedWithDivisor P L hr phi hphi alpha
              (kn m) (ln m) q.1 (chart := chart)).2 q.2)
      (fun q => invVelocitySum eInf
            (weightInf q.1) (fun _ => q.1) q.2) := by
  rcases hinvData with ⟨delta0, hdelta0, heC, heInfC, hinv⟩
  refine ⟨delta0, hdelta0, ?_⟩
  intro D hD hfst hmap hmapInf
  have he := hinv.comp_tendsto_atTop hnn
  exact invVelocitySub_convergence_on inp.toSeedWithDivisor P L hr phi hphi alpha kn ln hS weightInf
    hcfgC hcfgInfC hcfg (fun m => e (nn m)) eInf Metric.isOpen_ball
    (Filter.Eventually.of_forall fun m => heC (nn m)) heInfC he hD hfst
    (Filter.Eventually.of_forall hmap) hmapInf

theorem HasSupportedCenterMapConvergence.invVelocity_sub_convergence
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (eInf : OpenPartialHomeomorph (E × E) (E × E))
    (hinvData : ∃ delta0 : Real, 0 < delta0 ∧
      (∀ n, ContDiffOn Real ∞
        ((e n).symm : E × E → E × E) (Metric.ball 0 delta0)) ∧
      ContDiffOn Real ∞ (eInf.symm : E × E → E × E)
        (Metric.ball 0 delta0) ∧
      MapCInfConvergenceOnCompacts (Metric.ball 0 delta0)
        (fun n ↦ ((e n).symm : E × E → E × E)) eInf.symm)
    (nn kn ln : Nat → Nat) (hnn : Tendsto nn atTop atTop)
    (hkn : Tendsto kn atTop atTop) (hln : Tendsto ln atTop atTop) :
    let i0 := baseIndex inp.decay inp.realizes inp.pack hr
    let weightInf := fun z gamma =>
      rawWeights (cutRaw (aInf alpha i0) (aInf alpha) i0) z gamma
    ∃ delta0 : Real, 0 < delta0 ∧
      ∀ (D : Set (E × E)), IsOpen D →
        MapsTo (fun q : E × E => q.1) D (U alpha) →
        (∀ m q, q ∈ D → ∀ gamma : Fin (inp.pack.A r),
          (q.2, (stageConfigurationSub inp P L hr phi hphi alpha
            (kn m) (ln m) q.1).2 gamma) ∈ Metric.ball 0 delta0) →
        (∀ q, q ∈ D → (q.2, q.1) ∈ Metric.ball 0 delta0) →
        MapCInfConvergenceOnCompacts D
          (fun m q => invVelocitySum (e (nn m))
            (stageConfigurationSub inp P L hr phi hphi alpha
              (kn m) (ln m) q.1).1
            (stageConfigurationSub inp P L hr phi hphi alpha
              (kn m) (ln m) q.1).2 q.2)
          (fun q => invVelocitySum eInf
            (weightInf q.1) (fun _ => q.1) q.2) := by
  dsimp only
  let i0 := baseIndex inp.decay inp.realizes inp.pack hr
  let weightInf := fun z gamma =>
    rawWeights (cutRaw (aInf alpha i0) (aInf alpha) i0) z gamma
  have hdata0 := hdata
  have hUopen : IsOpen (U alpha) := by
    dsimp only [HasSupportedCenterMapConvergence] at hdata0
    exact hdata0.1 alpha
  obtain ⟨hcfgC, hcfgInfC, hcfg⟩ :=
    hdata.configurationSub_contDiffOn_and_converges inp P L hr phi hphi U C0 C1 aInf Jinf Jbarinf
      kn ln hkn hln alpha
  exact invVelocitySub_convergence inp P L hr phi hphi alpha kn ln hUopen weightInf
    hcfgC hcfgInfC hcfg e eInf hinvData nn hnn

theorem HasDiagPairConvergence.exists_invVelocity_on
    {hcomplete : SeqMetricComplete (I := I) X}
    {hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M}
    {c : ∀ n : Nat, (X.obj n).M}
    {qStage qInf : NNReal} {deltaStage deltaInf : Real}
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    {chart : NormalChartFamily (I := I) X}
    (hpair : HasDiagPairConvergence (I := I) hcomplete hconn c
      qStage qInf deltaStage deltaInf e eInf (chart := chart))
    {ι : Type} [Fintype ι]
    {S K : Set E} {V : Set (E × E)}
    (hS : IsOpen S) (hK : IsCompact K) (hV : IsOpen V)
    {mu : E → ι → Real}
    (hmuC : ContDiffOn Real (∞ : WithTop ℕ∞) mu S)
    (hmu : centerAverage.WeightDataOn S (fun _ : ι => Set.univ) mu)
    (hKS : K ⊆ S) (hKq : K ⊆ Metric.ball (0 : E) qInf)
    (hVt : V ⊆ eInf.target)
    (hdiagV : (fun z : E ↦ (z, z)) '' K ⊆ V) :
    let swap : E × E → E × E := fun q => (q.2, q.1)
    let D : Set (E × E) :=
      (S ×ˢ Set.univ) ∩ swap ⁻¹' V
    let FInf : E × E → E := fun q =>
      invVelocitySum eInf (mu q.1) (fun _ : ι => q.1) q.2
    ∃ (W₀ : Set E) (PhiInf : E → E),
      Set.EqOn PhiInf id K ∧
      Nonempty (Analysis.CompactRootTube D W₀ K FInf PhiInf) := by
  classical
  rcases hpair with
    ⟨_hqStage, _hqInf, _hqInfStage, _hdeltaStage, _hdeltaInf,
      _hnormal, _hInfSource, _hInfZero, _hInfTarget, _hInfC,
      hInfSymmC, hInfDiag, ⟨eta, heta, hInfApprox⟩, _hforward,
      _delta0, _hdelta0, _hdelta0lt, _himage, _hstageMap, _hinv⟩
  dsimp only
  let swap : E × E → E × E := fun q => (q.2, q.1)
  let D : Set (E × E) := (S ×ˢ Set.univ) ∩ swap ⁻¹' V
  let FInf : E × E → E := fun q =>
    invVelocitySum eInf (mu q.1) (fun _ : ι => q.1) q.2
  have hswapC : Continuous swap := by
    dsimp only [swap]
    fun_prop
  have hD : IsOpen D := by
    exact (hS.prod isOpen_univ).inter (hV.preimage hswapC)
  have hmuD : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun q : E × E => mu q.1) D :=
    hmuC.comp contDiff_fst.contDiffOn (fun q hq => hq.1.1)
  have hxiD : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun q : E × E => fun _ : ι => q.1) D :=
    contDiffOn_pi.mpr fun _ => contDiff_fst.contDiffOn
  have hFInf : ContDiffOn Real (∞ : WithTop ℕ∞) FInf D := by
    apply NormalBranchHessian.invVelocitySum_contDiff (hInfSymmC.mono hVt) hmuD hxiD
      contDiff_snd.contDiffOn
    intro q hq i
    exact hq.2
  have hgraph : Set.MapsTo (fun z : E => (z, z)) K D := by
    intro z hz
    exact ⟨⟨hKS hz, Set.mem_univ z⟩, hdiagV ⟨z, hz, rfl⟩⟩
  have hroot : ∀ z ∈ K, FInf (z, z) = 0 := by
    intro z hz
    have hdiag := (hInfDiag z (hKq hz)).2
    simp only [FInf, invVelocitySum, hdiag, smul_zero,
      Finset.sum_const_zero]
  have hinv : ∀ z ∈ K,
      (Analysis.partialFDeriv₂ FInf z z).IsInvertible := by
    intro z hz
    obtain ⟨L, hL⟩ := invVelocitySum_inv eInf
      (mu z) (fun _ : ι => z) hInfSymmC
      (fun _ => (hInfDiag z (hKq hz)).1) hInfApprox
      (hmu.nonneg z (hKS hz)) (hmu.sum_one z (hKS hz)) heta
    have hFAt : DifferentiableAt Real FInf (z, z) :=
      (hFInf.contDiffAt (hD.mem_nhds (hgraph hz))).differentiableAt (by simp)
    have hslice : HasFDerivAt (fun u => FInf (z, u))
        (L : E →L[Real] E) z := by
      simpa only [FInf] using hL
    exact ⟨L, (Analysis.partialFDeriv₂_eq hFAt hslice).symm⟩
  exact Analysis.exists_rootTube hD hK hFInf continuousOn_id hgraph hroot hinv

theorem HasDiagPairConvergence.exists_invVelocity_tube
    {hcomplete : SeqMetricComplete (I := I) X}
    {hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M}
    {c : ∀ n : Nat, (X.obj n).M}
    {qStage qInf : NNReal} {deltaStage deltaInf : Real}
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    {chart : NormalChartFamily (I := I) X}
    (hpair : HasDiagPairConvergence (I := I) hcomplete hconn c
      qStage qInf deltaStage deltaInf e eInf (chart := chart))
    {ι : Type} [Fintype ι]
    {S K : Set E} (hS : IsOpen S) (hK : IsCompact K)
    {mu : E → ι → Real}
    (hmuC : ContDiffOn Real (∞ : WithTop ℕ∞) mu S)
    (hmu : centerAverage.WeightDataOn S (fun _ : ι => Set.univ) mu)
    (hKS : K ⊆ S) (hKq : K ⊆ Metric.ball (0 : E) qInf) :
    let swap : E × E → E × E := fun q => (q.2, q.1)
    let D : Set (E × E) :=
      (S ×ˢ Set.univ) ∩ swap ⁻¹' eInf.target
    let FInf : E × E → E := fun q =>
      invVelocitySum eInf (mu q.1) (fun _ : ι => q.1) q.2
    ∃ (W₀ : Set E) (PhiInf : E → E),
      Set.EqOn PhiInf id K ∧
      Nonempty (Analysis.CompactRootTube D W₀ K FInf PhiInf) := by
  have hpair0 := hpair
  rcases hpair0 with
    ⟨_hqStage, _hqInf, _hqInfStage, _hdeltaStage, _hdeltaInf,
      _hnormal, _hInfSource, _hInfZero, _hInfTarget, _hInfC,
      _hInfSymmC, hInfDiag, _hInfApprox, _hforward,
      _delta0, _hdelta0, _hdelta0lt, _himage, _hstageMap, _hinv⟩
  exact hpair.exists_invVelocity_on hS hK eInf.open_target hmuC hmu hKS hKq
    subset_rfl (by
      rintro _ ⟨z, hz, rfl⟩
      exact (hInfDiag z (hKq hz)).1)

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Convergence/InverseVelocity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Convergence/StageRoot.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace DifferentialGeometry
namespace CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

theorem HasSupportedCenterMapConvergenceOn.exists_compactRootTube
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (chart : NormalChartFamily (I := I) X)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi chart
      U C0 C1 aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    {Y : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hcompletePair : SeqMetricComplete (I := I) Y}
    {hconnPair : ∀ k,
      letI : TopologicalSpace (Y.obj k).M := (Y.obj k).topology
      ConnectedSpace (Y.obj k).M}
    {c : ∀ n : Nat, (Y.obj n).M}
    {qStage qInf : NNReal} {deltaStage deltaInf : Real}
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    {chartPair : NormalChartFamily (I := I) Y}
    (hpair : HasDiagPairConvergence (I := I) hcompletePair hconnPair c
      qStage qInf deltaStage deltaInf e eInf (chart := chartPair))
    (hC1q : C1 alpha ⊆ Metric.ball (0 : E) qInf) :
    let i0 := baseIndex inp.decay inp.realizes inp.pack hr
    let mu : E → Fin (inp.pack.A r) → Real := fun z gamma =>
      rawWeights (cutRaw (aInf alpha i0) (aInf alpha) i0) z gamma
    let swap : E × E → E × E := fun q => (q.2, q.1)
    ∃ (V V0 : Set (E × E)) (W0 : Set E) (PhiInf : E → E),
      IsOpen V ∧ IsCompact (closure V) ∧
      closure V ⊆ eInf.target ∧
      eInf.symm '' closure V ⊆ Metric.ball (0 : E × E) qInf ∧
      Filter.Eventually
        (fun n : Nat ↦ closure V ⊆ (e n).target ∧
          Set.MapsTo (e n).symm (closure V)
            (Metric.ball (0 : E × E) qInf)) Filter.atTop ∧
      MapCInfConvergenceOnCompacts V
        (fun n ↦ ((e n).symm : E × E → E × E)) eInf.symm ∧
      IsOpen V0 ∧ IsCompact (closure V0) ∧
      (fun z : E ↦ (z, z)) '' C1 alpha ⊆ V0 ∧
      closure V0 ⊆ V ∧ closure V0 ⊆ U alpha ×ˢ U alpha ∧
      Set.EqOn PhiInf id (C1 alpha) ∧
      Nonempty
        (Analysis.CompactRootTube
          ((U alpha ×ˢ Set.univ) ∩ swap ⁻¹' V0)
          W0 (C1 alpha)
          (fun q => invVelocitySum eInf (mu q.1)
            (fun _ : Fin (inp.pack.A r) => q.1) q.2)
          PhiInf) := by
  classical
  dsimp only
  obtain ⟨hU, _hC0, hC1, _hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr chart U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨hmuC, hmu⟩ :=
    hdata.weight_on inp P L r hr chart U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨V, hV, hVcpt, _hdiagV, hVtarget, hVsource, hVstage, hVconv⟩ :=
    hpair.exists_diag_inv hC1 hC1q
  let diag : E → E × E := fun z ↦ (z, z)
  let Kdiag : Set (E × E) := diag '' C1 alpha
  let G : Set (E × E) := V ∩ (U alpha ×ˢ U alpha)
  have hKdiag : IsCompact Kdiag :=
    hC1.image_of_continuousOn
      (continuous_id.prodMk continuous_id).continuousOn
  have hG : IsOpen G := hV.inter (hU.prod hU)
  have hKdiagG : Kdiag ⊆ G := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_hdiagV ⟨z, hz, rfl⟩, hC1U hz, hC1U hz⟩
  obtain ⟨V0, hV0, hdiagV0, hV0G, hV0compact⟩ :=
    exists_open_between_and_isCompact_closure hKdiag hG hKdiagG
  have hV0target : V0 ⊆ eInf.target := by
    intro w hw
    exact hVtarget (subset_closure (hV0G (subset_closure hw)).1)
  obtain ⟨W0, PhiInf, hPhiInf, hroot⟩ :=
    hpair.exists_invVelocity_on hU hC1 hV0 hmuC hmu hC1U hC1q
      hV0target (by simpa only [diag, Kdiag] using hdiagV0)
  refine ⟨V, V0, W0, PhiInf, hV, hVcpt, hVtarget, hVsource,
    hVstage, hVconv, hV0, hV0compact, ?_, ?_, ?_, hPhiInf, ?_⟩
  · simpa only [diag, Kdiag] using hdiagV0
  · exact fun w hw => (hV0G hw).1
  · exact fun w hw => (hV0G hw).2
  · simpa only using hroot

theorem HasSupportedCenterMapConvergence.exists_compactRootTube
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    {Y : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hcompletePair : SeqMetricComplete (I := I) Y}
    {hconnPair : ∀ k,
      letI : TopologicalSpace (Y.obj k).M := (Y.obj k).topology
      ConnectedSpace (Y.obj k).M}
    {c : ∀ n : Nat, (Y.obj n).M}
    {qStage qInf : NNReal} {deltaStage deltaInf : Real}
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    (hpair : HasDiagPairConvergence (I := I) hcompletePair hconnPair c
      qStage qInf deltaStage deltaInf e eInf)
    (hC1q : C1 alpha ⊆ Metric.ball (0 : E) qInf) :
    let i0 := baseIndex inp.decay inp.realizes inp.pack hr
    let mu : E → Fin (inp.pack.A r) → Real := fun z gamma =>
      rawWeights (cutRaw (aInf alpha i0) (aInf alpha) i0) z gamma
    let swap : E × E → E × E := fun q => (q.2, q.1)
    ∃ (V V0 : Set (E × E)) (W0 : Set E) (PhiInf : E → E),
      IsOpen V ∧ IsCompact (closure V) ∧
      closure V ⊆ eInf.target ∧
      eInf.symm '' closure V ⊆ Metric.ball (0 : E × E) qInf ∧
      Filter.Eventually
        (fun n : Nat ↦ closure V ⊆ (e n).target ∧
          Set.MapsTo (e n).symm (closure V)
            (Metric.ball (0 : E × E) qInf)) Filter.atTop ∧
      MapCInfConvergenceOnCompacts V
        (fun n ↦ ((e n).symm : E × E → E × E)) eInf.symm ∧
      IsOpen V0 ∧ IsCompact (closure V0) ∧
      (fun z : E ↦ (z, z)) '' C1 alpha ⊆ V0 ∧
      closure V0 ⊆ V ∧ closure V0 ⊆ U alpha ×ˢ U alpha ∧
      Set.EqOn PhiInf id (C1 alpha) ∧
       Nonempty
         (Analysis.CompactRootTube
          ((U alpha ×ˢ Set.univ) ∩ swap ⁻¹' V0)
          W0 (C1 alpha)
          (fun q => invVelocitySum eInf
            (mu q.1)
            (fun _ : Fin (inp.pack.A r) => q.1) q.2)
          PhiInf) := by
  exact
    (hdata.to_on_c2_radius_normal_chart_family inp P L r hr U C0 C1 aInf Jinf Jbarinf).exists_compactRootTube
      inp P L hr phi hphi (c2RadiusNormalChartFamily (I := I) X)
      U C0 C1 aInf Jinf Jbarinf alpha hpair hC1q

omit [FiniteDimensional Real E] [CompleteSpace E]
    [NeZero (Module.finrank Real E)] in
theorem configuration_pairs_tail
    {ι : Type} [Fintype ι] {S : Set E}
    {points : Nat → E → ι → E}
    (hpts : MapCInfConvergenceOnCompacts S points (fun z _ => z))
    {K : Set (E × E)} (hK : IsCompact K)
    (hfst : Set.MapsTo (fun q : E × E => q.1) K S)
    {V : Set (E × E)} (hV : IsOpen V)
    (hlim : Set.MapsTo (fun q : E × E => (q.2, q.1)) K V) :
    ∀ᶠ m in atTop, ∀ q ∈ K, ∀ gamma : ι,
      (q.2, points m q.1 gamma) ∈ V := by
  have htu := tendstoUniformlyOn_of_cPConvergence
    (hpts (Prod.fst '' K) (hK.image_of_continuousOn continuous_fst.continuousOn)
      (image_subset_iff.mpr hfst) 0)
  have htail : ∀ gamma : ι, ∀ᶠ m in atTop,
      MapsTo (fun q : E × E => (q.2, points m q.1 gamma)) K V := by
    intro gamma
    have hpair : TendstoUniformlyOn (fun m (q : E × E) => (q.2, points m q.1 gamma))
        (fun q => (q.2, q.1)) atTop K := by
      rw [Metric.tendstoUniformlyOn_iff] at htu ⊢
      intro eps heps
      filter_upwards [htu eps heps] with m hm q hq
      have hc := dist_le_pi_dist (points m q.1) (fun _ : ι => q.1) gamma
      have hb := hm q.1 (mem_image_of_mem Prod.fst hq)
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm] using
        hc.trans_lt (by simpa only [dist_comm] using hb)
    exact hpair.eventually_mapsTo_of_isCompact hK
      (continuous_snd.prodMk continuous_fst).continuousOn hV hlim
  filter_upwards [Filter.eventually_all.mpr htail] with m hm q hq gamma
  exact hm gamma hq

omit [FiniteDimensional Real E] [CompleteSpace E]
    [NeZero (Module.finrank Real E)] in
theorem configuration_snd_convergence
    {ι : Type} [Fintype ι] {S : Set E} (hS : IsOpen S)
    {configuration : Nat → E → (ι → Real) × (ι → E)}
    {configurationInf : E → (ι → Real) × (ι → E)}
    (hcfgC : ∀ m, ContDiffOn Real (∞ : WithTop ℕ∞) (configuration m) S)
    (hcfgInfC : ContDiffOn Real (∞ : WithTop ℕ∞) configurationInf S)
    (hcfg : MapCInfConvergenceOnCompacts S configuration configurationInf) :
    MapCInfConvergenceOnCompacts S (fun m z => (configuration m z).2)
      (fun z => (configurationInf z).2) :=
  mapCInfConvergence_clm hS
    (ContinuousLinearMap.snd Real (ι → Real) (ι → E))
    hcfg hcfgC hcfgInfC

noncomputable def stageInvVelocitySub
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (n k l : Nat) (q : E × E)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) : E :=
  invVelocitySum (e n)
    (stageConfigurationSub inp P L hr phi hphi alpha k l q.1
      (chart := chart)).1
    (stageConfigurationSub inp P L hr phi hphi alpha k l q.1
      (chart := chart)).2 q.2

noncomputable def stageRootSub
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (PhiInf : E → E) (rho : Real) (n k l : Nat) (z : E)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) : E := by
  classical
  exact if h : ∃ x : E, dist x (PhiInf z) < rho ∧
        stageInvVelocitySub inp P L hr phi hphi alpha e n k l (z, x)
          (chart := chart) = 0
    then Classical.choose h
    else PhiInf z

theorem stageRootSub_eq
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (PhiInf : E → E) (rho : Real) (n k l : Nat) (z x : E)
    {chart : NormalChartFamily (I := I) X}
    (hx : dist x (PhiInf z) < rho)
    (hroot : stageInvVelocitySub inp P L hr phi hphi alpha e n k l
      (z, x) (chart := chart) = 0)
    (huniq : ∀ y, dist y (PhiInf z) < rho →
      (stageInvVelocitySub inp P L hr phi hphi alpha e n k l (z, y)
        (chart := chart) = 0 ↔
        y = x)) :
    stageRootSub inp P L hr phi hphi alpha e PhiInf rho n k l z
      (chart := chart) = x := by
  rw [stageRootSub]
  split
  next h =>
    exact (huniq (Classical.choose h) (Classical.choose_spec h).1).mp
      (Classical.choose_spec h).2
  next h => exact False.elim (h ⟨x, hx, hroot⟩)

def HasStageRootCube
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (C1 : LiveSlot L inp.pack r → Set E)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (W : Set E) (PhiInf : E → E) (rho : Real)
    (Phi3 : Nat → Nat → Nat → E → E)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) : Prop :=
  IsOpen W ∧ IsCompact (closure W) ∧ C1 alpha ⊆ W ∧
  0 < rho ∧ Set.EqOn PhiInf id (C1 alpha) ∧
  (∀ (nn kn ln : Nat → Nat), Tendsto nn atTop atTop →
    Tendsto kn atTop atTop → Tendsto ln atTop atTop →
    MapCInfConvergenceOnCompacts W
      (fun m => Phi3 (nn m) (kn m) (ln m)) PhiInf) ∧
  ∃ N : Nat, ∀ n ≥ N, ∀ k ≥ N, ∀ l ≥ N,
    ContDiffOn Real ∞ (Phi3 n k l) W ∧ ∀ z ∈ closure W,
    dist (Phi3 n k l z) (PhiInf z) < rho / 2 ∧
    stageInvVelocitySub inp P L hr phi hphi alpha e n k l
      (z, Phi3 n k l z) (chart := chart) = 0 ∧
    (Analysis.partialFDeriv₂
      (stageInvVelocitySub inp P L hr phi hphi alpha e n k l
        (chart := chart))
      z (Phi3 n k l z)).IsInvertible ∧
    (∀ gamma : Fin (inp.pack.A r),
      (Phi3 n k l z,
        (stageConfigurationSub inp P L hr phi hphi alpha k l z
          (chart := chart)).2 gamma) ∈
          (e n).target) ∧
    ∀ x, dist x (PhiInf z) < rho →
      (stageInvVelocitySub inp P L hr phi hphi alpha e n k l (z, x)
        (chart := chart) = 0 ↔
        x = Phi3 n k l z)

theorem HasSupportedCenterMapConvergenceOn.exists_stage_root
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (chart : NormalChartFamily (I := I) X)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi chart
      U C0 C1 aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    {Y : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hcompletePair : SeqMetricComplete (I := I) Y}
    {hconnPair : ∀ k,
      letI : TopologicalSpace (Y.obj k).M := (Y.obj k).topology
      ConnectedSpace (Y.obj k).M}
    {c : ∀ n : Nat, (Y.obj n).M}
    {qStage qInf : NNReal} {deltaStage deltaInf : Real}
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    {chartPair : NormalChartFamily (I := I) Y}
    (hpair : HasDiagPairConvergence (I := I) hcompletePair hconnPair c
      qStage qInf deltaStage deltaInf e eInf (chart := chartPair))
    (hC1q : C1 alpha ⊆ Metric.ball (0 : E) qInf) :
    ∃ (W : Set E) (PhiInf : E → E) (rho : Real),
      IsOpen W ∧ IsCompact (closure W) ∧ C1 alpha ⊆ W ∧
      0 < rho ∧ Set.EqOn PhiInf id (C1 alpha) ∧
      ∀ (nn kn ln : Nat → Nat), Tendsto nn atTop atTop →
        Tendsto kn atTop atTop → Tendsto ln atTop atTop →
        let F : Nat → E × E → E := fun m q =>
          stageInvVelocitySub inp P L hr phi hphi alpha e
            (nn m) (kn m) (ln m) q (chart := chart)
        ∃ N : Nat, ∃ Phi : Nat → E → E,
          MapCInfConvergenceOnCompacts W Phi PhiInf ∧
          (∀ m, ContDiffOn Real ∞ (Phi m) W) ∧
          (∀ m ≥ N, ∀ z ∈ closure W,
            dist (Phi m z) (PhiInf z) < rho / 2 ∧
             F m (z, Phi m z) = 0 ∧
             (Analysis.partialFDeriv₂ (F m) z (Phi m z)).IsInvertible ∧
             ∀ gamma : Fin (inp.pack.A r),
               (Phi m z,
                 (stageConfigurationSub inp P L hr phi hphi alpha
                   (kn m) (ln m) z (chart := chart)).2 gamma) ∈
                     (e (nn m)).target) ∧
          ∀ m ≥ N, ∀ z ∈ closure W, ∀ x,
            dist x (PhiInf z) < rho →
              (F m (z, x) = 0 ↔ x = Phi m z) := by
  classical
  let i0 := baseIndex inp.decay inp.realizes inp.pack hr
  let mu : E → Fin (inp.pack.A r) → Real := fun z gamma =>
    rawWeights (cutRaw (aInf alpha i0) (aInf alpha) i0) z gamma
  obtain ⟨V, V0, W0, PhiInf, hV, _hVcpt, hVtarget, _hVsource,
      hVstage, hVconv, _hV0, _hV0compact, _hdiagV0, hV0V, _hV0UU,
      hPhiInf, hT⟩ :=
    hdata.exists_compactRootTube inp P L hr phi hphi chart U C0 C1 aInf
      Jinf Jbarinf alpha hpair hC1q
  let swap : E × E → E × E := fun q => (q.2, q.1)
  let D0 : Set (E × E) :=
    ((U alpha ×ˢ Set.univ) ∩ swap ⁻¹' V0)
  let FInf : E × E → E := fun q =>
    invVelocitySum eInf (mu q.1)
      (fun _ : Fin (inp.pack.A r) => q.1) q.2
  obtain ⟨T⟩ : Nonempty
      (Analysis.CompactRootTube D0 W0 (C1 alpha) FInf PhiInf) := by
    simpa only [D0, swap, FInf, mu, i0] using hT
  obtain ⟨D, T', hDcpt, hDD0, _hTW, _hTrho⟩ :=
    T.exists_domain_buffer
  refine ⟨T'.parameterDomain, PhiInf, T'.rho, T'.isOpen_parameterDomain,
    T'.isCompact_closure_parameterDomain, T'.K_subset_parameterDomain, T'.rho_pos, hPhiInf, ?_⟩
  intro nn kn ln hnn hkn hln
  obtain ⟨hU, _hC0, _hC1, _hC01, _hC1U⟩ :=
    hdata.core_on inp P L r hr chart U C0 C1 aInf Jinf Jbarinf alpha
  have hcfgData := hdata.configurationSub_contDiffOn_and_converges inp P L hr phi hphi chart U C0 C1
    aInf Jinf Jbarinf kn ln hkn hln alpha
  dsimp only at hcfgData
  obtain ⟨hcfgC, hcfgInfC, hcfg⟩ := hcfgData
  have hpts : MapCInfConvergenceOnCompacts (U alpha)
      (fun m z => (stageConfigurationSub inp P L hr phi hphi alpha
        (kn m) (ln m) z (chart := chart)).2)
      (fun z => fun _ : Fin (inp.pack.A r) => z) := by
    simpa only using configuration_snd_convergence hU hcfgC hcfgInfC hcfg
  have hDfstC : Set.MapsTo (fun q : E × E => q.1) (closure D) (U alpha) := by
    intro q hq
    exact (hDD0 hq).1.1
  have hlimPairs : Set.MapsTo (fun q : E × E => (q.2, q.1))
      (closure D) V := by
    intro q hq
    exact hV0V (subset_closure (hDD0 hq).2)
  have hmapC := configuration_pairs_tail hpts hDcpt hDfstC hV hlimPairs
  have hmap : ∀ᶠ m in atTop, ∀ q, q ∈ D →
      ∀ gamma : Fin (inp.pack.A r),
        (q.2, (stageConfigurationSub inp P L hr phi hphi alpha
          (kn m) (ln m) q.1 (chart := chart)).2 gamma) ∈ V := by
    filter_upwards [hmapC] with m hm
    intro q hq gamma
    exact hm q (subset_closure hq) gamma
  have hDfst : Set.MapsTo (fun q : E × E => q.1) D (U alpha) :=
    fun q hq => hDfstC (subset_closure hq)
  have hmapInf : ∀ q, q ∈ D → (q.2, q.1) ∈ V :=
    fun q hq => hlimPairs (subset_closure hq)
  have hVstageN := hnn.eventually hVstage
  have hnormal : ∀ n, IsNormalDiag (I := I) (Y.obj n)
      (hcompletePair.complete n) (hconnPair n) (c n)
        qStage deltaStage (e n) (c := chartPair n (c n)) := by
    exact hpair.2.2.2.2.2.1
  have heC : ∀ᶠ m in atTop, ContDiffOn Real ∞
      ((e (nn m)).symm : E × E → E × E) V := by
    filter_upwards [hVstageN] with m hm
    exact (hnormal (nn m)).2.2.2.2.1.mono fun z hz =>
      hm.1 (subset_closure hz)
  have heInfC : ContDiffOn Real ∞
      (eInf.symm : E × E → E × E) V :=
    (hpair.2.2.2.2.2.2.2.2.2.2.1).mono fun z hz =>
      hVtarget (subset_closure hz)
  have hFconv : MapCInfConvergenceOnCompacts D
      (fun m => stageInvVelocitySub inp P L hr phi hphi alpha e
        (nn m) (kn m) (ln m) (chart := chart)) FInf := by
    simpa only [stageInvVelocitySub, FInf] using
      invVelocitySub_convergence_on inp P L hr phi hphi alpha kn ln
        (chart := chart)
        hU mu hcfgC hcfgInfC hcfg (fun m => e (nn m)) eInf hV heC
        heInfC (hVconv.comp_tendsto_atTop hnn) T'.isOpen_domain
        hDfst hmap hmapInf
  have hFcd : ∀ᶠ m in atTop, ContDiffOn Real ∞
      (stageInvVelocitySub inp P L hr phi hphi alpha e
        (nn m) (kn m) (ln m) (chart := chart)) D := by
    filter_upwards [heC, hmap] with m hem hmm
    have hcfgD : ContDiffOn Real (∞ : WithTop ℕ∞)
        (fun q : E × E => stageConfigurationSub inp P L hr phi hphi alpha
          (kn m) (ln m) q.1 (chart := chart)) D :=
      (hcfgC m).comp contDiff_fst.contDiffOn hDfst
    simpa only [stageInvVelocitySub] using
      NormalBranchHessian.invVelocitySum_contDiff hem hcfgD.fst hcfgD.snd
        contDiff_snd.contDiffOn hmm
  obtain ⟨Nroot, Phi, hPhi, hPhiC, hspec, huniq⟩ :=
    T'.exists_cInf_tail hFcd hFconv
  obtain ⟨Nmap, hNmap⟩ := eventually_atTop.mp hmap
  obtain ⟨Nstage, hNstage⟩ := eventually_atTop.mp hVstageN
  let N := max Nroot (max Nmap Nstage)
  refine ⟨N, Phi, hPhi, hPhiC, ?_, ?_⟩
  · intro m hm z hz
    have hmRoot : Nroot ≤ m :=
      (Nat.le_max_left Nroot (max Nmap Nstage)).trans hm
    have hmMap : Nmap ≤ m :=
      (Nat.le_max_left Nmap Nstage).trans
        ((Nat.le_max_right Nroot (max Nmap Nstage)).trans hm)
    have hmStage : Nstage ≤ m :=
      (Nat.le_max_right Nmap Nstage).trans
        ((Nat.le_max_right Nroot (max Nmap Nstage)).trans hm)
    have hs := hspec m hmRoot z hz
    refine ⟨hs.1, hs.2.1, hs.2.2, ?_⟩
    intro gamma
    have hrootD : (z, Phi m z) ∈ D := by
      apply T'.tube_subset z hz
      rw [Metric.mem_closedBall]
      exact hs.1.le.trans (by linarith [T'.rho_pos])
    have hpairV := hNmap m hmMap (z, Phi m z) hrootD gamma
    exact (hNstage m hmStage).1 (subset_closure hpairV)
  · intro m hm z hz x hx
    have hmRoot : Nroot ≤ m :=
      (Nat.le_max_left Nroot (max Nmap Nstage)).trans hm
    exact huniq m hmRoot z hz x hx

theorem HasSupportedCenterMapConvergence.exists_stage_root
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    {Y : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hcompletePair : SeqMetricComplete (I := I) Y}
    {hconnPair : ∀ k,
      letI : TopologicalSpace (Y.obj k).M := (Y.obj k).topology
      ConnectedSpace (Y.obj k).M}
    {c : ∀ n : Nat, (Y.obj n).M}
    {qStage qInf : NNReal} {deltaStage deltaInf : Real}
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    (hpair : HasDiagPairConvergence (I := I) hcompletePair hconnPair c
      qStage qInf deltaStage deltaInf e eInf)
    (hC1q : C1 alpha ⊆ Metric.ball (0 : E) qInf) :
    ∃ (W : Set E) (PhiInf : E → E) (rho : Real),
      IsOpen W ∧ IsCompact (closure W) ∧ C1 alpha ⊆ W ∧
      0 < rho ∧ Set.EqOn PhiInf id (C1 alpha) ∧
      ∀ (nn kn ln : Nat → Nat), Tendsto nn atTop atTop →
        Tendsto kn atTop atTop → Tendsto ln atTop atTop →
        let F : Nat → E × E → E := fun m q =>
          stageInvVelocitySub inp P L hr phi hphi alpha e
            (nn m) (kn m) (ln m) q
        ∃ N : Nat, ∃ Phi : Nat → E → E,
          MapCInfConvergenceOnCompacts W Phi PhiInf ∧
          (∀ m, ContDiffOn Real ∞ (Phi m) W) ∧
          (∀ m ≥ N, ∀ z ∈ closure W,
            dist (Phi m z) (PhiInf z) < rho / 2 ∧
             F m (z, Phi m z) = 0 ∧
             (Analysis.partialFDeriv₂ (F m) z (Phi m z)).IsInvertible ∧
             ∀ gamma : Fin (inp.pack.A r),
               (Phi m z,
                 (stageConfigurationSub inp P L hr phi hphi alpha
                   (kn m) (ln m) z).2 gamma) ∈ (e (nn m)).target) ∧
          ∀ m ≥ N, ∀ z ∈ closure W, ∀ x,
            dist x (PhiInf z) < rho →
              (F m (z, x) = 0 ↔ x = Phi m z) := by
  exact
    (hdata.to_on_c2_radius_normal_chart_family inp P L r hr U C0 C1 aInf Jinf Jbarinf).exists_stage_root
      inp P L hr phi hphi (c2RadiusNormalChartFamily (I := I) X)
      U C0 C1 aInf Jinf Jbarinf alpha hpair hC1q

theorem HasSupportedCenterMapConvergenceOn.exists_stage_cube
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (chart : NormalChartFamily (I := I) X)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi chart
      U C0 C1 aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    {Y : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hcompletePair : SeqMetricComplete (I := I) Y}
    {hconnPair : ∀ k,
      letI : TopologicalSpace (Y.obj k).M := (Y.obj k).topology
      ConnectedSpace (Y.obj k).M}
    {c : ∀ n : Nat, (Y.obj n).M}
    {qStage qInf : NNReal} {deltaStage deltaInf : Real}
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    {chartPair : NormalChartFamily (I := I) Y}
    (hpair : HasDiagPairConvergence (I := I) hcompletePair hconnPair c
      qStage qInf deltaStage deltaInf e eInf (chart := chartPair))
    (hC1q : C1 alpha ⊆ Metric.ball (0 : E) qInf) :
    ∃ (W : Set E) (PhiInf : E → E) (rho : Real)
        (Phi3 : Nat → Nat → Nat → E → E),
      HasStageRootCube inp P L hr phi hphi C1 alpha e
        W PhiInf rho Phi3 (chart := chart) := by
  classical
  obtain ⟨W, PhiInf, rho, hW, hWcpt, hC1W, hrho, hPhiInf, hseq⟩ :=
    hdata.exists_stage_root inp P L hr phi hphi chart U C0 C1 aInf
      Jinf Jbarinf alpha hpair hC1q
  let Phi3 : Nat → Nat → Nat → E → E := fun n k l =>
    stageRootSub inp P L hr phi hphi alpha e PhiInf rho n k l
      (chart := chart)
  have htriple : ∀ (nn kn ln : Nat → Nat), Tendsto nn atTop atTop →
      Tendsto kn atTop atTop → Tendsto ln atTop atTop →
      MapCInfConvergenceOnCompacts W
        (fun m => Phi3 (nn m) (kn m) (ln m)) PhiInf := by
    intro nn kn ln hnn hkn hln
    obtain ⟨N, Phi, hPhi, _hPhiC, hspec, huniq⟩ :=
      hseq nn kn ln hnn hkn hln
    apply hPhi.congr_eventually hW
    · filter_upwards [eventually_ge_atTop N] with m hm
      intro z hz
      have hs := hspec m hm z (subset_closure hz)
      dsimp only [Phi3]
      exact stageRootSub_eq inp P L hr phi hphi alpha e PhiInf rho
        (nn m) (kn m) (ln m) z (Phi m z)
        (by linarith [hs.1, hrho]) hs.2.1
        (huniq m hm z (subset_closure hz)) (chart := chart)
    · intro z hz
      rfl
  let Q : Nat → Nat → Nat → Prop := fun n k l =>
    ContDiffOn Real ∞ (Phi3 n k l) W ∧ ∀ z ∈ closure W,
      dist (Phi3 n k l z) (PhiInf z) < rho / 2 ∧
      stageInvVelocitySub inp P L hr phi hphi alpha e n k l
        (z, Phi3 n k l z) (chart := chart) = 0 ∧
      (Analysis.partialFDeriv₂
        (stageInvVelocitySub inp P L hr phi hphi alpha e n k l
          (chart := chart))
        z (Phi3 n k l z)).IsInvertible ∧
      (∀ gamma : Fin (inp.pack.A r),
        (Phi3 n k l z,
          (stageConfigurationSub inp P L hr phi hphi alpha k l z
            (chart := chart)).2 gamma) ∈
            (e n).target) ∧
      ∀ x, dist x (PhiInf z) < rho →
        (stageInvVelocitySub inp P L hr phi hphi alpha e n k l (z, x)
            (chart := chart) = 0 ↔
          x = Phi3 n k l z)
  have hQ : ∀ (nn kn ln : Nat → Nat), Tendsto nn atTop atTop →
      Tendsto kn atTop atTop → Tendsto ln atTop atTop →
      ∀ᶠ m in atTop, Q (nn m) (kn m) (ln m) := by
    intro nn kn ln hnn hkn hln
    obtain ⟨N, Phi, _hPhi, hPhiC, hspec, huniq⟩ :=
      hseq nn kn ln hnn hkn hln
    filter_upwards [eventually_ge_atTop N] with m hm
    have heq : Set.EqOn (Phi3 (nn m) (kn m) (ln m)) (Phi m)
        (closure W) := by
      intro z hz
      have hs := hspec m hm z hz
      dsimp only [Phi3]
      exact stageRootSub_eq inp P L hr phi hphi alpha e PhiInf rho
        (nn m) (kn m) (ln m) z (Phi m z)
        (by linarith [hs.1, hrho]) hs.2.1
        (huniq m hm z hz) (chart := chart)
    refine ⟨ContDiffOn.congr (hPhiC m) (heq.mono subset_closure), ?_⟩
    intro z hz
    have hs := hspec m hm z hz
    have heqz : Phi3 (nn m) (kn m) (ln m) z = Phi m z :=
      heq hz
    rw [heqz]
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, huniq m hm z hz⟩
  obtain ⟨N, hN⟩ := exists_three_tail hQ
  refine ⟨W, PhiInf, rho, Phi3, ?_⟩
  exact ⟨hW, hWcpt, hC1W, hrho, hPhiInf, htriple, N, hN⟩

theorem HasSupportedCenterMapConvergence.exists_stage_cube
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    {Y : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hcompletePair : SeqMetricComplete (I := I) Y}
    {hconnPair : ∀ k,
      letI : TopologicalSpace (Y.obj k).M := (Y.obj k).topology
      ConnectedSpace (Y.obj k).M}
    {c : ∀ n : Nat, (Y.obj n).M}
    {qStage qInf : NNReal} {deltaStage deltaInf : Real}
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    (hpair : HasDiagPairConvergence (I := I) hcompletePair hconnPair c
      qStage qInf deltaStage deltaInf e eInf)
    (hC1q : C1 alpha ⊆ Metric.ball (0 : E) qInf) :
    ∃ (W : Set E) (PhiInf : E → E) (rho : Real)
        (Phi3 : Nat → Nat → Nat → E → E),
      HasStageRootCube inp P L hr phi hphi C1 alpha e
        W PhiInf rho Phi3 := by
  exact
    (hdata.to_on_c2_radius_normal_chart_family inp P L r hr U C0 C1 aInf Jinf Jbarinf).exists_stage_cube
      inp P L hr phi hphi (c2RadiusNormalChartFamily (I := I) X)
      U C0 C1 aInf Jinf Jbarinf alpha hpair hC1q

theorem HasStageRootCube.map_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (C1 : LiveSlot L inp.pack r → Set E)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (W : Set E) (PhiInf : E → E) (rho : Real)
    (Phi3 : Nat → Nat → Nat → E → E)
    {chart : NormalChartFamily (I := I) X}
    (hroot : HasStageRootCube inp P L hr phi hphi C1 alpha e
      W PhiInf rho Phi3 (chart := chart))
    {K : Set E} (hK : IsCompact K) (hKC1 : K ⊆ interior (C1 alpha))
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ n ≥ N, ∀ k ≥ N, ∀ l ≥ N,
      ∀ j ≤ p, ∀ z ∈ K,
        mapDerivNorm j (Phi3 n k l) id z ≤ eps := by
  rcases hroot with
    ⟨hW, _hWcpt, hC1W, _hrho, hPhiInf, htriple, _hrootTail⟩
  have hconvId : ∀ (nn kn ln : Nat → Nat), Tendsto nn atTop atTop →
      Tendsto kn atTop atTop → Tendsto ln atTop atTop →
      MapCInfConvergenceOnCompacts (interior (C1 alpha))
        (fun m => Phi3 (nn m) (kn m) (ln m)) id := by
    intro nn kn ln hnn hkn hln
    have hconvW := htriple nn kn ln hnn hkn hln
    have hconvC1 : MapCInfConvergenceOnCompacts (interior (C1 alpha))
        (fun m => Phi3 (nn m) (kn m) (ln m)) PhiInf :=
      fun K' hK' hK'C1 q =>
        hconvW K' hK'
          (hK'C1.trans (interior_subset.trans hC1W)) q
    apply hconvC1.congr isOpen_interior
    · intro m z hz
      rfl
    · exact (hPhiInf.mono interior_subset).symm
  exact MapCInfConvergenceOnCompacts.three_tail hconvId hK hKC1 p eps heps

theorem HasStageRootCube.at_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (C1 : LiveSlot L inp.pack r → Set E)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (W : Set E) (PhiInf : E → E) (rho : Real)
    (Phi3 : Nat → Nat → Nat → E → E)
    {chart : NormalChartFamily (I := I) X}
    (hroot : HasStageRootCube inp P L hr phi hphi C1 alpha e
      W PhiInf rho Phi3 (chart := chart))
    {K : Set E} (hK : IsCompact K) (hKC1 : K ⊆ interior (C1 alpha))
    (Psi : Nat → Nat → E → E) (S : Nat → E → Prop)
    (hEq : ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ K, S k z →
      Psi k l =ᶠ[nhds z] Phi3 l k l)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ K, S k z →
      ContDiffAt Real ∞ (Psi k l) z ∧
      ∀ j ≤ p, mapDerivNorm j (Psi k l) id z ≤ eps := by
  obtain ⟨Nmap, hmap⟩ := hroot.map_tail inp P L hr phi hphi C1 alpha e
    W PhiInf rho Phi3 hK hKC1 p eps heps
  obtain ⟨Neq, hEqTail⟩ := hEq
  rcases hroot with
    ⟨hW, _hWcpt, hC1W, _hrho, _hPhiInf, _htriple, Nroot, hrootTail⟩
  refine ⟨max Neq (max Nmap Nroot), ?_⟩
  intro k hk l hl z hz hSz
  have hkEq : Neq ≤ k := by omega
  have hlEq : Neq ≤ l := by omega
  have hkMap : Nmap ≤ k := by omega
  have hlMap : Nmap ≤ l := by omega
  have hkRoot : Nroot ≤ k := by omega
  have hlRoot : Nroot ≤ l := by omega
  have hzW : z ∈ W :=
    hC1W (interior_subset (hKC1 hz))
  have hPhiAt : ContDiffAt Real ∞ (Phi3 l k l) z :=
    ((hrootTail l hlRoot k hkRoot l hlRoot).1).contDiffAt
      (hW.mem_nhds hzW)
  have hlocal := hEqTail k hkEq l hlEq z hz hSz
  refine ⟨hPhiAt.congr_of_eventuallyEq hlocal, ?_⟩
  intro j hj
  have hsub : (fun y => Psi k l y - id y) =ᶠ[nhds z]
      (fun y => Phi3 l k l y - id y) := by
    filter_upwards [hlocal] with y hy
    rw [hy]
  calc
    mapDerivNorm j (Psi k l) id z =
        mapDerivNorm j (Phi3 l k l) id z := by
      simp only [mapDerivNorm]
      rw [(Filter.EventuallyEq.iteratedFDeriv Real hsub j).eq_of_nhds]
    _ ≤ eps := hmap l hlMap k hkMap l hlMap j hj z hz

theorem HasStageRootCube.symm_dist_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (W : Set E) (PhiInf : E → E) (rho : Real)
    (Phi3 : Nat → Nat → Nat → E → E)
    (hroot : HasStageRootCube inp P L hr phi hphi C1 alpha e
      W PhiInf rho Phi3)
    (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ n ≥ N, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
      let Lphi := L.subseq hphi
      let Y := X.obj (Lphi.φ n)
      let c := seqCenterD inp.decay P Lphi n (alpha.1 : Nat)
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : MetricSpace Y.M := (P (Lphi.φ n)).ms
      dist
          ((Geometry.Riemannian.NormalCoordinates.normalChartAt
            (I := I) Y.metric c).symm (Phi3 n k l z))
          ((Geometry.Riemannian.NormalCoordinates.normalChartAt
            (I := I) Y.metric c).symm z) < eps := by
  obtain ⟨_hU, hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨eta, heta, hetaSub⟩ :=
    hC0.exists_cthickening_subset_open isOpen_interior hC01
  let delta : Real := min eta (eps / 4)
  have hdelta : 0 < delta := by
    dsimp only [delta]
    exact lt_min heta (by positivity)
  obtain ⟨N, hN⟩ := hroot.map_tail inp P L hr phi hphi C1 alpha e
    W PhiInf rho Phi3 hC0 hC01 0 delta hdelta
  refine ⟨N, ?_⟩
  intro n hn k hk l hl z hz
  dsimp only
  let Lphi := L.subseq hphi
  let Y := X.obj (Lphi.φ n)
  let c := seqCenterD inp.decay P Lphi n (alpha.1 : Nat)
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := (P (Lphi.φ n)).ms
  have hcoord : dist (Phi3 n k l z) z ≤ delta := by
    simpa only [mapDerivNorm, norm_iteratedFDeriv_zero, id_eq, dist_eq_norm] using
      hN n hn k hk l hl 0 le_rfl z hz
  have hdeltaEta : delta ≤ eta := min_le_left _ _
  have hdeltaEps : delta ≤ eps / 4 := min_le_right _ _
  have hseg : segment Real (Phi3 n k l z) z ⊆ U alpha := by
    refine (segment_subset_closedBall_right _ _).trans ?_
    refine (Metric.closedBall_subset_closedBall (hcoord.trans hdeltaEta)).trans ?_
    exact (Metric.closedBall_subset_cthickening hz eta).trans
      (hetaSub.trans (interior_subset.trans hC1U))
  obtain ⟨hRad, hExp, _hMaps⟩ :=
    hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf n alpha
  have hEquiv : NormalCoordMetricEquivOn (I := I) Y c (U alpha) := by
    intro w hw v
    exact inp.normalBounds.metric_equiv (Lphi.φ n) c w (hRad hw) v
  have hUtgt : U alpha ⊆
      (Geometry.Riemannian.NormalCoordinates.normalChartAt
        (I := I) Y.metric c).target := by
    intro w hw
    have hwBall := hExp hw
    have hwBall' : w ∈ Metric.ball (0 : E)
        (Geometry.Riemannian.expMapC2Radius (I := I) Y.metric c) := by
      with_unfolding_all
        exact hwBall
    have hwNorm : ‖w‖ < Geometry.Riemannian.expMapC2Radius
        (I := I) Y.metric c := by
      simpa only [Metric.mem_ball, dist_zero_right] using hwBall'
    exact Geometry.Riemannian.ball_subset_normalChartAt_target
      (I := I) Y.metric c hwNorm
  have hman := NormalCoordMetricEquivOn.symm_dist_le
    (I := I) Y (P (Lphi.φ n)) hEquiv hUtgt hseg
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    linarith [Real.sqrt_two_lt_three_halves]
  have hscaled : Real.sqrt 2 * dist (Phi3 n k l z) z < eps := by
    calc
      Real.sqrt 2 * dist (Phi3 n k l z) z
          ≤ Real.sqrt 2 * delta :=
        mul_le_mul_of_nonneg_left hcoord (Real.sqrt_nonneg 2)
      _ ≤ 2 * delta := mul_le_mul_of_nonneg_right hsqrt hdelta.le
      _ ≤ 2 * (eps / 4) := mul_le_mul_of_nonneg_left hdeltaEps (by norm_num)
      _ < eps := by linarith
  exact hman.trans_lt hscaled

theorem HasSupportedCenterMapConvergence.points_dist_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
      ∀ gamma : Fin (inp.pack.A r),
        let Lphi := L.subseq hphi
        let Y := X.obj (Lphi.φ l)
        let c := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
        letI : TopologicalSpace Y.M := Y.topology
        letI : ChartedSpace H Y.M := Y.charted
        letI : IsManifold I ∞ Y.M := Y.smooth
        letI : T2Space Y.M := Y.t2
        letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
        letI : MetricSpace Y.M := (P (Lphi.φ l)).ms
        dist
            ((Geometry.Riemannian.NormalCoordinates.normalChartAt
              (I := I) Y.metric c).symm z)
            ((Geometry.Riemannian.NormalCoordinates.normalChartAt
              (I := I) Y.metric c).symm
                (stagePointsSub inp P L phi hphi alpha k l z gamma)) < eps := by
  obtain ⟨_hU, hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨eta, heta, hetaSub⟩ :=
    hC0.exists_cthickening_subset_open isOpen_interior hC01
  let delta : Real := min eta (eps / 4)
  have hdelta : 0 < delta := by
    dsimp only [delta]
    exact lt_min heta (by positivity)
  let PhiPoints : Nat → Nat → Nat → E → (Fin (inp.pack.A r) → E) :=
    fun _ k l z => stagePointsSub inp P L phi hphi alpha k l z
  have hconv3 : ∀ an kn ln : Nat → Nat,
      Tendsto an atTop atTop → Tendsto kn atTop atTop →
        Tendsto ln atTop atTop →
          MapCInfConvergenceOnCompacts (U alpha)
            (fun m => PhiPoints (an m) (kn m) (ln m))
            (fun z _ => z) := by
    intro _an kn ln _han hkn hln
    exact hdata.pointsSub_convergence inp P L hr phi hphi U C0 C1 aInf Jinf Jbarinf
      kn ln hkn hln alpha
  obtain ⟨N, hN⟩ := MapCInfConvergenceOnCompacts.three_tail hconv3 hC0
    (hC01.trans (interior_subset.trans hC1U)) 0 delta hdelta
  refine ⟨N, ?_⟩
  intro k hk l hl z hz gamma
  dsimp only
  let Lphi := L.subseq hphi
  let Y := X.obj (Lphi.φ l)
  let c := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := (P (Lphi.φ l)).ms
  have htuple := hN N le_rfl k hk l hl 0 le_rfl z hz
  simp only [PhiPoints, mapDerivNorm, norm_iteratedFDeriv_zero] at htuple
  let gamma' : Fin (inp.toSeedWithDivisor.pack.A r) := by
    with_unfolding_all
      exact gamma
  let diff : Fin (inp.toSeedWithDivisor.pack.A r) → E := fun gamma =>
    stagePointsSub inp.toSeedWithDivisor P L phi hphi alpha k l z gamma - z
  have hdiff : diff =
      (fun gamma : Fin (inp.toSeedWithDivisor.pack.A r) =>
        stagePointsSub inp.toSeedWithDivisor P L phi hphi alpha k l z gamma) -
        fun _ => z := by
    funext i
    rfl
  have htupleDiff : ‖diff‖ ≤ delta := by
    rw [hdiff]
    exact htuple
  have hcomp' : ‖diff gamma'‖ ≤ delta :=
    (norm_le_pi_norm diff gamma').trans htupleDiff
  have hcomp :
      ‖stagePointsSub inp P L phi hphi alpha k l z gamma - z‖ ≤ delta := by
    with_unfolding_all
      simpa only [diff, gamma'] using hcomp'
  have hcoord :
      dist z (stagePointsSub inp P L phi hphi alpha k l z gamma) ≤ delta := by
    simpa only [dist_eq_norm, norm_sub_rev] using hcomp
  have hdeltaEta : delta ≤ eta := min_le_left _ _
  have hdeltaEps : delta ≤ eps / 4 := min_le_right _ _
  have hseg : segment Real z
      (stagePointsSub inp P L phi hphi alpha k l z gamma) ⊆ U alpha := by
    refine (segment_subset_closedBall_left _ _).trans ?_
    refine (Metric.closedBall_subset_closedBall (hcoord.trans hdeltaEta)).trans ?_
    exact (Metric.closedBall_subset_cthickening hz eta).trans
      (hetaSub.trans (interior_subset.trans hC1U))
  obtain ⟨hRad, hExp, _hMaps⟩ :=
    hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf l alpha
  have hEquiv : NormalCoordMetricEquivOn (I := I) Y c (U alpha) := by
    intro w hw v
    exact inp.normalBounds.metric_equiv (Lphi.φ l) c w (hRad hw) v
  have hUtgt : U alpha ⊆
      (Geometry.Riemannian.NormalCoordinates.normalChartAt
        (I := I) Y.metric c).target := by
    intro w hw
    have hwBall := hExp hw
    have hwBall' : w ∈ Metric.ball (0 : E)
        (Geometry.Riemannian.expMapC2Radius (I := I) Y.metric c) := by
      with_unfolding_all
        exact hwBall
    have hwNorm : ‖w‖ < Geometry.Riemannian.expMapC2Radius
        (I := I) Y.metric c := by
      simpa only [Metric.mem_ball, dist_zero_right] using hwBall'
    exact Geometry.Riemannian.ball_subset_normalChartAt_target
      (I := I) Y.metric c hwNorm
  have hman := NormalCoordMetricEquivOn.symm_dist_le
    (I := I) Y (P (Lphi.φ l)) hEquiv hUtgt hseg
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    linarith [Real.sqrt_two_lt_three_halves]
  have hscaled : Real.sqrt 2 *
      dist z (stagePointsSub inp P L phi hphi alpha k l z gamma) < eps := by
    calc
      Real.sqrt 2 * dist z
          (stagePointsSub inp P L phi hphi alpha k l z gamma)
          ≤ Real.sqrt 2 * delta :=
        mul_le_mul_of_nonneg_left hcoord (Real.sqrt_nonneg 2)
      _ ≤ 2 * delta := mul_le_mul_of_nonneg_right hsqrt hdelta.le
      _ ≤ 2 * (eps / 4) := mul_le_mul_of_nonneg_left hdeltaEps (by norm_num)
      _ < eps := by linarith
  exact hman.trans_lt hscaled
theorem BoundedGeometryNormalChartData.points_dist_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
      U C0 C1 aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
      ∀ gamma : Fin (inp.pack.A r),
        let Lphi := L.subseq hphi
        let Y := X.obj (Lphi.φ l)
        let c := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
        letI : TopologicalSpace Y.M := Y.topology
        letI : ChartedSpace H Y.M := Y.charted
        letI : IsManifold I ∞ Y.M := Y.smooth
        letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
        letI : MetricSpace Y.M := (P (Lphi.φ l)).ms
        dist ((d.chart (Lphi.φ l) c).hom z)
          ((d.chart (Lphi.φ l) c).hom
            (stagePointsSub inp P L phi hphi alpha k l z gamma
              (chart := d.chart))) < eps := by
  obtain ⟨_hU, hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨eta, heta, hetaSub⟩ :=
    hC0.exists_cthickening_subset_open isOpen_interior hC01
  let delta : Real := min eta (eps / 2)
  have hdelta : 0 < delta := by
    dsimp only [delta]
    exact lt_min heta (by positivity)
  obtain ⟨N, hpts⟩ := hdata.points_coord_tail inp P L hr phi hphi d.chart
    U C0 C1 aInf Jinf Jbarinf alpha delta hdelta
  refine ⟨N, ?_⟩
  intro k hk l hl z hz gamma
  dsimp only
  let Lphi := L.subseq hphi
  let Y := X.obj (Lphi.φ l)
  let c := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := (P (Lphi.φ l)).ms
  let target :=
    stagePointsSub inp P L phi hphi alpha k l z gamma (chart := d.chart)
  have hcoord : dist z target < delta := by
    simpa only [target] using hpts k hk l hl z hz gamma
  have hdeltaEta : delta ≤ eta := min_le_left _ _
  have hseg : segment Real z target ⊆ U alpha := by
    refine (segment_subset_closedBall_left _ _).trans ?_
    refine (Metric.closedBall_subset_closedBall
      (hcoord.le.trans hdeltaEta)).trans ?_
    exact (Metric.closedBall_subset_cthickening hz eta).trans
      (hetaSub.trans (interior_subset.trans hC1U))
  obtain ⟨hRad, _hMaps⟩ :=
    hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf l alpha
  have hEquiv :=
    d.metric_equiv (Lphi.φ l) c
  have hEquivU : (d.chart (Lphi.φ l) c).MetricEquivOn Y.metric (U alpha) := by
    intro w hw
    exact hEquiv w (hRad hw)
  have hUsrc : U alpha ⊆ (d.chart (Lphi.φ l) c).hom.source := by
    intro w hw
    exact (d.chart (Lphi.φ l) c).ball_subset (hRad hw)
  have hman :=
    NormalBallChart.MetricEquivOn.hom_dist_le
      (J := I) Y (P (Lphi.φ l)) (d.chart (Lphi.φ l) c)
        hEquivU hUsrc hseg
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    linarith [Real.sqrt_two_lt_three_halves]
  have hscaled : Real.sqrt 2 * dist z target < eps := by
    calc
      Real.sqrt 2 * dist z target ≤ 2 * dist z target :=
        mul_le_mul_of_nonneg_right hsqrt dist_nonneg
      _ < 2 * delta := mul_lt_mul_of_pos_left hcoord (by norm_num)
      _ ≤ 2 * (eps / 2) :=
        mul_le_mul_of_nonneg_left (min_le_right eta (eps / 2)) (by norm_num)
      _ = eps := by ring
  simpa only [target] using hman.trans_lt hscaled

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Convergence/StageRoot.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageComparison/Map.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Bundle Manifold
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

noncomputable def stageTarget
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (k l : Nat)
    (x : (X.obj (L.φ k)).M) (gamma : Fin (inp.pack.A s))
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) :
    (X.obj (L.φ l)).M :=
  let Yk := X.obj (L.φ k)
  let Yl := X.obj (L.φ l)
  letI : TopologicalSpace Yk.M := Yk.topology
  letI : ChartedSpace H Yk.M := Yk.charted
  letI : IsManifold I ∞ Yk.M := Yk.smooth
  letI : T2Space Yk.M := Yk.t2
  letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  letI : TopologicalSpace Yl.M := Yl.topology
  letI : ChartedSpace H Yl.M := Yl.charted
  letI : IsManifold I ∞ Yl.M := Yl.smooth
  letI : T2Space Yl.M := Yl.t2
  letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  (chart (L.φ l) (seqCenterD inp.decay P L l (gamma : Nat))).hom
    ((chart (L.φ k) (seqCenterD inp.decay P L k (gamma : Nat))).inv x)

@[simp] theorem stageTarget_chart
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (k l : Nat)
    (alpha gamma : Fin (inp.pack.A s)) (z : E)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) :
    let Yk := X.obj (L.φ k)
    let Yl := X.obj (L.φ l)
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    letI : TopologicalSpace Yl.M := Yl.topology
    letI : ChartedSpace H Yl.M := Yl.charted
    letI : IsManifold I ∞ Yl.M := Yl.smooth
    letI : T2Space Yl.M := Yl.t2
    letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
    (chart (L.φ l)
        (seqCenterD inp.decay P L l (alpha : Nat))).inv
        (stageTarget inp P L s k l
          ((chart (L.φ k)
            (seqCenterD inp.decay P L k (alpha : Nat))).hom z) gamma
          (chart := chart)) =
      (chart (L.φ l)
          (seqCenterD inp.decay P L l (gamma : Nat))).transition
        (chart (L.φ l)
          (seqCenterD inp.decay P L l (alpha : Nat)))
        ((chart (L.φ k)
            (seqCenterD inp.decay P L k (alpha : Nat))).transition
          (chart (L.φ k)
            (seqCenterD inp.decay P L k (gamma : Nat))) z) := by
  rfl

theorem stageTarget_local
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (k l : Nat)
    (alpha gamma : Fin (inp.pack.A s)) (z : E)
    {chart : NormalChartFamily (I := I) X}
    (hsrc :
      let Yk := X.obj (L.φ k)
      let Yl := X.obj (L.φ l)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      stageTarget inp P L s k l
          ((chart (L.φ k)
            (seqCenterD inp.decay P L k (alpha : Nat))).hom z) gamma
          (chart := chart) ∈
        (chart (L.φ l)
          (seqCenterD inp.decay P L l (alpha : Nat))).hom.target) :
    let Yk := X.obj (L.φ k)
    let Yl := X.obj (L.φ l)
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    letI : TopologicalSpace Yl.M := Yl.topology
    letI : ChartedSpace H Yl.M := Yl.charted
    letI : IsManifold I ∞ Yl.M := Yl.smooth
    letI : T2Space Yl.M := Yl.t2
    letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
    (chart (L.φ l)
        (seqCenterD inp.decay P L l (alpha : Nat))).hom
      ((chart (L.φ l)
          (seqCenterD inp.decay P L l (gamma : Nat))).transition
        (chart (L.φ l)
          (seqCenterD inp.decay P L l (alpha : Nat)))
        ((chart (L.φ k)
            (seqCenterD inp.decay P L k (alpha : Nat))).transition
          (chart (L.φ k)
            (seqCenterD inp.decay P L k (gamma : Nat))) z)) =
      stageTarget inp P L s k l
        ((chart (L.φ k)
          (seqCenterD inp.decay P L k (alpha : Nat))).hom z) gamma
        (chart := chart) := by
  let : TopologicalSpace (X.obj (L.φ k)).M := (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M := (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M := (X.obj (L.φ k)).smooth
  let : T2Space (X.obj (L.φ k)).M := (X.obj (L.φ k)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  let : TopologicalSpace (X.obj (L.φ l)).M := (X.obj (L.φ l)).topology
  let : ChartedSpace H (X.obj (L.φ l)).M := (X.obj (L.φ l)).charted
  let : IsManifold I ∞ (X.obj (L.φ l)).M := (X.obj (L.φ l)).smooth
  let : T2Space (X.obj (L.φ l)).M := (X.obj (L.φ l)).t2
  let : T2Space (TangentBundle I (X.obj (L.φ l)).M) :=
    (X.obj (L.φ l)).t2TangentBundle
  dsimp only
  rw [← stageTarget_chart (I := I) inp P L s k l alpha gamma z
    (chart := chart)]
  exact (chart (L.φ l)
    (seqCenterD inp.decay P L l (alpha : Nat))).hom.right_inv hsrc

theorem stageTarget_subseq
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (s : Real)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) (k l : Nat)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) :
    stageTarget inp P (L.subseq hψ) s k l (chart := chart) =
      stageTarget inp P L s (ψ k) (ψ l) (chart := chart) := by
  rfl

noncomputable def stageCenterEnergy
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    {ι : Type*} [Fintype ι] (mu : ι → Real) (points : ι → Y.M)
    (y : Y.M) : Real :=
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space Y.M := Y.t2
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  letI : SigmaCompactSpace Y.M := Y.sigmaCompact
  CenterOfMass.centerEnergy (I := I) Y.metric mu points y

def IsStageCenter
    (Y : PointedRiemannianManifold.{u, uE, uH} (I := I))
    {ι : Type*} [Fintype ι] (mu : ι → Real) (points : ι → Y.M)
    (y : Y.M) : Prop :=
  ∀ z : Y.M,
    stageCenterEnergy (I := I) Y mu points y ≤
      stageCenterEnergy (I := I) Y mu points z

omit [FiniteDimensional Real E] [CompleteSpace E] [NeZero (Module.finrank Real E)]
    [I.Boundaryless] in
private theorem stageCenterChoice_heq
    {Y Y' : PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {ι : Type*} [Fintype ι]
    {mu mu' : ι → Real} {points : ι → Y.M} {points' : ι → Y'.M}
    (hY : Y = Y') (hmu : mu = mu') (hpts : HEq points points')
    (h : ∃! y : Y.M, IsStageCenter (I := I) Y mu points y)
    (h' : ∃! y : Y'.M, IsStageCenter (I := I) Y' mu' points' y) :
    HEq (Classical.choose h.exists) (Classical.choose h'.exists) := by
  subst Y'
  subst mu'
  have hpts' : points = points' := eq_of_heq hpts
  subst points'
  exact heq_of_eq
    (h.unique (Classical.choose_spec h.exists)
      (Classical.choose_spec h'.exists))

def HasUniqueStageCenter
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (hs : 0 ≤ s)
    (k l : Nat) (x : (X.obj (L.φ k)).M)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) : Prop :=
  let Y := X.obj (L.φ l)
  let i0 := baseIndex inp.decay inp.realizes inp.pack hs
  ∃! y : Y.M,
    IsStageCenter (I := I) Y
      (fun gamma => rawWeights
        (cutRaw
          (seqAtom inp.decay inp.divisor_pos P L inp.pack s k i0)
          (seqAtom inp.decay inp.divisor_pos P L inp.pack s k) i0)
        x gamma)
      (stageTarget inp P L s k l x (chart := chart)) y

theorem uniqueCenter_subseq
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (hs : 0 ≤ s)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) (k l : Nat)
    (x : (X.obj ((L.subseq hψ).φ k)).M)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) :
    HasUniqueStageCenter inp P (L.subseq hψ) s hs k l x
        (chart := chart) ↔
      HasUniqueStageCenter inp P L s hs (ψ k) (ψ l) x
        (chart := chart) := by
  have hseq :
      seqAtom inp.decay inp.divisor_pos P (L.subseq hψ) inp.pack s k =
        seqAtom inp.decay inp.divisor_pos P L inp.pack s (ψ k) := by
    funext gamma
    exact seqAtom_subseq inp.decay inp.divisor_pos P L inp.pack s hψ k gamma
  simp only [HasUniqueStageCenter, hseq,
    NetLimitData.subseq_phi, Function.comp_apply]
  rfl

noncomputable def stageComparisonMap
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (hs : 0 ≤ s)
    (k l : Nat) (x : (X.obj (L.φ k)).M)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) : (X.obj (L.φ l)).M := by
  classical
  exact
    if hx : x ∈ L.hatSourceBall inp.decay P s k then
      if huniq : HasUniqueStageCenter inp P L s hs k l x
          (chart := chart) then
        Classical.choose huniq.exists
      else
        (X.obj (L.φ l)).basepoint
    else
      (X.obj (L.φ l)).basepoint

theorem stageCompare_choose
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (hs : 0 ≤ s)
    (k l : Nat) (x : (X.obj (L.φ k)).M)
    {chart : NormalChartFamily (I := I) X}
    (hx : x ∈ L.hatSourceBall inp.decay P s k)
    (huniq : HasUniqueStageCenter inp P L s hs k l x
      (chart := chart)) :
    stageComparisonMap inp P L s hs k l x (chart := chart) =
      Classical.choose huniq.exists := by
  simp only [stageComparisonMap, hx, huniq, dite_true]

theorem stageCompare_default
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (hs : 0 ≤ s)
    (k l : Nat) (x : (X.obj (L.φ k)).M)
    {chart : NormalChartFamily (I := I) X}
    (hdefault : x ∉ L.hatSourceBall inp.decay P s k ∨
      ¬ HasUniqueStageCenter inp P L s hs k l x
        (chart := chart)) :
    stageComparisonMap inp P L s hs k l x (chart := chart) =
      (X.obj (L.φ l)).basepoint := by
  rcases hdefault with hx | huniq
  · simp only [stageComparisonMap, hx, dite_false]
  · by_cases hx : x ∈ L.hatSourceBall inp.decay P s k
    · simp only [stageComparisonMap, hx, huniq, dite_true, dite_false]
    · simp only [stageComparisonMap, hx, dite_false]

theorem stageCompare_subseq
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (hs : 0 ≤ s)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) (k l : Nat)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) :
    stageComparisonMap inp P (L.subseq hψ) s hs k l
        (chart := chart) =
      stageComparisonMap inp P L s hs (ψ k) (ψ l)
        (chart := chart) := by
  classical
  funext x
  have hcenter := uniqueCenter_subseq (I := I) inp P L s hs hψ k l x
    (chart := chart)
  have hseq :
      seqAtom inp.decay inp.divisor_pos P (L.subseq hψ) inp.pack s k =
        seqAtom inp.decay inp.divisor_pos P L inp.pack s (ψ k) := by
    funext gamma
    exact seqAtom_subseq inp.decay inp.divisor_pos P L inp.pack s hψ k gamma
  by_cases hx : x ∈ L.hatSourceBall inp.decay P s (ψ k)
  · have hx' : x ∈ (L.subseq hψ).hatSourceBall inp.decay P s k := by
      change x ∈ (L.subseq hψ).hatSourceBall inp.decay P s k at hx
      exact hx
    by_cases hu : HasUniqueStageCenter inp P L s hs (ψ k) (ψ l) x
        (chart := chart)
    · have hu' : HasUniqueStageCenter inp P (L.subseq hψ) s hs k l x
          (chart := chart) := hcenter.mpr hu
      rw [stageCompare_choose (I := I) inp P (L.subseq hψ) s hs k l x hx' hu',
        stageCompare_choose (I := I) inp P L s hs (ψ k) (ψ l) x hx hu]
      let mu : Fin (inp.pack.A s) → Real := fun gamma => rawWeights
        (cutRaw
          (seqAtom inp.decay inp.divisor_pos P (L.subseq hψ) inp.pack s k
            (baseIndex inp.decay inp.realizes inp.pack hs))
          (seqAtom inp.decay inp.divisor_pos P (L.subseq hψ) inp.pack s k)
          (baseIndex inp.decay inp.realizes inp.pack hs)) x gamma
      let mu' : Fin (inp.pack.A s) → Real := fun gamma => rawWeights
        (cutRaw
          (seqAtom inp.decay inp.divisor_pos P L inp.pack s (ψ k)
            (baseIndex inp.decay inp.realizes inp.pack hs))
          (seqAtom inp.decay inp.divisor_pos P L inp.pack s (ψ k))
          (baseIndex inp.decay inp.realizes inp.pack hs)) x gamma
      have hmu : mu = mu' := by
        simp only [mu, mu', hseq]
        rfl
      have hobj : X.obj ((L.subseq hψ).φ l) = X.obj (L.φ (ψ l)) := by
        rfl
      have htarget := congrFun
        (stageTarget_subseq (I := I) inp P L s hψ k l chart) x
      exact eq_of_heq
        (stageCenterChoice_heq (I := I) hobj hmu (heq_of_eq htarget) hu' hu)
    · have hu' : ¬ HasUniqueStageCenter inp P (L.subseq hψ) s hs k l x
          (chart := chart) :=
        fun h => hu (hcenter.mp h)
      rw [stageCompare_default (I := I) inp P (L.subseq hψ) s hs k l x
          (Or.inr hu'),
        stageCompare_default (I := I) inp P L s hs (ψ k) (ψ l) x
          (Or.inr hu)]
      simp only [NetLimitData.subseq_phi, Function.comp_apply]
  · have hx' : x ∉ (L.subseq hψ).hatSourceBall inp.decay P s k := by
      change x ∉ (L.subseq hψ).hatSourceBall inp.decay P s k at hx
      exact hx
    rw [stageCompare_default (I := I) inp P (L.subseq hψ) s hs k l x
        (Or.inl hx'),
      stageCompare_default (I := I) inp P L s hs (ψ k) (ψ l) x
        (Or.inl hx)]
    simp only [NetLimitData.subseq_phi, Function.comp_apply]

theorem stageCompare_base
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (hs : 0 ≤ s)
    (k l : Nat)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) :
    stageComparisonMap inp P L s hs k l
        (X.obj (L.φ k)).basepoint (chart := chart) =
      (X.obj (L.φ l)).basepoint := by
  classical
  let Yk := X.obj (L.φ k)
  let Yl := X.obj (L.φ l)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : T2Space Yl.M := Yl.t2
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let : SigmaCompactSpace Yl.M := Yl.sigmaCompact
  let : MetricSpace Yk.M := (P (L.φ k)).ms
  let : RiemannianBundle (fun x : Yl.M => TangentSpace I x) :=
    ⟨Yl.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : Yl.M => TangentSpace I x) :=
    ⟨Yl.metric.inner, Yl.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hx : (X.obj (L.φ k)).basepoint ∈
      L.hatSourceBall inp.decay P s k := by
    change Yk.basepoint ∈ Metric.closedBall Yk.basepoint s
    simpa only [Metric.mem_closedBall, dist_self] using hs
  by_cases huniq : HasUniqueStageCenter inp P L s hs k l
      (X.obj (L.φ k)).basepoint (chart := chart)
  · rw [stageCompare_choose (I := I) inp P L s hs k l
      Yk.basepoint hx huniq]
    let i0 := baseIndex inp.decay inp.realizes inp.pack hs
    let mu := fun gamma : Fin (inp.pack.A s) =>
      rawWeights
        (cutRaw
          (seqAtom inp.decay inp.divisor_pos P L inp.pack s k i0)
          (seqAtom inp.decay inp.divisor_pos P L inp.pack s k) i0)
        Yk.basepoint gamma
    have hdelta : mu i0 = 1 ∧ ∀ j, j ≠ i0 → mu j = 0 := by
      simpa only [mu, i0] using
        seqWeights_base inp.decay inp.divisor_pos P L inp.realizes inp.pack hs k
    have hcenterK :
        seqCenterD inp.decay P L k (i0 : Nat) = Yk.basepoint := by
      simp only [i0, baseIndex_val, seqCenterD, seqCenter_zero,
        Option.getD_some, Yk]
    have hcenterL :
        seqCenterD inp.decay P L l (i0 : Nat) = Yl.basepoint := by
      simp only [i0, baseIndex_val, seqCenterD, seqCenter_zero,
        Option.getD_some, Yl]
    have htarget :
        stageTarget inp P L s k l Yk.basepoint i0 (chart := chart) =
          Yl.basepoint := by
      change
        (chart (L.φ l)
            (seqCenterD inp.decay P L l (i0 : Nat))).hom
          ((chart (L.φ k)
            (seqCenterD inp.decay P L k (i0 : Nat))).inv Yk.basepoint) =
          Yl.basepoint
      rw [hcenterK, hcenterL]
      let cK := chart (L.φ k) Yk.basepoint
      let cL := chart (L.φ l) Yl.basepoint
      have hzeroK :
          (0 : E) ∈ cK.hom.source :=
        cK.ball_subset <| by
          simpa only [Metric.mem_ball, dist_zero_right, norm_zero] using
            cK.radius_pos
      have hinvK : cK.inv Yk.basepoint = 0 := by
        calc
          cK.inv Yk.basepoint = cK.inv (cK.hom 0) :=
            congrArg cK.inv cK.map_zero.symm
          _ = 0 := cK.hom.left_inv hzeroK
      change cL.hom (cK.inv Yk.basepoint) = Yl.basepoint
      rw [hinvK]
      exact cL.map_zero
    have hzero :
        CenterOfMass.centerEnergy (I := I) Yl.metric mu
            (stageTarget inp P L s k l Yk.basepoint (chart := chart))
            Yl.basepoint = 0 := by
      simp only [CenterOfMass.centerEnergy]
      rw [Finset.sum_eq_zero, mul_zero]
      intro i _hi
      rcases eq_or_ne i i0 with rfl | hne
      · rw [htarget, Manifold.riemannianEDist_self]
        simp
      · rw [hdelta.2 i hne, zero_mul]
    have hmin : ∀ z : Yl.M,
        CenterOfMass.centerEnergy (I := I) Yl.metric mu
            (stageTarget inp P L s k l Yk.basepoint (chart := chart))
            Yl.basepoint ≤
          CenterOfMass.centerEnergy (I := I) Yl.metric mu
            (stageTarget inp P L s k l Yk.basepoint (chart := chart)) z := by
      intro z
      rw [hzero]
      simp only [CenterOfMass.centerEnergy]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
      rcases eq_or_ne i i0 with rfl | hne
      · rw [hdelta.1]
        positivity
      · rw [hdelta.2 i hne, zero_mul]
    apply huniq.unique
    · exact Classical.choose_spec huniq.exists
    · exact hmin
  · simp only [stageComparisonMap, hx, huniq, dite_true, dite_false]

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageComparison/Map.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageComparison/Basic.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Bundle Manifold
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

theorem uniqueStage_of_fill
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (hs : 0 ≤ s)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (k l : Nat)
    (qstar : (X.obj (L.φ k)).M → (X.obj (L.φ l)).M)
    (join : (X.obj (L.φ l)).M → (X.obj (L.φ l)).M → Real →
      (X.obj (L.φ l)).M)
    (p : (X.obj (L.φ k)).M → (X.obj (L.φ l)).M)
    (rad : (X.obj (L.φ k)).M → Real)
    (x : (X.obj (L.φ k)).M)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X)
    (hcm :
      let Y := X.obj (L.φ l)
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : ConnectedSpace Y.M := hconn (L.φ l)
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace Y.M :=
        Manifold.metrizableSpace I Y.M
      letI : T3Space Y.M := inferInstance
      let i0 := baseIndex inp.decay inp.realizes inp.pack hs
      let mu := fun (y : (X.obj (L.φ k)).M) (gamma : Fin (inp.pack.A s)) =>
        rawWeights
          (cutRaw
            (seqAtom inp.decay inp.divisor_pos P L inp.pack s k i0)
            (seqAtom inp.decay inp.divisor_pos P L inp.pack s k) i0)
          y gamma
      CenterOfMassConditions (I := I) Y.metric (mu x)
        (centerAverage.activeFill mu
          (stageTarget inp P L s k l (chart := chart)) qstar x)
        join (p x) (rad x)) :
    HasUniqueStageCenter inp P L s hs k l x (chart := chart) := by
  let Y := X.obj (L.φ l)
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn (L.φ l)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let i0 := baseIndex inp.decay inp.realizes inp.pack hs
  let mu := fun (y : (X.obj (L.φ k)).M) (gamma : Fin (inp.pack.A s)) =>
    rawWeights
      (cutRaw
        (seqAtom inp.decay inp.divisor_pos P L inp.pack s k i0)
        (seqAtom inp.decay inp.divisor_pos P L inp.pack s k) i0)
      y gamma
  have huniq := centerAverage.uniqueMin_activeFill (I := I) Y.metric mu
    (stageTarget inp P L s k l (chart := chart)) qstar join p rad x hcm
  simpa only [HasUniqueStageCenter, IsStageCenter, stageCenterEnergy, i0, mu] using huniq

theorem stageCompare_eq_cm
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (hs : 0 ≤ s)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (k l : Nat)
    (qstar : (X.obj (L.φ k)).M → (X.obj (L.φ l)).M)
    (join : (X.obj (L.φ l)).M → (X.obj (L.φ l)).M → Real →
      (X.obj (L.φ l)).M)
    (p : (X.obj (L.φ k)).M → (X.obj (L.φ l)).M)
    (rad : (X.obj (L.φ k)).M → Real)
    (x : (X.obj (L.φ k)).M)
    (hx : x ∈ L.hatSourceBall inp.decay P s k)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X)
    (hcm :
      let Y := X.obj (L.φ l)
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : ConnectedSpace Y.M := hconn (L.φ l)
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace Y.M :=
        Manifold.metrizableSpace I Y.M
      letI : T3Space Y.M := inferInstance
      let i0 := baseIndex inp.decay inp.realizes inp.pack hs
      let mu := fun (y : (X.obj (L.φ k)).M) (gamma : Fin (inp.pack.A s)) =>
        rawWeights
          (cutRaw
            (seqAtom inp.decay inp.divisor_pos P L inp.pack s k i0)
            (seqAtom inp.decay inp.divisor_pos P L inp.pack s k) i0)
          y gamma
      CenterOfMassConditions (I := I) Y.metric (mu x)
        (centerAverage.activeFill mu
          (stageTarget inp P L s k l (chart := chart)) qstar x)
        join (p x) (rad x)) :
    stageComparisonMap inp P L s hs k l x (chart := chart) =
      let Y := X.obj (L.φ l)
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : ConnectedSpace Y.M := hconn (L.φ l)
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace Y.M :=
        Manifold.metrizableSpace I Y.M
      letI : T3Space Y.M := inferInstance
      let i0 := baseIndex inp.decay inp.realizes inp.pack hs
      let mu := fun (y : (X.obj (L.φ k)).M) (gamma : Fin (inp.pack.A s)) =>
        rawWeights
          (cutRaw
            (seqAtom inp.decay inp.divisor_pos P L inp.pack s k i0)
            (seqAtom inp.decay inp.divisor_pos P L inp.pack s k) i0)
          y gamma
      centerOfMass (I := I) Y.metric (mu x)
        (centerAverage.activeFill mu
          (stageTarget inp P L s k l (chart := chart)) qstar x)
        join (p x) (rad x) hcm := by
  let Y := X.obj (L.φ l)
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn (L.φ l)
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let i0 := baseIndex inp.decay inp.realizes inp.pack hs
  let mu := fun (y : (X.obj (L.φ k)).M) (gamma : Fin (inp.pack.A s)) =>
    rawWeights
      (cutRaw
        (seqAtom inp.decay inp.divisor_pos P L inp.pack s k i0)
        (seqAtom inp.decay inp.divisor_pos P L inp.pack s k) i0)
      y gamma
  let q := centerOfMass (I := I) Y.metric (mu x)
    (centerAverage.activeFill mu
      (stageTarget inp P L s k l (chart := chart)) qstar x)
    join (p x) (rad x) hcm
  change stageComparisonMap inp P L s hs k l x (chart := chart) = q
  have huniq := uniqueStage_of_fill (I := I) inp P L s hs hconn k l
    qstar join p rad x (chart := chart) hcm
  rw [stageCompare_choose (I := I) inp P L s hs k l x hx huniq]
  apply huniq.unique
  · exact Classical.choose_spec huniq.exists
  · intro z
    unfold stageCenterEnergy
    rw [← centerAverage.energy_activeFill (I := I) Y.metric mu
      (stageTarget inp P L s k l (chart := chart)) qstar x q,
      ← centerAverage.energy_activeFill (I := I) Y.metric mu
        (stageTarget inp P L s k l (chart := chart)) qstar x z]
    exact centerOfMass.min hcm z

theorem HasSupportedCenterMapConvergence.points_target_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (h8 : (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D)
    (hradRatio : 2 * exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
      ∀ (alpha : LiveSlot L inp.pack r) (z : E), z ∈ U alpha →
        ∀ gamma : Fin (inp.pack.A r),
          stageWeightSub inp.toSeedWithDivisor P L hr phi hphi alpha k z gamma ≠ 0 →
            let Lphi := L.subseq hphi
            let Yk := X.obj (Lphi.φ k)
            let Yl := X.obj (Lphi.φ l)
            letI : TopologicalSpace Yk.M := Yk.topology
            letI : ChartedSpace H Yk.M := Yk.charted
            letI : IsManifold I ∞ Yk.M := Yk.smooth
            letI : T2Space Yk.M := Yk.t2
            letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
            letI : TopologicalSpace Yl.M := Yl.topology
            letI : ChartedSpace H Yl.M := Yl.charted
            letI : IsManifold I ∞ Yl.M := Yl.smooth
            letI : T2Space Yl.M := Yl.t2
            letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
            let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
              (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
            let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
              (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
            chiL.symm (stagePointsSub inp.toSeedWithDivisor P L phi hphi alpha k l z gamma) =
                stageTarget inp.toSeedWithDivisor P Lphi r k l (chiK.symm z) gamma ∧
              chiL (stageTarget inp.toSeedWithDivisor P Lphi r k l (chiK.symm z) gamma) =
                stagePointsSub inp.toSeedWithDivisor P L phi hphi alpha k l z gamma := by
  classical
  let Lphi := L.subseq hphi
  let (alpha : LiveSlot L inp.pack r) :
      Finite (InterSlot L inp.pack r alpha) :=
    Finite.of_injective
      (fun target : InterSlot L inp.pack r alpha => target.1.1)
      (by
        intro a b hab
        apply Subtype.ext
        apply Subtype.ext
        exact hab)
  have hpts := hdata.points_eq_ne inp h8 hradRatio P L hstable hr
    phi hphi U C0 C1 aInf Jinf Jbarinf
  obtain ⟨hgp, hrad⟩ := inp.exponential_scale_tails h8 hradRatio P L r
  have hgpPhi : ExponentialRadiusScaleTail (I := I) inp.decay inp.D P
      Lphi inp.pack r :=
    hgp.subseq inp.decay inp.D P L inp.pack r hphi
  have hradPhi : ExponentialBallRadiusTail (I := I) inp.decay inp.D P
      Lphi inp.pack r (exponentialBallRadiusFactor inp.decay inp.D) :=
    hrad.subseq inp.decay inp.D P L inp.pack r
      (exponentialBallRadiusFactor inp.decay inp.D) hphi
  have hcenters : ∀ᶠ k in Filter.atTop,
      ∀ beta : LiveSlot L inp.pack r,
        seqCenter inp.decay inp.D P (Lphi.φ k) (beta.1 : Nat) =
          some (seqCenterD inp.decay P Lphi k (beta.1 : Nat)) :=
    Filter.eventually_all.mpr fun beta =>
      seqCenterD_live inp.decay P Lphi (beta.1 : Nat) (by
        simpa only [Lphi, NetLimitData.subseq] using beta.2)
  have hfactor : (8 : Real) ≤ exponentialBallRadiusFactor inp.decay inp.D := by
    have hExp : (1 : Real) ≤
        Real.exp (inp.decay.C * (20 * inp.decay.lambda inp.D 0)) := by
      rw [show (1 : Real) = Real.exp 0 from Real.exp_zero.symm]
      exact Real.exp_le_exp.mpr
        (mul_nonneg inp.decay.C_nonneg
          (by nlinarith [(inp.decay.lambda_pos inp.divisor_pos 0).le]))
    rw [exponentialBallRadiusFactor]
    nlinarith
  have hrev : ∀ᶠ l in Filter.atTop,
      ∀ (alpha : LiveSlot L inp.pack r)
        (target : InterSlot L inp.pack r alpha),
        NormalOverlapOn (I := I) (X.obj (Lphi.φ l))
          (seqCenterD inp.decay P Lphi l (target.1.1 : Nat))
          (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
          (Metric.ball 0 (8 * L.lamInf (target.1.1 : Nat))) := by
    refine Filter.eventually_all.mpr fun alpha => ?_
    refine Filter.eventually_all.mpr fun target => ?_
    have hinterRev : ∀ᶠ n in Filter.atTop,
        BInter inp.decay inp.D P L.lamInf
          (target.1.1 : Nat) (alpha.1 : Nat) (L.φ n) :=
      target.2.mono fun _ hn =>
        BInter.symm inp.decay inp.D P L.lamInf hn
    have ht := hphi.tendsto_atTop.eventually
      (inp.pair_overlap_tail hradRatio P L r
        target.1 alpha hinterRev)
    exact ht.mono fun l hl => by
      rw [show Lphi = L.subseq hphi from rfl, seqCenterD_subseq]
      exact hl.2.2.2.2.2.1
  have hall := hpts.and (hgpPhi.and (hradPhi.and (hcenters.and hrev)))
  rw [Filter.eventually_atTop] at hall
  rcases hall with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro k hk l hl
  rcases hN k hk with ⟨hptsK, hgpK, hradK, hcentersK, _hrevK⟩
  have hrevL := (hN l hl).2.2.2.2
  intro alpha z hz gamma hweight
  let Yk := X.obj (Lphi.φ k)
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : T2Space Yl.M := Yl.t2
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  obtain ⟨target, htarget, hraw⟩ :=
    hptsK alpha l z hz gamma hweight
  subst gamma
  have hGpGamma : 8 * L.lamInf (target.1.1 : Nat) ≤
      expMapC2Radius (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi k (target.1.1 : Nat)) := by
    have hscale : 8 * Lphi.lamInf (target.1.1 : Nat) ≤
        exponentialBallRadiusFactor inp.decay inp.D *
          Lphi.lamInf (target.1.1 : Nat) :=
      mul_le_mul_of_nonneg_right hfactor
        (inp.decay.lambda_pos inp.divisor_pos
          (L.rInf (target.1.1 : Nat))).le
    have hcenter := hcentersK target.1
    have hradTarget := hradK target.1.1
      (seqCenterD inp.decay P Lphi k (target.1.1 : Nat)) (by
        simpa only using hcenter)
    simpa only [Lphi, NetLimitData.subseq_lamInf] using
      hscale.trans hradTarget.2
  have hgpOrig : ExponentialRadiusScaleAt (I := I) inp.decay inp.D P
      L inp.pack r (phi k) := by
    intro delta c hc
    simpa only [Lphi, NetLimitData.subseq_phi, Function.comp_apply,
      NetLimitData.subseq_lamInf] using hgpK delta c hc
  have hweightOrig :
      stageWeight inp P L hr alpha (phi k) z target.1.1 ≠ 0 := by
    simpa only [stageWeight, stageWeightSub_eq, rawWeights, cutRaw,
      seqAtomChart, NormalChartFamily.hom, c2RadiusNormalChartFamily,
      c2_radius_normal_ball_chart_apply, MetricCompactnessAssumptions.toSeedWithDivisor] using hweight
  have hsmall : normalTransition (I := I) Yk
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
        (seqCenterD inp.decay P Lphi k (target.1.1 : Nat)) z ∈
      Metric.closedBall 0 (6 * L.lamInf (target.1.1 : Nat)) := by
    have hs := stageWeight_small inp P L hr alpha (phi k) hgpOrig
      target.1.1 (by
        simpa only [Yk, Lphi, NetLimitData.subseq_phi, Function.comp_apply,
          seqCenterD_subseq] using hGpGamma) z hweightOrig
    simpa only [Yk, Lphi, NetLimitData.subseq_phi, Function.comp_apply,
      seqCenterD_subseq] using hs
  have hv : normalTransition (I := I) Yk
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
        (seqCenterD inp.decay P Lphi k (target.1.1 : Nat)) z ∈
      Metric.ball 0 (8 * L.lamInf (target.1.1 : Nat)) := by
    rw [Metric.mem_ball] at ⊢
    rw [Metric.mem_closedBall] at hsmall
    have hlam : 0 < L.lamInf (target.1.1 : Nat) :=
      inp.decay.lambda_pos inp.divisor_pos (L.rInf (target.1.1 : Nat))
    nlinarith
  have hU8 : U alpha ⊆
      Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat)) := by
    have hdata' := hdata
    dsimp only [HasSupportedCenterMapConvergence] at hdata'
    exact hdata'.2.1 alpha
  have hGpAlpha : 8 * L.lamInf (alpha.1 : Nat) ≤
      expMapC2Radius (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) := by
    have hscale : 8 * Lphi.lamInf (alpha.1 : Nat) ≤
        exponentialBallRadiusFactor inp.decay inp.D *
          Lphi.lamInf (alpha.1 : Nat) :=
      mul_le_mul_of_nonneg_right hfactor
        (inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))).le
    have hcenter := hcentersK alpha
    have hradAlpha := hradK alpha.1
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) (by
        simpa only using hcenter)
    simpa only [Lphi, NetLimitData.subseq_lamInf] using
      hscale.trans hradAlpha.2
  have hzNorm : ‖z‖ < expMapC2Radius (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) := by
    have hz8 : ‖z‖ < 8 * L.lamInf (alpha.1 : Nat) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hU8 hz
    exact hz8.trans_le hGpAlpha
  have hzExpSource : z ∈
      (NormalCoordinates.expMapDiffeo (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) hzNorm
  have hzChartSource : z ∈
      (NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).symm.source := by
    change z ∈ (NormalCoordinates.normalChartAt (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).target
    simpa only [NormalCoordinates.normalChartAt_target_eq] using hzExpSource
  have hchiK :
      (NormalCoordinates.normalChartAt (I := I) Yk.metric
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).symm z =
        NormalCoordinates.expMapDiffeo (I := I) Yk.metric
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) z := by
    rw [NormalCoordinates.normalChartAt_symm_apply (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) hzChartSource]
    exact (NormalCoordinates.expMapDiffeo_apply_eq (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) hzExpSource).symm
  have hsrc : stageTarget inp.toSeedWithDivisor P Lphi r k l
        ((NormalCoordinates.normalChartAt (I := I) Yk.metric
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).symm z)
        target.1.1 ∈
      (NormalCoordinates.normalChartAt (I := I) Yl.metric
        (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))).source := by
    have hov := (hrevL alpha target _ hv).2
    rw [hchiK]
    simpa only [stageTarget, normalTransition, Yk, Yl,
      MetricCompactnessAssumptions.toSeedWithDivisor, c2RadiusNormalChartFamily, c2_radius_normal_ball_chart_inv,
      c2_radius_normal_ball_chart_apply] using hov
  rw [hraw]
  constructor
  · have hchart :
        NormalCoordinates.normalChartAt (I := I) Yl.metric
            (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
            (stageTarget inp.toSeedWithDivisor P Lphi r k l
              ((NormalCoordinates.normalChartAt (I := I) Yk.metric
                (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).symm z)
              target.1.1) =
          normalTransition (I := I) Yl
            (seqCenterD inp.decay P Lphi l (target.1.1 : Nat))
            (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
            (normalTransition (I := I) Yk
              (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
              (seqCenterD inp.decay P Lphi k (target.1.1 : Nat)) z) := by
      rw [hchiK]
      simpa only [MetricCompactnessAssumptions.toSeedWithDivisor, c2RadiusNormalChartFamily,
        c2_radius_normal_ball_chart_inv, c2_radius_normal_ball_chart_transition, c2_radius_normal_ball_chart_apply] using
        (stageTarget_chart (I := I) inp.toSeedWithDivisor P Lphi r k l
          alpha.1 target.1.1 z
            (chart := c2RadiusNormalChartFamily (I := I) X))
    rw [← hchart]
    exact (NormalCoordinates.normalChartAt (I := I) Yl.metric
      (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))).left_inv hsrc
  · exact stageTarget_chart (I := I) inp.toSeedWithDivisor P Lphi r k l
      alpha.1 target.1.1 z
        (chart := c2RadiusNormalChartFamily (I := I) X)

theorem HasSupportedCenterMapConvergence.points_target_dist
    (inp : MetricCompactnessAssumptions (I := I) X)
    (h8 : (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D)
    (hradRatio : 2 * exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
      ∀ gamma : Fin (inp.pack.A r),
        stageWeightSub inp P L hr phi hphi alpha k z gamma ≠ 0 →
          let Lphi := L.subseq hphi
          let Yk := X.obj (Lphi.φ k)
          let Yl := X.obj (Lphi.φ l)
          letI : TopologicalSpace Yk.M := Yk.topology
          letI : ChartedSpace H Yk.M := Yk.charted
          letI : IsManifold I ∞ Yk.M := Yk.smooth
          letI : T2Space Yk.M := Yk.t2
          letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
          letI : TopologicalSpace Yl.M := Yl.topology
          letI : ChartedSpace H Yl.M := Yl.charted
          letI : IsManifold I ∞ Yl.M := Yl.smooth
          letI : T2Space Yl.M := Yl.t2
          letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
          letI : MetricSpace Yl.M := (P (Lphi.φ l)).ms
          let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
            (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
          let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
            (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
          dist (chiL.symm z)
            (stageTarget inp P Lphi r k l (chiK.symm z) gamma) < eps := by
  obtain ⟨_hU, _hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr U C0 C1 aInf Jinf Jbarinf alpha
  have hC0U : C0 alpha ⊆ U alpha :=
    hC01.trans (interior_subset.trans hC1U)
  obtain ⟨Nt, htarget⟩ := hdata.points_target_tail inp h8 hradRatio
    P L hstable hr phi hphi U C0 C1 aInf Jinf Jbarinf
  obtain ⟨Nd, hdist⟩ := hdata.points_dist_tail inp P L hr phi hphi U C0 C1
    aInf Jinf Jbarinf alpha eps heps
  refine ⟨max Nt Nd, ?_⟩
  intro k hk l hl z hz gamma hweight
  have hkT : Nt ≤ k := (le_max_left Nt Nd).trans hk
  have hlT : Nt ≤ l := (le_max_left Nt Nd).trans hl
  have hkD : Nd ≤ k := (le_max_right Nt Nd).trans hk
  have hlD : Nd ≤ l := (le_max_right Nt Nd).trans hl
  have heq := htarget k hkT l hlT alpha z (hC0U hz) gamma hweight
  have hclose := hdist k hkD l hlD z hz gamma
  dsimp only at heq ⊢
  rw [← heq.1]
  exact hclose

theorem HasSupportedCenterMapConvergence.actual_cm_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (aMin : Real) (haMin : 0 < aMin)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (h8 : (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D)
    (hradRatio : 2 * exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L inp.pack r → NNReal)
    (δ : LiveSlot L inp.pack r → Real)
    (hqdata : ∀ gamma : LiveSlot L inp.pack r,
      let rho := aMin * inp.decay.mu (L.rInf (gamma.1 : Nat) + 1)
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rho ∧
        2 * rho < (q gamma : Real))
    (hqAcc : ∀ gamma : LiveSlot L inp.pack r,
      3 * inp.normalBounds.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
        (2 / 3 : Real) * (q gamma : Real))
    (hbranch : ∀ᶠ n in Filter.atTop,
      HasControlledLiveNormalBranches (I := I) P (L.subseq hphi) inp.pack r n
        hcomplete hconn aMin q δ)
    (hscale : ∀ᶠ n in Filter.atTop,
      ∀ gamma : LiveSlot L inp.pack r,
        let Lphi := L.subseq hphi
        let rho := aMin * inp.decay.mu (Lphi.rInf (gamma.1 : Nat) + 1)
        let x := seqCenterD inp.decay P Lphi n (gamma.1 : Nat)
        letI : TopologicalSpace (X.obj (Lphi.φ n)).M :=
          (X.obj (Lphi.φ n)).topology
        letI : ChartedSpace H (X.obj (Lphi.φ n)).M :=
          (X.obj (Lphi.φ n)).charted
        letI : IsManifold I ∞ (X.obj (Lphi.φ n)).M :=
          (X.obj (Lphi.φ n)).smooth
        letI : T2Space (TangentBundle I (X.obj (Lphi.φ n)).M) :=
          (X.obj (Lphi.φ n)).t2TangentBundle
        Metric.ball (0 : E) rho ⊆
            normalQuarter (I := I) (X.obj (Lphi.φ n)) x ∧
          rho ≤ inp.normalBounds.radius (Lphi.φ n) x ∧
          rho / 2 ≤ metricCoerciveExpRadius
            (I := I) (X.obj (Lphi.φ n)).metric x)
    (alpha : LiveSlot L inp.pack r)
    (eps : Real) (heps : 0 < eps) :
    ∃ rad : Real, 0 < rad ∧ rad < eps ∧
      ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
        let Lphi := L.subseq hphi
        let Yk := X.obj (Lphi.φ k)
        let Yl := X.obj (Lphi.φ l)
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : TopologicalSpace Yl.M := Yl.topology
        letI : ChartedSpace H Yl.M := Yl.charted
        letI : IsManifold I ∞ Yl.M := Yl.smooth
        letI : IsManifold I 1 Yl.M := IsManifold.of_le
          (I := I) (M := Yl.M) (n := ∞) (by decide)
        letI : SigmaCompactSpace Yl.M := Yl.sigmaCompact
        letI : T2Space Yl.M := Yl.t2
        letI : ConnectedSpace Yl.M := hconn (Lphi.φ l)
        letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
        letI : TopologicalSpace.MetrizableSpace Yl.M :=
          Manifold.metrizableSpace I Yl.M
        letI : T3Space Yl.M := inferInstance
        letI : RiemannianBundle (fun y : Yl.M ↦ TangentSpace I y) :=
          Yl.riemBundle (I := I)
        letI : (y : Yl.M) → InnerProductSpace Real (TangentSpace I y) :=
          Yl.riemInner (I := I)
        letI : IsContinuousRiemannianBundle E
            (fun y : Yl.M ↦ TangentSpace I y) := Yl.riemBundle_cont (I := I)
        letI : EMetricSpace Yl.M := Yl.emetricSpace (I := I)
        letI : CompleteSpace Yl.M :=
          MetricComplete.complete (I := I) Yl (hcomplete.complete (Lphi.φ l))
        letI : MetricSpace Yl.M :=
          HopfRinow.riemMetricSpace (I := I) (M := Yl.M)
        let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
        let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
          (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
        let mu := stageWeightSub inp P L hr phi hphi alpha k
        let stagePoints := fun w gamma =>
          stageTarget inp P Lphi r k l (chiK.symm w) gamma
        let qstar := fun w => chiL.symm w
        let join := minJoin (I := I) Yl.metric (normal_enorm (I := I) Yl)
        ∃ hcm : CenterOfMassConditions (I := I) Yl.metric (mu z)
            (centerAverage.activeFill mu stagePoints qstar z)
            join (qstar z) rad,
          HasChartCenterOfMassSolution (I := I) Yl (hcomplete.complete (Lphi.φ l))
            (hconn (Lphi.φ l))
            (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
            (c2RadiusNormalBallChart (I := I) Yl
              (seqCenterD inp.decay P Lphi l (alpha.1 : Nat)))
            (q := q alpha) (delta := δ alpha) (mu z)
            (centerAverage.activeFill mu stagePoints qstar z)
            join (qstar z) rad hcm ∧
          dist
              (chiL (centerOfMass (I := I) Yl.metric (mu z)
                (centerAverage.activeFill mu stagePoints qstar z)
                join (qstar z) rad hcm))
              z ≤ 4 * rad := by
  let Lphi := L.subseq hphi
  let rhoBase := aMin * inp.decay.mu (L.rInf (alpha.1 : Nat) + 1)
  let gap := rhoBase / 2 - 4 * L.lamInf (alpha.1 : Nat)
  have hgap : 0 < gap := by
    dsimp only [gap, rhoBase]
    linarith [lamInf_lt_halfMin inp.decay inp.divisor_pos hphys P L
      (alpha.1 : Nat)]
  let rad := min (gap / 12) (eps / 2)
  have hrad : 0 < rad := by
    dsimp only [rad]
    exact lt_min (div_pos hgap (by norm_num)) (div_pos heps (by norm_num))
  have hradEps : rad < eps := by
    have hle : rad ≤ eps / 2 := min_le_right _ _
    linarith
  have hcageReal : 4 * L.lamInf (alpha.1 : Nat) + 6 * rad <
      rhoBase / 2 := by
    have hradGap : rad ≤ gap / 12 := min_le_left _ _
    dsimp only [gap] at hradGap
    nlinarith
  have hcage : ENNReal.ofReal
        (4 * L.lamInf (alpha.1 : Nat) + 6 * rad) <
      ENNReal.ofReal (rhoBase / 2) := by
    exact (ENNReal.ofReal_lt_ofReal_iff
      (div_pos (mul_pos haMin (inp.decay.mu_pos _)) (by norm_num))).2 (by
        simpa only [rhoBase] using hcageReal)
  obtain ⟨_hgp, _hradTail⟩ :=
    inp.exponential_scale_tails h8 hradRatio P L r
  have hweightEv := hdata.weightSub_ev inp P L hr phi hphi
    U C0 C1 aInf Jinf Jbarinf
  rw [Filter.eventually_atTop] at hweightEv
  rcases hweightEv with ⟨Nw, hweight⟩
  obtain ⟨Np, hpts⟩ := hdata.points_target_dist inp h8 hradRatio
    P L hstable hr phi hphi U C0 C1 aInf Jinf Jbarinf alpha rad hrad
  rw [Filter.eventually_atTop] at hbranch hscale
  rcases hbranch with ⟨Nb, hbranch⟩
  rcases hscale with ⟨Ns, hscale⟩
  obtain ⟨_hU, _hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr U C0 C1 aInf Jinf Jbarinf alpha
  have hC0U : C0 alpha ⊆ U alpha :=
    hC01.trans (interior_subset.trans hC1U)
  refine ⟨rad, hrad, hradEps, max (max Nw Np) (max Nb Ns), ?_⟩
  intro k hk l hl z hz
  have hkW : Nw ≤ k := by omega
  have hkP : Np ≤ k := by omega
  have hlP : Np ≤ l := by omega
  have hlB : Nb ≤ l := by omega
  have hlS : Ns ≤ l := by omega
  let Yk := X.obj (Lphi.φ k)
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : IsManifold I 1 Yl.M := IsManifold.of_le
    (I := I) (M := Yl.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Yl.M := Yl.sigmaCompact
  let : T2Space Yl.M := Yl.t2
  let : ConnectedSpace Yl.M := hconn (L.φ (phi l))
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Yl.M :=
    Manifold.metrizableSpace I Yl.M
  let : T3Space Yl.M := inferInstance
  let : RiemannianBundle (fun y : Yl.M ↦ TangentSpace I y) :=
    Yl.riemBundle (I := I)
  let : (y : Yl.M) → InnerProductSpace Real (TangentSpace I y) :=
    Yl.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Yl.M ↦ TangentSpace I y) := Yl.riemBundle_cont (I := I)
  let : EMetricSpace Yl.M := Yl.emetricSpace (I := I)
  let : CompleteSpace Yl.M :=
    MetricComplete.complete (I := I) Yl (hcomplete.complete (L.φ (phi l)))
  let : MetricSpace Yl.M :=
    HopfRinow.riemMetricSpace (I := I) (M := Yl.M)
  let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
    (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
  let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
    (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
  let mu := stageWeightSub inp P L hr phi hphi alpha k
  let stagePoints := fun w gamma =>
    stageTarget inp P Lphi r k l (chiK.symm w) gamma
  let qstar := fun w => chiL.symm w
  let p := qstar z
  let x0 := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let rho := aMin * inp.decay.mu (L.rInf (alpha.1 : Nat) + 1)
  let join := minJoin (I := I) Yl.metric (normal_enorm (I := I) Yl)
  let points := centerAverage.activeFill mu stagePoints qstar z
  have hmu := hweight k hkW alpha
  have hzU : z ∈ U alpha := hC0U hz
  obtain ⟨_hRad, hExp, hMaps⟩ :=
    hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf l alpha
  have hzBall := hExp hzU
  have hzNorm : ‖z‖ < expMapC2Radius (I := I) Yl.metric x0 := by
    simpa only [Metric.mem_ball, dist_zero_right, Yl, x0, Lphi,
      NetLimitData.subseq_phi, Function.comp_apply, seqCenterD_subseq,
      NormalChartFamily.radius, c2RadiusNormalChartFamily,
      c2_radius_normal_ball_chart_radius] using hzBall
  have hzTarget : z ∈ chiL.target := by
    exact ball_subset_normalChartAt_target (I := I) Yl.metric x0 hzNorm
  have hzExpSource : z ∈
      (NormalCoordinates.expMapDiffeo (I := I) Yl.metric x0).source := by
    simpa only [chiL, NormalCoordinates.normalChartAt_target_eq] using hzTarget
  have hzChartSource : z ∈
      (NormalCoordinates.normalChartAt (I := I) Yl.metric x0).symm.source := by
    change z ∈ (NormalCoordinates.normalChartAt (I := I) Yl.metric x0).target
    simpa only [NormalCoordinates.normalChartAt_target_eq] using hzExpSource
  have hchiL : chiL.symm z =
      (c2RadiusNormalChartFamily (I := I) X).hom (L.φ (phi l))
        (seqCenterD inp.decay P L (phi l) (alpha.1 : Nat)) z := by
    change (NormalCoordinates.normalChartAt (I := I) Yl.metric x0).symm z = _
    rw [NormalCoordinates.normalChartAt_symm_apply (I := I) Yl.metric x0
      hzChartSource]
    rw [← NormalCoordinates.expMapDiffeo_apply_eq (I := I) Yl.metric x0 hzExpSource]
    simp only [Yl, x0, Lphi, NetLimitData.subseq_phi, Function.comp_apply,
      seqCenterD_subseq, NormalChartFamily.hom, c2RadiusNormalChartFamily,
      c2_radius_normal_ball_chart_apply]
  have hactive : ∀ gamma, mu z gamma ≠ 0 →
      dist p (stagePoints z gamma) < rad := by
    intro gamma hne
    have hproper := hpts k hkP l hlP z hz gamma hne
    have hhd : inp.decay.dist (Lphi.φ l) p (stagePoints z gamma) < rad := by
      rw [← ProperMetricOn.dist_eq inp.decay inp.realizes P (Lphi.φ l)]
      exact hproper
    have hed : riemannianEDist I p (stagePoints z gamma) =
        ENNReal.ofReal (inp.decay.dist (Lphi.φ l) p (stagePoints z gamma)) := by
      have hrealize := inp.realizes.edist_eq (Lphi.φ l) p (stagePoints z gamma)
      change riemannianEDist I p (stagePoints z gamma) = _ at hrealize
      exact hrealize
    rw [HopfRinow.riemMetric_dist_eq, hed,
      ENNReal.toReal_ofReal (inp.realizes.dist_nonneg
        (Lphi.φ l) p (stagePoints z gamma))]
    exact hhd
  have hptsFilled : ∀ gamma, dist p (points gamma) < rad := by
    simpa only [points, p] using
      centerAverage.activeFill_close
        (g := Yl.metric) (μ := mu) (points := stagePoints) (qstar := qstar)
        (x := z) hrad hactive
  have hpHat : p ∈
      Lphi.hatBall inp.decay inp.D P inp.pack r l alpha.1 := by
    have hpGeom := (hMaps hzU).1
    change chiL.symm z ∈ Lphi.hatBall inp.decay inp.D P inp.pack r l alpha.1
    rw [NetLimitData.hatBall_subseq, hchiL]
    exact hpGeom
  have hproperCenter :
      (letI : MetricSpace Yl.M := (P (Lphi.φ l)).ms
       dist p x0) < 4 * L.lamInf (alpha.1 : Nat) := by
    have hhat := hat_dist_centerD inp.decay P Lphi inp.pack r hpHat
    simpa only [x0, Lphi, NetLimitData.subseq_lamInf] using hhat
  have hhdCenter : inp.decay.dist (Lphi.φ l) p x0 <
      4 * L.lamInf (alpha.1 : Nat) := by
    rw [← ProperMetricOn.dist_eq inp.decay inp.realizes P (Lphi.φ l) p x0]
    exact hproperCenter
  have hedCenter : riemannianEDist I p x0 =
      ENNReal.ofReal (inp.decay.dist (Lphi.φ l) p x0) := by
    have hrealize := inp.realizes.edist_eq (Lphi.φ l) p x0
    change riemannianEDist I p x0 = _ at hrealize
    exact hrealize
  have hpq : dist x0 p ≤ 4 * L.lamInf (alpha.1 : Nat) := by
    rw [dist_comm, HopfRinow.riemMetric_dist_eq, hedCenter,
      ENNReal.toReal_ofReal (inp.realizes.dist_nonneg (Lphi.φ l) p x0)]
    exact hhdCenter.le
  have hscaleL := hscale l hlS alpha
  dsimp only [Lphi] at hscaleL
  rcases hscaleL with ⟨hquarter, hρmetric, hρexp⟩
  have hρexp' : rho / 2 ≤ metricCoerciveExpRadius (I := I) Yl.metric x0 := by
    simpa only [rho, Yl, x0, Lphi, NetLimitData.subseq] using hρexp
  have hfull := hbranch l hlB alpha
  rcases hqdata alpha with ⟨_hq, _hδ, hρ, hρq⟩
  have hstrict : StrictDistanceConvexity (I := I) Yl.metric points join p rad := by
    simpa only [Yl, x0, rho, points, join, Lphi, NetLimitData.subseq] using
      HasControlledNormalBranch.strict_distance_convexity (I := I) inp.normalBounds (Lphi.φ l)
        (hcomplete.complete (Lphi.φ l)) (hconn (Lphi.φ l)) x0 hfull
        (hqAcc alpha) points p rad (4 * L.lamInf (alpha.1 : Nat))
        hquarter hρ hρq hρmetric hρexp hrad hpq hptsFilled hcage
  let hcomplete' :=
    NetLimitData.sourceComplete (I := I) inp.decay P Lphi l hcomplete
      (hconn (Lphi.φ l))
  have hcm : CenterOfMassConditions (I := I) Yl.metric (mu z) points join p rad := by
    simpa only [points, p] using
      centerAverage.inputOfFillSelf (I := I)
        (g := Yl.metric) (μ := mu) (points := stagePoints) (join := join)
        (r := fun _ => rad) (qstar := qstar) z hcomplete' hrad hactive
        (hmu.nonneg z hzU) (hmu.pos z hzU) hstrict
  have hcage2 : ENNReal.ofReal
        (4 * L.lamInf (alpha.1 : Nat) + 2 * rad) <
      ENNReal.ofReal (rhoBase / 2) := by
    apply (ENNReal.ofReal_le_ofReal ?_).trans_lt hcage
    nlinarith [hrad]
  have hqdataPhi : ∀ gamma : LiveSlot Lphi inp.pack r,
      let rhoGamma := aMin * inp.decay.mu
        (Lphi.rInf (gamma.1 : Nat) + 1)
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rhoGamma ∧
        2 * rhoGamma < (q gamma : Real) := by
    intro gamma
    simpa only [Lphi, NetLimitData.subseq] using hqdata gamma
  have hbranchScale : ∀ gamma : LiveSlot Lphi inp.pack r,
      let rhoGamma := aMin * inp.decay.mu
        (Lphi.rInf (gamma.1 : Nat) + 1)
      let xGamma := seqCenterD inp.decay P Lphi l (gamma.1 : Nat)
      letI : TopologicalSpace (X.obj (Lphi.φ l)).M :=
        (X.obj (Lphi.φ l)).topology
      letI : ChartedSpace H (X.obj (Lphi.φ l)).M :=
        (X.obj (Lphi.φ l)).charted
      letI : IsManifold I ∞ (X.obj (Lphi.φ l)).M :=
        (X.obj (Lphi.φ l)).smooth
      letI : T2Space (TangentBundle I (X.obj (Lphi.φ l)).M) :=
        (X.obj (Lphi.φ l)).t2TangentBundle
      HasControlledNormalBranch (I := I) (X.obj (Lphi.φ l))
          (hcomplete.complete (Lphi.φ l)) (hconn (Lphi.φ l)) xGamma
          (q gamma) (δ gamma) rhoGamma ∧
        rhoGamma ≤ inp.normalBounds.radius (Lphi.φ l) xGamma ∧
        rhoGamma / 2 ≤ metricCoerciveExpRadius
          (I := I) (X.obj (Lphi.φ l)).metric xGamma := by
    intro gamma
    have hfullGamma := hbranch l hlB gamma
    have hscaleGamma := hscale l hlS gamma
    dsimp only [Lphi] at hscaleGamma ⊢
    exact ⟨hfullGamma, hscaleGamma.2.1, hscaleGamma.2.2⟩
  have hout := exists_hat_center_of_massC_at (I := I) inp.decay P inp.realizes
    Lphi inp.pack r l hcomplete hconn q δ hqdataPhi hbranchScale alpha
    (mu z) points join p rad hcm (hmu.sum_one z hzU) hpHat hcage2
  let c := centerOfMass (I := I) Yl.metric (mu z) points join p rad hcm
  have hcMem : c ∈ Metric.closedBall p (2 * rad) := by
    simpa only [c] using centerOfMass.mem hcm
  have hpc : dist p c ≤ 2 * rad := by
    simpa only [dist_comm] using Metric.mem_closedBall.mp hcMem
  have hjoinDist {t : Real} (ht : 0 ≤ t) :
      dist p (join p c t) ≤ dist p c * t := by
    have hed := minJoin_edist_le (I := I) Yl.metric
      (normal_enorm (I := I) Yl) p c ht
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    have hmul : 0 ≤ (riemannianEDist I p c).toReal * t :=
      mul_nonneg ENNReal.toReal_nonneg ht
    rw [ENNReal.toReal_ofReal hmul] at hmono
    simpa only [join, ← HopfRinow.riemMetric_dist_eq] using hmono
  have hjoin : Set.MapsTo (join p c) (Set.Icc (0 : Real) 1)
      (chiL.source ∩ chiL ⁻¹' Metric.ball (0 : E) rhoBase) := by
    intro t ht
    have hpt : dist p (join p c t) ≤ 2 * rad := by
      calc
        dist p (join p c t) ≤ dist p c * t := hjoinDist ht.1
        _ ≤ dist p c * 1 :=
          mul_le_mul_of_nonneg_left ht.2 dist_nonneg
        _ ≤ 2 * rad := by simpa only [mul_one] using hpc
    have hxt : dist x0 (join p c t) ≤
        4 * L.lamInf (alpha.1 : Nat) + 2 * rad := by
      calc
        dist x0 (join p c t) ≤ dist x0 p + dist p (join p c t) :=
          dist_triangle _ _ _
        _ ≤ 4 * L.lamInf (alpha.1 : Nat) + 2 * rad :=
          add_le_add hpq hpt
    have htReal : (riemannianEDist I x0 (join p c t)).toReal ≤
        4 * L.lamInf (alpha.1 : Nat) + 2 * rad := by
      rw [← HopfRinow.riemMetric_dist_eq]
      exact hxt
    have htExp : (riemannianEDist I x0 (join p c t)).toReal <
        metricCoerciveExpRadius (I := I) Yl.metric x0 := by
      apply htReal.trans_lt
      calc
        4 * L.lamInf (alpha.1 : Nat) + 2 * rad < rhoBase / 2 := by
          nlinarith [hrad]
        _ ≤ metricCoerciveExpRadius (I := I) Yl.metric x0 := by
          simpa only [rhoBase] using hρexp'
    have htControl := inp.normalBounds.raw_chart_mem_norm_le (Lphi.φ l) x0
      (join p c t) ⟨Exponential.riemannianEDist_ne_top (I := I) _ _, htExp⟩
    refine ⟨htControl.1, ?_⟩
    change chiL (join p c t) ∈ Metric.ball (0 : E) rhoBase
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖chiL (join p c t)‖ ≤
          2 * (riemannianEDist I x0 (join p c t)).toReal := by
        simpa only [chiL, Yl, x0, Lphi] using htControl.2
      _ ≤ 2 * (4 * L.lamInf (alpha.1 : Nat) + 2 * rad) :=
        mul_le_mul_of_nonneg_left htReal (by norm_num)
      _ < rhoBase := by nlinarith [hcageReal, hrad]
  have hEquiv : NormalCoordMetricEquivOn (I := I) Yl x0
      (Metric.ball (0 : E) rhoBase) := by
    intro w hw v
    exact inp.normalBounds.metric_equiv (Lphi.φ l) x0 w
      (Metric.ball_subset_ball hρmetric hw) v
  have hchart := NormalCoordMetricEquivOn.chart_dist_le
    (I := I) Yl (hcomplete.complete (Lphi.φ l)) (hconn (Lphi.φ l))
      (normal_enorm (I := I) Yl) hEquiv hjoin
  have hchart' : dist (chiL p) (chiL c) ≤ Real.sqrt 2 * dist p c := by
    simpa only [chiL, ← HopfRinow.riemMetric_dist_eq] using hchart
  have hpDecode : chiL p = z := by
    change chiL (chiL.symm z) = z
    exact chiL.right_inv hzTarget
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    linarith [Real.sqrt_two_lt_three_halves]
  have hcoord : dist (chiL c) z ≤ 4 * rad := by
    rw [← hpDecode, dist_comm]
    calc
      dist (chiL p) (chiL c) ≤ Real.sqrt 2 * dist p c := hchart'
      _ ≤ Real.sqrt 2 * (2 * rad) :=
        mul_le_mul_of_nonneg_left hpc (Real.sqrt_nonneg 2)
      _ ≤ 2 * (2 * rad) :=
        mul_le_mul_of_nonneg_right hsqrt (mul_nonneg (by norm_num) hrad.le)
      _ = 4 * rad := by ring
  refine ⟨hcm, ?_, ?_⟩
  · exact hout
  · simpa only [mu, stagePoints, qstar, points, p, join, c] using hcoord

namespace BoundedGeometryNormalChartData


theorem forty_eight_mul_lt_ratio
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) {aMin R : Real} {q : NNReal}
    (hρq : 2 * (aMin * hd.mu R) < (q : Real))
    (hqRadius : 6 * (q : Real) < d.phaseRadius R) :
    48 * aMin < d.ratio := by
  have hmu : 0 < hd.mu R := hd.mu_pos R
  dsimp only [phaseRadius] at hqRadius
  nlinarith


theorem pair_lam_lt_three
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P)
    {alpha gamma : Nat}
    (hratio : 48 * aMin < d.ratio)
    (hfreq : ∃ᶠ k in Filter.atTop,
      BInter inp.decay inp.D P L.lamInf alpha gamma (L.φ k)) :
    L.lamInf gamma < 3 * L.lamInf alpha := by
  have hmu0 : 0 < inp.decay.mu 0 := inp.decay.mu_pos 0
  have h384div :
      384 * Real.exp inp.decay.C / inp.D < d.ratio := by
    calc
      384 * Real.exp inp.decay.C / inp.D =
          48 * (8 * Real.exp inp.decay.C / inp.D) := by ring
      _ < 48 * aMin := mul_lt_mul_of_pos_left
        ((div_lt_iff₀ inp.divisor_pos).2 hphys) (by norm_num)
      _ < d.ratio := hratio
  have h384 :
      384 * Real.exp inp.decay.C < d.ratio * inp.D :=
    (div_lt_iff₀ inp.divisor_pos).1 h384div
  have hright : d.ratio * inp.D * (2 * inp.decay.mu 0) ≤ inp.D := by
    calc
      d.ratio * inp.D * (2 * inp.decay.mu 0) =
          inp.D * (2 * (d.ratio * inp.decay.mu 0)) := by ring
      _ ≤ inp.D * 1 := mul_le_mul_of_nonneg_left
        (by nlinarith [d.ratio_mu0_le]) inp.divisor_pos.le
      _ = inp.D := by ring
  have hsmallMu :
      768 * Real.exp inp.decay.C * inp.decay.mu 0 < inp.D := by
    calc
      768 * Real.exp inp.decay.C * inp.decay.mu 0 =
          (384 * Real.exp inp.decay.C) * (2 * inp.decay.mu 0) := by ring
      _ < (d.ratio * inp.D) * (2 * inp.decay.mu 0) :=
        mul_lt_mul_of_pos_right h384 (mul_pos (by norm_num) hmu0)
      _ ≤ inp.D := hright
  have hlambdaSmall :
      (768 * Real.exp inp.decay.C) * inp.decay.lambda inp.D 0 < 1 := by
    rw [InjectivityRadiusDecay.lambda]
    calc
      (768 * Real.exp inp.decay.C) * (inp.decay.mu 0 / inp.D) =
          (768 * Real.exp inp.decay.C * inp.decay.mu 0) / inp.D := by ring
      _ < inp.D / inp.D := div_lt_div_of_pos_right hsmallMu inp.divisor_pos
      _ = 1 := div_self (ne_of_gt inp.divisor_pos)
  have hlambda0 : 0 < inp.decay.lambda inp.D 0 :=
    inp.decay.lambda_pos inp.divisor_pos 0
  have harg :
      inp.decay.C * (10 * inp.decay.lambda inp.D 0) < 1 := by
    calc
      inp.decay.C * (10 * inp.decay.lambda inp.D 0) =
          (10 * inp.decay.C) * inp.decay.lambda inp.D 0 := by ring
      _ < (10 * Real.exp inp.decay.C) *
          inp.decay.lambda inp.D 0 :=
        mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left
            (lt_of_lt_of_le (lt_add_one inp.decay.C)
              (Real.add_one_le_exp inp.decay.C)) (by norm_num)) hlambda0
      _ < (768 * Real.exp inp.decay.C) *
          inp.decay.lambda inp.D 0 := by
        apply mul_lt_mul_of_pos_right _ hlambda0
        exact mul_lt_mul_of_pos_right (by norm_num)
          (Real.exp_pos inp.decay.C)
      _ < 1 := hlambdaSmall
  have hargNonneg :
      0 ≤ inp.decay.C * (10 * inp.decay.lambda inp.D 0) :=
    mul_nonneg inp.decay.C_nonneg
      (mul_nonneg (by norm_num) hlambda0.le)
  have hexpBound := Real.exp_bound' hargNonneg harg.le
    (n := 2) (by norm_num)
  have hargSq :
      (inp.decay.C * (10 * inp.decay.lambda inp.D 0)) ^ 2 < 1 := by
    nlinarith [sq_nonneg
      (inp.decay.C * (10 * inp.decay.lambda inp.D 0))]
  have hexp :
      Real.exp (inp.decay.C * (10 * inp.decay.lambda inp.D 0)) < 3 := by
    norm_num [Finset.sum_range_succ, Nat.factorial] at hexpBound
    nlinarith
  have hfreq' :
      ∃ᶠ k : Nat in Filter.atTop,
        BInter inp.decay inp.D P L.lamInf gamma alpha (L.φ k) :=
    hfreq.mono fun k hk =>
      BInter.symm inp.decay inp.D P L.lamInf hk
  have hclose := L.rInf_close inp.decay P hfreq'
  have halpha0 :
      L.lamInf alpha ≤ inp.decay.lambda inp.D 0 :=
    inp.decay.lambda_antitone inp.divisor_pos (L.rInf_mem alpha).1
  have hgamma0 :
      L.lamInf gamma ≤ inp.decay.lambda inp.D 0 :=
    inp.decay.lambda_antitone inp.divisor_pos (L.rInf_mem gamma).1
  have hgap :
      L.rInf alpha - L.rInf gamma ≤
        10 * inp.decay.lambda inp.D 0 := by
    linarith
  have hpair :
      L.lamInf gamma ≤
        Real.exp (inp.decay.C * (10 * inp.decay.lambda inp.D 0)) *
          L.lamInf alpha := by
    simpa only [NetLimitData.lamInf] using
      inp.decay.lambda_exp_le inp.divisor_pos hgap
  exact hpair.trans_lt
    (mul_lt_mul_of_pos_right hexp
      (inp.decay.lambda_pos inp.divisor_pos (L.rInf alpha)))


theorem stage_radius_gt
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P)
    {gamma k : Nat}
    (hratio : 48 * aMin < d.ratio)
    (hcenter :
      inp.decay.dist (L.φ k)
          (seqCenterD inp.decay P L k gamma)
          (X.obj (L.φ k)).basepoint <
        L.rInf gamma + 1) :
    letI : TopologicalSpace (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).topology
    letI : ChartedSpace H (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).charted
    letI : IsManifold I ∞ (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).smooth
    letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    384 * L.lamInf gamma <
      (d.chart (L.φ k) (seqCenterD inp.decay P L k gamma)).radius := by
  let : TopologicalSpace (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).smooth
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  have hmu :
      inp.decay.mu (L.rInf gamma + 1) ≤
        inp.decay.mu
          (inp.decay.dist (L.φ k)
            (seqCenterD inp.decay P L k gamma)
            (X.obj (L.φ k)).basepoint) :=
    inp.decay.mu_antitone hcenter.le
  have hprod :
      48 * aMin * inp.decay.mu (L.rInf gamma + 1) <
        d.ratio *
          inp.decay.mu
            (inp.decay.dist (L.φ k)
              (seqCenterD inp.decay P L k gamma)
              (X.obj (L.φ k)).basepoint) := by
    calc
      48 * aMin * inp.decay.mu (L.rInf gamma + 1) <
          d.ratio * inp.decay.mu (L.rInf gamma + 1) :=
        mul_lt_mul_of_pos_right hratio
          (inp.decay.mu_pos (L.rInf gamma + 1))
      _ ≤ d.ratio *
          inp.decay.mu
            (inp.decay.dist (L.φ k)
              (seqCenterD inp.decay P L k gamma)
              (X.obj (L.φ k)).basepoint) :=
        mul_le_mul_of_nonneg_left hmu d.ratio_pos.le
  rw [d.radius_eq]
  nlinarith [lamInf_lt_halfMin inp.decay inp.divisor_pos hphys P L gamma]


theorem stage_rho_le
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real) (haMin : 0 < aMin)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P)
    {gamma k : Nat}
    (hratio : 48 * aMin < d.ratio)
    (hcenter :
      inp.decay.dist (L.φ k)
          (seqCenterD inp.decay P L k gamma)
          (X.obj (L.φ k)).basepoint <
        L.rInf gamma + 1) :
    letI : TopologicalSpace (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).topology
    letI : ChartedSpace H (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).charted
    letI : IsManifold I ∞ (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).smooth
    letI : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    aMin * inp.decay.mu (L.rInf gamma + 1) ≤
      (d.chart (L.φ k)
        (seqCenterD inp.decay P L k gamma)).radius / 4 := by
  let : TopologicalSpace (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).topology
  let : ChartedSpace H (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).charted
  let : IsManifold I ∞ (X.obj (L.φ k)).M :=
    (X.obj (L.φ k)).smooth
  let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
    (X.obj (L.φ k)).t2TangentBundle
  have hmu :
      inp.decay.mu (L.rInf gamma + 1) ≤
        inp.decay.mu
          (inp.decay.dist (L.φ k)
            (seqCenterD inp.decay P L k gamma)
            (X.obj (L.φ k)).basepoint) :=
    inp.decay.mu_antitone hcenter.le
  have hprod :
      4 * aMin * inp.decay.mu (L.rInf gamma + 1) <
        d.ratio *
          inp.decay.mu
            (inp.decay.dist (L.φ k)
              (seqCenterD inp.decay P L k gamma)
              (X.obj (L.φ k)).basepoint) := by
    calc
      4 * aMin * inp.decay.mu (L.rInf gamma + 1) <
          d.ratio * inp.decay.mu (L.rInf gamma + 1) := by
        apply mul_lt_mul_of_pos_right _ (inp.decay.mu_pos _)
        nlinarith
      _ ≤ d.ratio *
          inp.decay.mu
            (inp.decay.dist (L.φ k)
              (seqCenterD inp.decay P L k gamma)
              (X.obj (L.φ k)).basepoint) :=
        mul_le_mul_of_nonneg_left hmu d.ratio_pos.le
  rw [d.radius_eq]
  nlinarith

theorem target_mem
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    {alpha gamma k : Nat}
    (hratio : 48 * aMin < d.ratio)
    (hcenterAlpha :
      inp.decay.dist (L.φ k)
          (seqCenterD inp.decay P L k alpha)
          (X.obj (L.φ k)).basepoint <
        L.rInf alpha + 1)
    (hcenterGamma :
      inp.decay.dist (L.φ k)
          (seqCenterD inp.decay P L k gamma)
          (X.obj (L.φ k)).basepoint <
        L.rInf gamma + 1)
    (hfreq : ∃ᶠ n : Nat in Filter.atTop,
      BInter inp.decay inp.D P L.lamInf alpha gamma (L.φ n))
    (hinter :
      BInter inp.decay inp.D P L.lamInf alpha gamma (L.φ k))
    (w : E)
    (hw : w ∈ Metric.closedBall 0 (6 * L.lamInf gamma)) :
    let Y := X.obj (L.φ k)
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    (d.chart (L.φ k) (seqCenterD inp.decay P L k gamma)).hom w ∈
      (d.chart (L.φ k)
        (seqCenterD inp.decay P L k alpha)).hom.target := by
  let Y := X.obj (L.φ k)
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M :=
    MetricComplete.complete (I := I) Y (hcomplete.complete (L.φ k))
  let : ConnectedSpace Y.M := hconn (L.φ k)
  let : MetricSpace Y.M := (P (L.φ k)).ms
  let cAlpha := seqCenterD inp.decay P L k alpha
  let cGamma := seqCenterD inp.decay P L k gamma
  let chiAlpha := d.chart (L.φ k) cAlpha
  let chiGamma := d.chart (L.φ k) cGamma
  let y := chiGamma.hom w
  have hradAlpha :
      384 * L.lamInf alpha < chiAlpha.radius := by
    simpa only [chiAlpha, cAlpha, Y] using
      d.stage_radius_gt inp aMin hphys P L hratio hcenterAlpha
  have hradGamma :
      384 * L.lamInf gamma < chiGamma.radius := by
    simpa only [chiGamma, cGamma, Y] using
      d.stage_radius_gt inp aMin hphys P L hratio hcenterGamma
  have hlamGamma : 0 < L.lamInf gamma :=
    inp.decay.lambda_pos inp.divisor_pos (L.rInf gamma)
  have hwNorm : ‖w‖ ≤ 6 * L.lamInf gamma := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw
  have hwBall : w ∈ Metric.ball 0 chiGamma.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hwNorm.trans_lt (by nlinarith)
  have hseg :
      segment Real 0 w ⊆ Metric.ball 0 chiGamma.radius :=
    (convex_ball (0 : E) chiGamma.radius).segment_subset
      (Metric.mem_ball_self chiGamma.radius_pos) hwBall
  have hchart :
      (letI : MetricSpace Y.M := (P (L.φ k)).ms
       dist (chiGamma.hom 0) (chiGamma.hom w)) ≤
        Real.sqrt 2 * dist 0 w := by
    exact NormalBallChart.MetricEquivOn.hom_dist_le
      Y (P (L.φ k)) chiGamma
        (by simpa only [chiGamma, cGamma, Y] using
          d.metric_equiv (L.φ k) cGamma)
        chiGamma.ball_subset hseg
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    linarith [Real.sqrt_two_lt_three_halves]
  have hgammaTarget :
      (letI : MetricSpace Y.M := (P (L.φ k)).ms
       dist cGamma y) ≤ 12 * L.lamInf gamma := by
    calc
      (letI : MetricSpace Y.M := (P (L.φ k)).ms
       dist cGamma y) =
          dist (chiGamma.hom 0) (chiGamma.hom w) := by
            rw [chiGamma.map_zero]
      _ ≤ Real.sqrt 2 * dist 0 w := hchart
      _ = Real.sqrt 2 * ‖w‖ := by rw [dist_zero_left]
      _ ≤ Real.sqrt 2 * (6 * L.lamInf gamma) :=
        mul_le_mul_of_nonneg_left hwNorm (Real.sqrt_nonneg 2)
      _ ≤ 2 * (6 * L.lamInf gamma) :=
        mul_le_mul_of_nonneg_right hsqrt
          (mul_nonneg (by norm_num) hlamGamma.le)
      _ = 12 * L.lamInf gamma := by ring
  have hcenterDist :
      (letI : MetricSpace Y.M := (P (L.φ k)).ms
       dist cAlpha cGamma) <
        5 * L.lamInf alpha + 5 * L.lamInf gamma := by
    obtain ⟨x, z, hx, hz, hmeet⟩ := hinter
    have hxc : x = cAlpha := by
      dsimp only [cAlpha]
      unfold seqCenterD
      rw [hx]
      simp only [Option.getD_some]
    have hzc : z = cGamma := by
      dsimp only [cGamma]
      unfold seqCenterD
      rw [hz]
      simp only [Option.getD_some]
    rw [hxc, hzc] at hmeet
    obtain ⟨v, hvAlpha, hvGamma⟩ :=
      Set.not_disjoint_iff.mp hmeet
    rw [Metric.mem_ball] at hvAlpha hvGamma
    have htri := dist_triangle cAlpha v cGamma
    rw [dist_comm v cAlpha] at hvAlpha
    linarith
  have hpair :
      L.lamInf gamma < 3 * L.lamInf alpha :=
    d.pair_lam_lt_three inp aMin hphys P L hratio hfreq
  have hproper :
      (letI : MetricSpace Y.M := (P (L.φ k)).ms
       dist cAlpha y) < 56 * L.lamInf alpha := by
    have htri :
        (letI : MetricSpace Y.M := (P (L.φ k)).ms
         dist cAlpha y) ≤ dist cAlpha cGamma + dist cGamma y :=
      dist_triangle _ _ _
    nlinarith
  have hdist :
      inp.decay.dist (L.φ k) cAlpha y < chiAlpha.radius := by
    rw [← ProperMetricOn.dist_eq inp.decay inp.realizes P
      (L.φ k) cAlpha y]
    exact hproper.trans (by nlinarith)
  have hed : riemannianEDist I cAlpha y =
      ENNReal.ofReal (inp.decay.dist (L.φ k) cAlpha y) := by
    have hrealize := inp.realizes.edist_eq (L.φ k) cAlpha y
    change riemannianEDist I cAlpha y = _ at hrealize
    exact hrealize
  have hedRad : riemannianEDist I cAlpha y <
      ENNReal.ofReal chiAlpha.radius := by
    rw [hed]
    exact (ENNReal.ofReal_lt_ofReal_iff chiAlpha.radius_pos).2 hdist
  have hread := d.toNormalChartData.mem_image_and_norm_inv_eq_riemannian_distance
    (L.φ k) (hcomplete.complete (L.φ k)) (hconn (L.φ k))
      cAlpha y hedRad
  rcases hread.1 with ⟨v, hv, hvy⟩
  change y ∈ chiAlpha.hom.target
  rw [← hvy]
  exact chiAlpha.hom.map_source (chiAlpha.ball_subset hv)

theorem weight_trans_mem
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P)
    {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (k : Nat)
    (alpha : LiveSlot L inp.pack r) (z : E)
    (hinner : NormalChartFamily.hom d.chart (L.φ (phi k))
        (seqCenterD inp.decay P L (phi k) (alpha.1 : Nat)) z ∈
      ⋃ gamma : Fin (inp.pack.A r),
        L.innerBall inp.decay inp.D P inp.pack r (phi k) gamma)
    (target : InterSlot L inp.pack r alpha)
    (hweight : stageWeightSub inp P L hr phi hphi alpha k z target.1.1
      (chart := d.chart) ≠ 0)
    (hradius : aMin * inp.decay.mu
        (L.rInf (target.1.1 : Nat) + 1) ≤
      NormalChartFamily.radius d.chart (L.φ (phi k))
        (seqCenterD inp.decay P L (phi k) (target.1.1 : Nat)) / 4) :
    NormalChartFamily.transition d.chart (L.φ (phi k))
        (seqCenterD inp.decay P L (phi k) (alpha.1 : Nat))
        (seqCenterD inp.decay P L (phi k) (target.1.1 : Nat)) z ∈
      Metric.closedBall 0 (6 * L.lamInf (target.1.1 : Nat)) := by
  classical
  let Y := X.obj (L.φ (phi k))
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun y : Y.M ↦ TangentSpace I y) :=
    Y.riemBundle (I := I)
  let : (y : Y.M) → InnerProductSpace Real (TangentSpace I y) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Y.M ↦ TangentSpace I y) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M :=
    MetricComplete.complete (I := I) Y (hcomplete.complete (L.φ (phi k)))
  let x :=
    NormalChartFamily.hom d.chart (L.φ (phi k))
      (seqCenterD inp.decay P L (phi k) (alpha.1 : Nat)) z
  let c := seqCenterD inp.decay P L (phi k) (target.1.1 : Nat)
  let i0 := baseIndex inp.decay inp.realizes inp.pack hr
  let s : Set Y.M := ⋃ gamma : Fin (inp.pack.A r),
    L.innerBall inp.decay inp.D P inp.pack r (phi k) gamma
  have hweights := seqWeights_weightDataOn (I := I) inp.decay inp.divisor_pos P L
    inp.pack r (phi k) i0 (s := s) Set.Subset.rfl
  have hxHat :
      x ∈ L.hatBall inp.decay inp.D P inp.pack r (phi k) target.1.1 := by
    apply hweights.active_mem x
    · simpa only [x, s] using hinner
    · rw [show x =
          (d.chart (L.φ (phi k))
            (seqCenterD inp.decay P L (phi k) (alpha.1 : Nat))).hom z by
        with_unfolding_all rfl]
      simpa only [i0] using
        (show
          (let Y := X.obj (L.φ (phi k))
           letI : TopologicalSpace Y.M := Y.topology
           letI : ChartedSpace H Y.M := Y.charted
           letI : IsManifold I ∞ Y.M := Y.smooth
           letI : T2Space Y.M := Y.t2
           letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
           let i0 := baseIndex inp.decay inp.realizes inp.pack hr
           rawWeights
             (cutRaw
               (seqAtom inp.decay inp.divisor_pos P L inp.pack r (phi k) i0)
               (seqAtom inp.decay inp.divisor_pos P L inp.pack r (phi k)) i0)
             ((d.chart (L.φ (phi k))
               (seqCenterD inp.decay P L (phi k) (alpha.1 : Nat))).hom z)
             target.1.1 ≠ 0) by
          simpa only using congrArg (fun value => value ≠ 0)
            (stageWeightSub_eq (I := I) inp P L hr phi hphi alpha k z
              target.1.1 (chart := d.chart)) ▸ hweight)
  have hproper :
      (letI : MetricSpace Y.M := (P (L.φ (phi k))).ms
       dist x c) < 4 * L.lamInf (target.1.1 : Nat) := by
    have hhat := hat_dist_centerD inp.decay P L inp.pack r hxHat
    simpa only [c, Y] using hhat
  have hdist : inp.decay.dist (L.φ (phi k)) c x <
      4 * L.lamInf (target.1.1 : Nat) := by
    rw [← ProperMetricOn.dist_eq inp.decay inp.realizes P (L.φ (phi k)) c x]
    simpa only [dist_comm] using hproper
  have hhalf : 4 * L.lamInf (target.1.1 : Nat) <
      (aMin * inp.decay.mu (L.rInf (target.1.1 : Nat) + 1)) / 2 :=
    lamInf_lt_halfMin inp.decay inp.divisor_pos hphys P L (target.1.1 : Nat)
  have haMin : 0 < aMin := by
    have hprod : 0 < aMin * inp.D :=
      (mul_pos (by norm_num) (Real.exp_pos inp.decay.C)).trans hphys
    nlinarith [inp.divisor_pos]
  have hrho : 0 <
      aMin * inp.decay.mu (L.rInf (target.1.1 : Nat) + 1) :=
    mul_pos haMin (inp.decay.mu_pos _)
  have hdistRad : inp.decay.dist (L.φ (phi k)) c x <
      (d.chart (L.φ (phi k)) c).radius := by
    calc
      inp.decay.dist (L.φ (phi k)) c x <
          4 * L.lamInf (target.1.1 : Nat) := hdist
      _ < (aMin * inp.decay.mu
          (L.rInf (target.1.1 : Nat) + 1)) / 2 := hhalf
      _ < (d.chart (L.φ (phi k)) c).radius := by
        dsimp only [NormalChartFamily.radius, Y, c] at hradius ⊢
        nlinarith
  have hed : riemannianEDist I c x =
      ENNReal.ofReal (inp.decay.dist (L.φ (phi k)) c x) := by
    have hrealize := inp.realizes.edist_eq (L.φ (phi k)) c x
    change riemannianEDist I c x = _ at hrealize
    exact hrealize
  have hedRad : riemannianEDist I c x <
      ENNReal.ofReal (d.chart (L.φ (phi k)) c).radius := by
    rw [hed]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (d.chart (L.φ (phi k)) c).radius_pos).2 hdistRad
  have hread := d.toNormalChartData.mem_image_and_norm_inv_eq_riemannian_distance
    (L.φ (phi k)) (hcomplete.complete (L.φ (phi k)))
    (hconn (L.φ (phi k)))
    c x hedRad
  have hnorm : ‖(d.chart (L.φ (phi k)) c).inv x‖ <
      4 * L.lamInf (target.1.1 : Nat) := by
    rw [hread.2, hed,
      ENNReal.toReal_ofReal (inp.realizes.dist_nonneg (L.φ (phi k)) c x)]
    exact hdist
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖(d.chart (L.φ (phi k)) c).inv x‖ ≤
    6 * L.lamInf (target.1.1 : Nat)
  calc
    ‖(d.chart (L.φ (phi k)) c).inv x‖ ≤
        4 * L.lamInf (target.1.1 : Nat) := hnorm.le
    _ ≤ 6 * L.lamInf (target.1.1 : Nat) := by
      have hlam := inp.decay.lambda_pos inp.divisor_pos
        (L.rInf (target.1.1 : Nat))
      dsimp only [NetLimitData.lamInf]
      nlinarith

theorem points_target_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real) (haMin : 0 < aMin)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
      U C0 C1 aInf Jinf Jbarinf)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L inp.pack r → NNReal)
    (δ : LiveSlot L inp.pack r → Real)
    (hqdata : ∀ gamma : LiveSlot L inp.pack r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rho ∧
        2 * rho < (q gamma : Real) ∧
        6 * (q gamma : Real) < d.phaseRadius Rgamma ∧
        3 * d.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
          (2 / 3 : Real) * (q gamma : Real) ∧
        PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) <
          ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊⁻¹ ∧
        ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))‖₊ *
            (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊⁻¹ -
              PhaseFlow.phaseErr (d.phaseK (2 * q gamma)))⁻¹ *
            PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) < 1 / 24) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
      ∀ (alpha : LiveSlot L inp.pack r) (z : E), z ∈ U alpha →
        ∀ gamma : Fin (inp.pack.A r),
          stageWeightSub inp P L hr phi hphi alpha k z gamma
              (chart := d.chart) ≠ 0 →
            let Lphi := L.subseq hphi
            let Yk := X.obj (Lphi.φ k)
            let Yl := X.obj (Lphi.φ l)
            letI : TopologicalSpace Yk.M := Yk.topology
            letI : ChartedSpace H Yk.M := Yk.charted
            letI : IsManifold I ∞ Yk.M := Yk.smooth
            letI : T2Space Yk.M := Yk.t2
            letI : T2Space (TangentBundle I Yk.M) :=
              Yk.t2TangentBundle
            letI : TopologicalSpace Yl.M := Yl.topology
            letI : ChartedSpace H Yl.M := Yl.charted
            letI : IsManifold I ∞ Yl.M := Yl.smooth
            letI : T2Space Yl.M := Yl.t2
            letI : T2Space (TangentBundle I Yl.M) :=
              Yl.t2TangentBundle
            (d.chart (Lphi.φ l)
                (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))).hom
                (stagePointsSub inp P L phi hphi alpha k l z gamma
                  (chart := d.chart)) =
              stageTarget inp P Lphi r k l
                ((d.chart (Lphi.φ k)
                  (seqCenterD inp.decay P Lphi k
                    (alpha.1 : Nat))).hom z)
                gamma (chart := d.chart) ∧
            (d.chart (Lphi.φ l)
                (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))).inv
                (stageTarget inp P Lphi r k l
                  ((d.chart (Lphi.φ k)
                    (seqCenterD inp.decay P Lphi k
                      (alpha.1 : Nat))).hom z)
                  gamma (chart := d.chart)) =
              stagePointsSub inp P L phi hphi alpha k l z gamma
                (chart := d.chart) := by
  classical
  let Lphi := L.subseq hphi
  let (alpha : LiveSlot L inp.pack r) :
      Finite (InterSlot L inp.pack r alpha) :=
    Finite.of_injective
      (fun target : InterSlot L inp.pack r alpha => target.1.1)
      (by
        intro a b hab
        apply Subtype.ext
        apply Subtype.ext
        exact hab)
  have hcenters :
      ∀ᶠ k in Filter.atTop, ∀ beta : LiveSlot L inp.pack r,
        inp.decay.dist (Lphi.φ k)
            (seqCenterD inp.decay P Lphi k (beta.1 : Nat))
            (X.obj (Lphi.φ k)).basepoint <
          L.rInf (beta.1 : Nat) + 1 := by
    have ht := liveCenters_rInf inp.decay P inp.realizes
      Lphi inp.pack r
    filter_upwards [ht] with k hk
    intro beta
    let betaPhi : LiveSlot Lphi inp.pack r :=
      ⟨beta.1, by
        simpa only [Lphi, NetLimitData.subseq] using beta.2⟩
    simpa only [betaPhi, Lphi, NetLimitData.subseq,
      Function.comp_apply] using hk betaPhi
  have hlamInf : Lphi.lamInf = L.lamInf := by
    simpa only [Lphi] using
      (NetLimitData.subseq_lamInf (L := L) hphi)
  have hslots : ∀ᶠ k in Filter.atTop,
      ∀ (alpha : LiveSlot L inp.pack r)
        (gamma : Fin (inp.pack.A r)),
        BInter inp.decay inp.D P Lphi.lamInf
            (alpha.1 : Nat) (gamma : Nat) (Lphi.φ k) →
          ∃ target : InterSlot L inp.pack r alpha,
            target.1.1 = gamma :=
    Filter.eventually_all.mpr fun alpha =>
      Filter.eventually_all.mpr fun gamma => by
        rcases hstable (alpha.1 : Nat) (gamma : Nat) with
          hinter | hdisjoint
        · have hstatus := hphi.tendsto_atTop.eventually
            (L.alive_eventually (gamma : Nat))
          filter_upwards [hstatus] with k hstatusK
          intro hcurrent
          rw [hlamInf] at hcurrent
          exact inter_slot_of_binter inp.decay P L inp.pack r alpha
            hstatusK (by
              simpa only [Lphi, NetLimitData.subseq_phi,
                Function.comp_apply] using hcurrent) hinter
        · have hdisjointPhi :=
            hphi.tendsto_atTop.eventually hdisjoint
          filter_upwards [hdisjointPhi] with k hdisjointK
          intro hcurrent
          rw [hlamInf] at hcurrent
          exact (hdisjointK (by
            simpa only [Lphi, NetLimitData.subseq_phi,
              Function.comp_apply] using hcurrent)).elim
  have hinters : ∀ᶠ k in Filter.atTop,
      ∀ (alpha : LiveSlot L inp.pack r)
        (target : InterSlot L inp.pack r alpha),
        BInter inp.decay inp.D P Lphi.lamInf
          (alpha.1 : Nat) (target.1.1 : Nat) (Lphi.φ k) :=
    Filter.eventually_all.mpr fun alpha =>
      Filter.eventually_all.mpr fun target => by
        have ht := hphi.tendsto_atTop.eventually target.2
        exact ht.mono fun k hk => by
          rw [hlamInf]
          simpa only [Lphi, NetLimitData.subseq_phi,
            Function.comp_apply] using hk
  have hall := hcenters.and (hslots.and hinters)
  rw [Filter.eventually_atTop] at hall
  rcases hall with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro k hk l hl
  rcases hN k hk with
    ⟨hcentersK, hslotsK, _hintersK⟩
  rcases hN l hl with
    ⟨hcentersL, _hslotsL, hintersL⟩
  intro alpha z hz gamma hweight
  let Yk := X.obj (Lphi.φ k)
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : T2Space Yl.M := Yl.t2
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let xOrig := NormalChartFamily.hom d.chart (L.φ (phi k))
    (seqCenterD inp.decay P L (phi k) (alpha.1 : Nat)) z
  let i0 := baseIndex inp.decay inp.realizes inp.pack hr
  let sOrig : Set (X.obj (L.φ (phi k))).M :=
    ⋃ gamma : Fin (inp.pack.A r),
      L.innerBall inp.decay inp.D P inp.pack r (phi k) gamma
  have hgeom := hdata.geom_on inp P L r hr d.chart
    U C0 C1 aInf Jinf Jbarinf k alpha
  have hxGeom := hgeom.2 hz
  have hweightRaw := hweight
  rw [stageWeightSub_eq (chart := d.chart)] at hweightRaw
  have hweights := seqWeights_weightDataOn (I := I) inp.decay inp.divisor_pos P L
    inp.pack r (phi k) i0 (s := sOrig) Set.Subset.rfl
  have hhatGammaOrig :
      xOrig ∈ L.hatBall inp.decay inp.D P inp.pack r (phi k) gamma := by
    apply hweights.active_mem xOrig
    · simpa only [sOrig, xOrig] using hxGeom.2
    · simpa only [xOrig, i0] using hweightRaw
  have hcurrentOrig :=
    L.binter_of_mem_hat inp.decay inp.divisor_pos P inp.pack r (phi k)
      hxGeom.1 hhatGammaOrig
  have hcurrent : BInter inp.decay inp.D P Lphi.lamInf
      (alpha.1 : Nat) (gamma : Nat) (Lphi.φ k) := by
    rw [hlamInf]
    simpa only [Lphi, NetLimitData.subseq_phi, Function.comp_apply] using
      hcurrentOrig
  obtain ⟨target, htarget⟩ :=
    hslotsK alpha gamma hcurrent
  subst gamma
  rcases hqdata alpha with
    ⟨_hq, _hδ, _hrho, hrhoQ, hqWide, _hqAcc, _herr, _hinvErr⟩
  have hratio : 48 * aMin < d.ratio :=
    d.forty_eight_mul_lt_ratio hrhoQ hqWide
  have hradiusPhi :=
    d.stage_rho_le inp aMin haMin P Lphi hratio
      (hcentersK target.1)
  have hradius :
      aMin * inp.decay.mu
          (L.rInf (target.1.1 : Nat) + 1) ≤
        NormalChartFamily.radius d.chart (L.φ (phi k))
          (seqCenterD inp.decay P L (phi k) (target.1.1 : Nat)) / 4 := by
    with_unfolding_all exact hradiusPhi
  have hsmall :=
    d.weight_trans_mem inp aMin hphys P L hr phi hphi
      hcomplete hconn k alpha z hxGeom.2 target hweight hradius
  let w :=
    (d.chart (Lphi.φ k)
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).transition
      (d.chart (Lphi.φ k)
        (seqCenterD inp.decay P Lphi k
          (target.1.1 : Nat))) z
  have hsmallW :
      w ∈ Metric.closedBall 0
        (6 * Lphi.lamInf (target.1.1 : Nat)) := by
    have hwEq : w = NormalChartFamily.transition d.chart (L.φ (phi k))
        (seqCenterD inp.decay P L (phi k) (alpha.1 : Nat))
        (seqCenterD inp.decay P L (phi k) (target.1.1 : Nat)) z := by
      with_unfolding_all rfl
    rw [hwEq, hlamInf]
    exact hsmall
  have hsmallSub :
      (d.chart (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).transition
        (d.chart (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (target.1.1 : Nat))) z ∈
        Metric.closedBall 0 (6 * L.lamInf (target.1.1 : Nat)) := by
    simpa only [w, hlamInf] using hsmallW
  have hfreqPhi : ∃ᶠ n : Nat in Filter.atTop,
      BInter inp.decay inp.D P Lphi.lamInf
        (alpha.1 : Nat) (target.1.1 : Nat) (Lphi.φ n) :=
    (hinters.mono fun n hn => hn alpha target).frequently
  have htargetMem :=
    d.target_mem inp aMin hphys P Lphi hcomplete hconn hratio
      (hcentersL alpha) (hcentersL target.1)
      hfreqPhi (hintersL alpha target) w hsmallW
  have hsrc :
      stageTarget inp P Lphi r k l
          ((d.chart (Lphi.φ k)
            (seqCenterD inp.decay P Lphi k
              (alpha.1 : Nat))).hom z)
          target.1.1 (chart := d.chart) ∈
        (d.chart (Lphi.φ l)
          (seqCenterD inp.decay P Lphi l
            (alpha.1 : Nat))).hom.target := by
    simpa only [stageTarget, w,
      Geometry.Riemannian.NormalCoordinates.NormalBallChart.transition,
      Geometry.Riemannian.NormalCoordinates.NormalBallChart.inv] using
        htargetMem
  have hraw :=
    stagePointsSub_eq_of_transition_mem_closedBall inp P L phi hphi alpha target k l z
      (chart := d.chart) hsmallSub
  constructor
  · rw [hraw]
    exact stageTarget_local (I := I) inp P Lphi r k l
      alpha.1 target.1.1 z (chart := d.chart) hsrc
  · rw [hraw]
    exact stageTarget_chart (I := I) inp P Lphi r k l
      alpha.1 target.1.1 z (chart := d.chart)

theorem actual_cm_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real) (haMin : 0 < aMin)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P)
    {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
      U C0 C1 aInf Jinf Jbarinf)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L inp.pack r → NNReal)
    (δ : LiveSlot L inp.pack r → Real)
    (hqdata : ∀ gamma : LiveSlot L inp.pack r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rho ∧
        2 * rho < (q gamma : Real) ∧
        6 * (q gamma : Real) < d.phaseRadius Rgamma ∧
        3 * d.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
          (2 / 3 : Real) * (q gamma : Real) ∧
        PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) <
          ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊⁻¹ ∧
        ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊ *
            (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊⁻¹ -
              PhaseFlow.phaseErr (d.phaseK (2 * q gamma)))⁻¹ *
            PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) < 1 / 24)
    (hbranch : ∀ᶠ n in Filter.atTop,
      ∀ gamma : LiveSlot L inp.pack r,
        let Rgamma := L.rInf (gamma.1 : Nat) + 1
        let rho := aMin * inp.decay.mu Rgamma
        let x0 := seqCenterD inp.decay P (L.subseq hphi) n
          (gamma.1 : Nat)
        letI : TopologicalSpace (X.obj ((L.subseq hphi).φ n)).M :=
          (X.obj ((L.subseq hphi).φ n)).topology
        letI : ChartedSpace H (X.obj ((L.subseq hphi).φ n)).M :=
          (X.obj ((L.subseq hphi).φ n)).charted
        letI : IsManifold I ∞ (X.obj ((L.subseq hphi).φ n)).M :=
          (X.obj ((L.subseq hphi).φ n)).smooth
        letI : T2Space
            (TangentBundle I (X.obj ((L.subseq hphi).φ n)).M) :=
          (X.obj ((L.subseq hphi).φ n)).t2TangentBundle
        ∃ e : OpenPartialHomeomorph (E × E) (E × E),
          IsNormalDiag (I := I) (X.obj ((L.subseq hphi).φ n))
              (hcomplete.complete ((L.subseq hphi).φ n))
              (hconn ((L.subseq hphi).φ n))
              x0 (q gamma) (δ gamma) e
              (c := d.chart ((L.subseq hphi).φ n) x0) ∧
            NormalDiagFence (I := I) (X.obj ((L.subseq hphi).φ n))
              x0 (q gamma) e
                (c := d.chart ((L.subseq hphi).φ n) x0) ∧
            ApproximatesLinearOn
              (e.symm : E × E → E × E)
              ((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))
              e.target
              (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                  (E × E) →L[Real] (E × E))‖₊ *
                (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                    (E × E) →L[Real] (E × E))‖₊⁻¹ -
                  PhaseFlow.phaseErr (d.phaseK (2 * q gamma)))⁻¹ *
                PhaseFlow.phaseErr (d.phaseK (2 * q gamma))) ∧
            rho ≤ (d.chart ((L.subseq hphi).φ n) x0).radius / 4)
    (alpha : LiveSlot L inp.pack r)
    (eps : Real) (heps : 0 < eps) :
    ∃ rad : Real, 0 < rad ∧ rad < eps ∧
      ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
        let Lphi := L.subseq hphi
        let Yl := X.obj (Lphi.φ l)
        letI : TopologicalSpace Yl.M := Yl.topology
        letI : ChartedSpace H Yl.M := Yl.charted
        letI : IsManifold I ∞ Yl.M := Yl.smooth
        letI : IsManifold I 1 Yl.M := IsManifold.of_le
          (I := I) (M := Yl.M) (n := ∞) (by decide)
        letI : SigmaCompactSpace Yl.M := Yl.sigmaCompact
        letI : T2Space Yl.M := Yl.t2
        letI : ConnectedSpace Yl.M := hconn (Lphi.φ l)
        letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
        letI : TopologicalSpace.MetrizableSpace Yl.M :=
          Manifold.metrizableSpace I Yl.M
        letI : T3Space Yl.M := inferInstance
        letI : RiemannianBundle (fun y : Yl.M ↦ TangentSpace I y) :=
          Yl.riemBundle (I := I)
        letI : (y : Yl.M) → InnerProductSpace Real (TangentSpace I y) :=
          Yl.riemInner (I := I)
        letI : IsContinuousRiemannianBundle E
            (fun y : Yl.M ↦ TangentSpace I y) := Yl.riemBundle_cont (I := I)
        letI : EMetricSpace Yl.M := Yl.emetricSpace (I := I)
        letI : CompleteSpace Yl.M :=
          MetricComplete.complete (I := I) Yl
            (hcomplete.complete (Lphi.φ l))
        letI : MetricSpace Yl.M :=
          HopfRinow.riemMetricSpace (I := I) (M := Yl.M)
        let x0 := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
        let chiL := d.chart (Lphi.φ l) x0
        let mu := stageWeightSub inp P L hr phi hphi alpha k
          (chart := d.chart)
        let stagePoints := fun w gamma =>
          chiL.hom (stagePointsSub inp P L phi hphi alpha k l w gamma
            (chart := d.chart))
        let qstar := chiL.hom
        let join := minJoin (I := I) Yl.metric (normal_enorm (I := I) Yl)
        let p := qstar z
        let points := centerAverage.activeFill mu stagePoints qstar z
        ∃ hcm : CenterOfMassConditions (I := I) Yl.metric (mu z) points join p rad,
          HasLiveChartCenterSolution (I := I) d P L inp.pack r (phi l) hcomplete hconn
            q δ alpha (mu z) points join p rad hcm ∧
          dist
              (chiL.inv (centerOfMass (I := I) Yl.metric (mu z)
                points join p rad hcm))
              z ≤ 4 * rad := by
  classical
  let Lphi := L.subseq hphi
  let rhoBase := aMin * inp.decay.mu (L.rInf (alpha.1 : Nat) + 1)
  let gap := rhoBase / 2 - 4 * L.lamInf (alpha.1 : Nat)
  have hgap : 0 < gap := by
    dsimp only [gap, rhoBase]
    linarith [lamInf_lt_halfMin inp.decay inp.divisor_pos hphys P L
      (alpha.1 : Nat)]
  let rad := min (gap / 12) (eps / 2)
  have hrad : 0 < rad := by
    dsimp only [rad]
    exact lt_min (div_pos hgap (by norm_num)) (div_pos heps (by norm_num))
  have hradEps : rad < eps := by
    have hle : rad ≤ eps / 2 := min_le_right _ _
    linarith
  have hcageReal : 4 * L.lamInf (alpha.1 : Nat) + 6 * rad <
      rhoBase / 2 := by
    have hradGap : rad ≤ gap / 12 := min_le_left _ _
    dsimp only [gap] at hradGap
    nlinarith
  have hcage : ENNReal.ofReal
        (4 * L.lamInf (alpha.1 : Nat) + 6 * rad) <
      ENNReal.ofReal (rhoBase / 2) := by
    exact (ENNReal.ofReal_lt_ofReal_iff
      (div_pos (mul_pos haMin (inp.decay.mu_pos _)) (by norm_num))).2
        hcageReal
  have hweightEv := hdata.weightSub_ev inp P L hr phi hphi d.chart
    U C0 C1 aInf Jinf Jbarinf
  rw [Filter.eventually_atTop] at hweightEv
  rcases hweightEv with ⟨Nw, hweight⟩
  obtain ⟨Np, hpts⟩ := d.points_dist_tail inp P L hr phi hphi U C0 C1
    aInf Jinf Jbarinf hdata alpha rad hrad
  have hbranchPhi := hbranch
  rw [Filter.eventually_atTop] at hbranchPhi
  rcases hbranchPhi with ⟨Nb, hbranchPhi⟩
  obtain ⟨_hU, _hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf alpha
  have hC0U : C0 alpha ⊆ U alpha :=
    hC01.trans (interior_subset.trans hC1U)
  refine ⟨rad, hrad, hradEps, max Nw (max Np Nb), ?_⟩
  intro k hk l hl z hz
  have hkW : Nw ≤ k := by omega
  have hkP : Np ≤ k := by omega
  have hlP : Np ≤ l := by omega
  have hlB : Nb ≤ l := by omega
  let Yl := X.obj (L.φ (phi l))
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : IsManifold I 1 Yl.M := IsManifold.of_le
    (I := I) (M := Yl.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Yl.M := Yl.sigmaCompact
  let : T2Space Yl.M := Yl.t2
  let : ConnectedSpace Yl.M := hconn (L.φ (phi l))
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Yl.M :=
    Manifold.metrizableSpace I Yl.M
  let : T3Space Yl.M := inferInstance
  let : RiemannianBundle (fun y : Yl.M ↦ TangentSpace I y) :=
    Yl.riemBundle (I := I)
  let : (y : Yl.M) → InnerProductSpace Real (TangentSpace I y) :=
    Yl.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Yl.M ↦ TangentSpace I y) := Yl.riemBundle_cont (I := I)
  let : EMetricSpace Yl.M := Yl.emetricSpace (I := I)
  let : CompleteSpace Yl.M :=
    MetricComplete.complete (I := I) Yl (hcomplete.complete (L.φ (phi l)))
  let : MetricSpace Yl.M :=
    HopfRinow.riemMetricSpace (I := I) (M := Yl.M)
  let x0 := seqCenterD inp.decay P L (phi l) (alpha.1 : Nat)
  let chiL := d.chart (L.φ (phi l)) x0
  let mu := stageWeightSub inp P L hr phi hphi alpha k (chart := d.chart)
  let stagePoints := fun w gamma =>
    chiL.hom (stagePointsSub inp P L phi hphi alpha k l w gamma
      (chart := d.chart))
  let qstar := chiL.hom
  let join := minJoin (I := I) Yl.metric (normal_enorm (I := I) Yl)
  let p := qstar z
  let points := centerAverage.activeFill mu stagePoints qstar z
  have hmu := hweight k hkW alpha
  have hzU : z ∈ U alpha := hC0U hz
  have hactive : ∀ gamma, mu z gamma ≠ 0 →
      dist p (stagePoints z gamma) < rad := by
    intro gamma _hne
    have hclose := hpts k hkP l hlP z hz gamma
    have hproper :
        (letI : MetricSpace Yl.M := (P (L.φ (phi l))).ms
         dist p (stagePoints z gamma)) < rad := by
      with_unfolding_all exact hclose
    have hhd : inp.decay.dist (L.φ (phi l)) p (stagePoints z gamma) < rad := by
      rw [← ProperMetricOn.dist_eq inp.decay inp.realizes P (L.φ (phi l))
        p (stagePoints z gamma)]
      exact hproper
    have hed : riemannianEDist I p (stagePoints z gamma) =
        ENNReal.ofReal (inp.decay.dist (L.φ (phi l)) p
          (stagePoints z gamma)) := by
      have hrealize := inp.realizes.edist_eq (L.φ (phi l))
        p (stagePoints z gamma)
      change riemannianEDist I p (stagePoints z gamma) = _ at hrealize
      exact hrealize
    rw [HopfRinow.riemMetric_dist_eq, hed,
      ENNReal.toReal_ofReal (inp.realizes.dist_nonneg
        (L.φ (phi l)) p (stagePoints z gamma))]
    exact hhd
  have hptsFilled : ∀ gamma, dist p (points gamma) < rad := by
    simpa only [points, p] using
      centerAverage.activeFill_close
        (g := Yl.metric) (μ := mu) (points := stagePoints) (qstar := qstar)
        (x := z) hrad hactive
  have hpHat : p ∈
      L.hatBall inp.decay inp.D P inp.pack r (phi l) alpha.1 := by
    have hpGeom :=
      ((hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf
        l alpha).2 hzU).1
    have hpEq : p = NormalChartFamily.hom d.chart (L.φ (phi l))
        (seqCenterD inp.decay P L (phi l) (alpha.1 : Nat)) z := by
      with_unfolding_all rfl
    rw [hpEq]
    exact hpGeom
  have hproperCenter :
      (letI : MetricSpace Yl.M := (P (L.φ (phi l))).ms
       dist p x0) < 4 * L.lamInf (alpha.1 : Nat) := by
    have hhat := hat_dist_centerD inp.decay P L inp.pack r hpHat
    simpa only [x0] using hhat
  have hhdCenter : inp.decay.dist (L.φ (phi l)) p x0 <
      4 * L.lamInf (alpha.1 : Nat) := by
    rw [← ProperMetricOn.dist_eq inp.decay inp.realizes P (L.φ (phi l)) p x0]
    exact hproperCenter
  have hedCenter : riemannianEDist I p x0 =
      ENNReal.ofReal (inp.decay.dist (L.φ (phi l)) p x0) := by
    have hrealize := inp.realizes.edist_eq (L.φ (phi l)) p x0
    change riemannianEDist I p x0 = _ at hrealize
    exact hrealize
  have hpq : dist x0 p ≤ 4 * L.lamInf (alpha.1 : Nat) := by
    rw [dist_comm, HopfRinow.riemMetric_dist_eq, hedCenter,
      ENNReal.toReal_ofReal (inp.realizes.dist_nonneg (L.φ (phi l)) p x0)]
    exact hhdCenter.le
  have hfull := hbranchPhi l hlB alpha
  rcases hfull with ⟨e, he, hf, happrox, hρInner⟩
  rcases hqdata alpha with
    ⟨hq, _hδ, hρ, hρq, _hqWide, hqAcc, _herr, hinvErr⟩
  have hρInner' : rhoBase ≤ chiL.radius / 4 := by
    with_unfolding_all exact hρInner
  have hstrict : StrictDistanceConvexity (I := I) Yl.metric points join p rad := by
    simpa only [Yl, x0, rhoBase, points, join, Lphi, NetLimitData.subseq,
      Function.comp_apply, seqCenterD_subseq] using
      d.strict_distance_convexity (L.φ (phi l))
        (hcomplete.complete (L.φ (phi l)))
        (hconn (L.φ (phi l)))
        (seqCenterD inp.decay P L (phi l) (alpha.1 : Nat))
        hq he hf happrox hinvErr hqAcc points p rad
        (4 * L.lamInf (alpha.1 : Nat)) hρInner hρ hρq hrad hpq
        hptsFilled hcage
  have hcm : CenterOfMassConditions (I := I) Yl.metric (mu z) points join p rad := by
    simpa only [points, p] using
      centerAverage.inputOfFillSelf (I := I)
        (g := Yl.metric) (μ := mu) (points := stagePoints) (join := join)
        (r := fun _ => rad) (qstar := qstar) z
        (inferInstance : CompleteSpace Yl.M) hrad hactive
        (hmu.nonneg z hzU) (hmu.pos z hzU) hstrict
  have hcage2 : ENNReal.ofReal
        (4 * L.lamInf (alpha.1 : Nat) + 2 * rad) <
      ENNReal.ofReal (rhoBase / 2) := by
    apply (ENNReal.ofReal_le_ofReal ?_).trans_lt hcage
    nlinarith [hrad]
  have hout := d.has_live_chart_center_solution_of_cage
    P inp.realizes L inp.pack r (phi l)
    hcomplete hconn q δ hqdata (hbranchPhi l hlB) alpha
    (mu z) points join p rad hcm (hmu.sum_one z hzU) hpHat hcage2
  let c := centerOfMass (I := I) Yl.metric (mu z) points join p rad hcm
  have hcMem : c ∈ Metric.closedBall p (2 * rad) := by
    simpa only [c] using centerOfMass.mem hcm
  have hpc : dist p c ≤ 2 * rad := by
    simpa only [dist_comm] using Metric.mem_closedBall.mp hcMem
  have hjoinDist {t : Real} (ht : 0 ≤ t) :
      dist p (join p c t) ≤ dist p c * t := by
    have hed := minJoin_edist_le (I := I) Yl.metric
      (normal_enorm (I := I) Yl) p c ht
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
    have hmul : 0 ≤ (riemannianEDist I p c).toReal * t :=
      mul_nonneg ENNReal.toReal_nonneg ht
    rw [ENNReal.toReal_ofReal hmul] at hmono
    simpa only [join, ← HopfRinow.riemMetric_dist_eq] using hmono
  have hjoin : Set.MapsTo (join p c) (Set.Icc (0 : Real) 1)
      (chiL.hom.target ∩ chiL.inv ⁻¹'
        Metric.ball (0 : E) chiL.radius) := by
    intro t ht
    have hpt : dist p (join p c t) ≤ 2 * rad := by
      calc
        dist p (join p c t) ≤ dist p c * t := hjoinDist ht.1
        _ ≤ dist p c * 1 :=
          mul_le_mul_of_nonneg_left ht.2 dist_nonneg
        _ ≤ 2 * rad := by simpa only [mul_one] using hpc
    have hxt : dist x0 (join p c t) ≤
        4 * L.lamInf (alpha.1 : Nat) + 2 * rad := by
      calc
        dist x0 (join p c t) ≤ dist x0 p + dist p (join p c t) :=
          dist_triangle _ _ _
        _ ≤ 4 * L.lamInf (alpha.1 : Nat) + 2 * rad :=
          add_le_add hpq hpt
    have hxtRho : dist x0 (join p c t) < rhoBase / 2 :=
      hxt.trans_lt (by nlinarith [hcageReal, hrad])
    have hriem : riemannianEDist I x0 (join p c t) =
        ENNReal.ofReal (dist x0 (join p c t)) := by
      rw [HopfRinow.riemMetric_dist_eq]
      exact (ENNReal.ofReal_toReal
        (Exponential.riemannianEDist_ne_top (I := I) _ _)).symm
    have hradPos := chiL.radius_pos
    have hhalfChart : rhoBase / 2 < chiL.radius := by
      nlinarith [hρInner', hρ]
    have hyRad : riemannianEDist I x0 (join p c t) <
        ENNReal.ofReal chiL.radius := by
      rw [hriem]
      exact (ENNReal.ofReal_lt_ofReal_iff hradPos).2
        (hxtRho.trans hhalfChart)
    have hyControl := d.toNormalChartData.mem_image_and_norm_inv_eq_riemannian_distance
      (Lphi.φ l) (hcomplete.complete (Lphi.φ l))
        (hconn (Lphi.φ l)) x0 (join p c t) hyRad
    obtain ⟨w, hw, hwy⟩ := hyControl.1
    have hwsrc : w ∈ chiL.hom.source := chiL.ball_subset hw
    have hytarget : join p c t ∈ chiL.hom.target := by
      rw [← hwy]
      exact chiL.hom.map_source hwsrc
    have hinv : chiL.inv (join p c t) = w := by
      rw [← hwy]
      exact chiL.hom.left_inv hwsrc
    refine ⟨hytarget, ?_⟩
    change chiL.inv (join p c t) ∈ Metric.ball (0 : E) chiL.radius
    rw [hinv]
    exact hw
  have hEquiv := d.metric_equiv (L.φ (phi l)) x0
  have hchart := NormalBallChart.MetricEquivOn.inv_dist_le
    (J := I) Yl (hcomplete.complete (L.φ (phi l)))
      (hconn (L.φ (phi l))) (normal_enorm (I := I) Yl) chiL hEquiv hjoin
  have hchart' : dist (chiL.inv p) (chiL.inv c) ≤
      Real.sqrt 2 * dist p c := by
    simpa only [← HopfRinow.riemMetric_dist_eq] using hchart
  obtain ⟨hRad, _hMaps⟩ :=
    hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf l alpha
  have hpDecode : chiL.inv p = z := by
    change chiL.hom.symm (chiL.hom z) = z
    exact chiL.hom.left_inv (chiL.ball_subset (hRad hzU))
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    linarith [Real.sqrt_two_lt_three_halves]
  have hcoord : dist (chiL.inv c) z ≤ 4 * rad := by
    rw [← hpDecode, dist_comm]
    calc
      dist (chiL.inv p) (chiL.inv c) ≤
          Real.sqrt 2 * dist p c := hchart'
      _ ≤ Real.sqrt 2 * (2 * rad) :=
        mul_le_mul_of_nonneg_left hpc (Real.sqrt_nonneg 2)
      _ ≤ 2 * (2 * rad) :=
        mul_le_mul_of_nonneg_right hsqrt (mul_nonneg (by norm_num) hrad.le)
      _ = 4 * rad := by ring
  with_unfolding_all
    exact ⟨hcm, hout, hcoord⟩

end BoundedGeometryNormalChartData

def HasStageRootChartEquation
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (C0 : LiveSlot L inp.pack r → Set E)
    (alpha : LiveSlot L inp.pack r)
    (Phi3 : Nat → Nat → Nat → E → E)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) : Prop :=
  ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
    let Lphi := L.subseq hphi
    let Yk := X.obj (Lphi.φ k)
    let Yl := X.obj (Lphi.φ l)
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    letI : TopologicalSpace Yl.M := Yl.topology
    letI : ChartedSpace H Yl.M := Yl.charted
    letI : IsManifold I ∞ Yl.M := Yl.smooth
    letI : T2Space Yl.M := Yl.t2
    letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
    let chiK := chart (Lphi.φ k)
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    let chiL := chart (Lphi.φ l)
      (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
    chiK.hom z ∈ Lphi.hatSourceBall inp.decay P r k →
      chiL.inv
          (stageComparisonMap inp P Lphi r hr k l
            (chiK.hom z) (chart := chart)) =
          Phi3 l k l z ∧
        Phi3 l k l z ∈ Metric.ball 0 chiL.radius ∧
        stageComparisonMap inp P Lphi r hr k l
            (chiK.hom z) (chart := chart) =
          chiL.hom (Phi3 l k l z) ∧
        stageComparisonMap inp P Lphi r hr k l
            (chiK.hom z) (chart := chart) ∈
          chiL.hom.target

theorem HasSupportedCenterMapConvergence.stage_root_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (aMin : Real) (haMin : 0 < aMin)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (h8 : (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D)
    (hradRatio : 2 * exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L inp.pack r → NNReal)
    (δ : LiveSlot L inp.pack r → Real)
    (hqdata : ∀ gamma : LiveSlot L inp.pack r,
      let rho := aMin * inp.decay.mu (L.rInf (gamma.1 : Nat) + 1)
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rho ∧
        2 * rho < (q gamma : Real))
    (hqAcc : ∀ gamma : LiveSlot L inp.pack r,
      3 * inp.normalBounds.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
        (2 / 3 : Real) * (q gamma : Real))
    (hbranch : ∀ᶠ n in Filter.atTop,
      HasControlledLiveNormalBranches (I := I) P (L.subseq hphi) inp.pack r n
        hcomplete hconn aMin q δ)
    (hscale : ∀ᶠ n in Filter.atTop,
      ∀ gamma : LiveSlot L inp.pack r,
        let Lphi := L.subseq hphi
        let rho := aMin * inp.decay.mu (Lphi.rInf (gamma.1 : Nat) + 1)
        let x := seqCenterD inp.decay P Lphi n (gamma.1 : Nat)
        letI : TopologicalSpace (X.obj (Lphi.φ n)).M :=
          (X.obj (Lphi.φ n)).topology
        letI : ChartedSpace H (X.obj (Lphi.φ n)).M :=
          (X.obj (Lphi.φ n)).charted
        letI : IsManifold I ∞ (X.obj (Lphi.φ n)).M :=
          (X.obj (Lphi.φ n)).smooth
        letI : T2Space (TangentBundle I (X.obj (Lphi.φ n)).M) :=
          (X.obj (Lphi.φ n)).t2TangentBundle
        Metric.ball (0 : E) rho ⊆
            normalQuarter (I := I) (X.obj (Lphi.φ n)) x ∧
          rho ≤ inp.normalBounds.radius (Lphi.φ n) x ∧
          rho / 2 ≤ metricCoerciveExpRadius
            (I := I) (X.obj (Lphi.φ n)).metric x)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (hdiag :
      let Lphi := L.subseq hphi
      ∀ n, IsNormalDiag (I := I) (X.obj (Lphi.φ n))
        (hcomplete.complete (Lphi.φ n)) (hconn (Lphi.φ n))
        (seqCenterD inp.decay P Lphi n (alpha.1 : Nat))
        (q alpha) (δ alpha) (e n))
    (hfence :
      let Lphi := L.subseq hphi
      ∀ n, NormalDiagFence (I := I) (X.obj (Lphi.φ n))
        (seqCenterD inp.decay P Lphi n (alpha.1 : Nat)) (q alpha) (e n))
    (W : Set E) (PhiInf : E → E) (rootRho : Real)
    (Phi3 : Nat → Nat → Nat → E → E)
    (hroot : HasStageRootCube inp.toSeedWithDivisor P L hr phi hphi C1 alpha e
      W PhiInf rootRho Phi3) :
    HasStageRootChartEquation inp.toSeedWithDivisor P L hr phi hphi C0 alpha Phi3 := by
  dsimp only [HasStageRootChartEquation]
  rcases hroot with
    ⟨_hW, _hWcpt, hC1W, hrootRho, hPhiInf, _htriple,
      Nroot, hrootTail⟩
  have heps : 0 < rootRho / 4 := by positivity
  obtain ⟨rad, hrad, hradSmall, Ncm, hcmTail⟩ :=
    hdata.actual_cm_tail inp aMin haMin hphys h8 hradRatio
      P L hstable hr phi hphi U C0 C1 aInf Jinf Jbarinf
      hcomplete hconn q δ hqdata hqAcc hbranch hscale alpha
      (rootRho / 4) heps
  obtain ⟨Ntgt, htgtTail⟩ :=
    hdata.points_target_tail inp h8 hradRatio P L hstable hr
      phi hphi U C0 C1 aInf Jinf Jbarinf
  refine ⟨max Nroot (max Ncm Ntgt), ?_⟩
  intro k hk l hl z hz hx
  have hkRoot : Nroot ≤ k := by omega
  have hlRoot : Nroot ≤ l := by omega
  have hkCm : Ncm ≤ k := by omega
  have hlCm : Ncm ≤ l := by omega
  have hkTarget : Ntgt ≤ k := by omega
  have hlTarget : Ntgt ≤ l := by omega
  let Lphi := L.subseq hphi
  let Yk := X.obj (Lphi.φ k)
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : IsManifold I 1 Yl.M := IsManifold.of_le
    (I := I) (M := Yl.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Yl.M := Yl.sigmaCompact
  let : T2Space Yl.M := Yl.t2
  let : ConnectedSpace Yl.M := hconn (Lphi.φ l)
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Yl.M :=
    Manifold.metrizableSpace I Yl.M
  let : T3Space Yl.M := inferInstance
  let : RiemannianBundle (fun y : Yl.M ↦ TangentSpace I y) :=
    Yl.riemBundle (I := I)
  let : (y : Yl.M) → InnerProductSpace Real (TangentSpace I y) :=
    Yl.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : Yl.M ↦ TangentSpace I y) := Yl.riemBundle_cont (I := I)
  let : EMetricSpace Yl.M := Yl.emetricSpace (I := I)
  let : CompleteSpace Yl.M :=
    MetricComplete.complete (I := I) Yl (hcomplete.complete (Lphi.φ l))
  let : MetricSpace Yl.M :=
    HopfRinow.riemMetricSpace (I := I) (M := Yl.M)
  let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
    (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
  let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
    (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
  let mu := stageWeightSub inp.toSeedWithDivisor P L hr phi hphi alpha k
  let stagePoints := fun w gamma =>
    stageTarget inp.toSeedWithDivisor P Lphi r k l (chiK.symm w) gamma
  let qstar := fun w => chiL.symm w
  let p := qstar z
  let x0 := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let join := minJoin (I := I) Yl.metric (normal_enorm (I := I) Yl)
  let points := centerAverage.activeFill mu stagePoints qstar z
  have hcmOut := hcmTail k hkCm l hlCm z hz
  dsimp only at hcmOut
  rcases hcmOut with ⟨hcm, hstrict, hcoord⟩
  let c := centerOfMass (I := I) Yl.metric (mu z) points join p rad hcm
  let zc := chiL c
  let xi : Fin (inp.pack.A r) → E := fun i => chiL (points i)
  have hzcClose : dist zc z < rootRho := by
    have hfour : 4 * rad < rootRho := by nlinarith [hradSmall]
    have hcoordLe : dist zc z ≤ 4 * rad := by
      simpa only [zc, c, mu, points, join, p, qstar, stagePoints, chiL] using
        hcoord
    exact hcoordLe.trans_lt hfour
  dsimp only [HasChartCenterOfMassSolution] at hstrict
  rcases hstrict with ⟨hqSel, eSel, heSel, hfSel, hread⟩
  rcases hread with ⟨hcTarget, hsol⟩
  have hsolSel : HasCenterOfMassChartSolution (I := I) Yl.metric
      (normal_enorm (I := I) Yl) x0
      (c2RadiusNormalBallChart (I := I) Yl x0)
      (IsNormalDiag.toBranch (I := I) Yl
        (hcomplete.complete (Lphi.φ l)) (hconn (Lphi.φ l))
        x0 hqSel heSel) zc (mu z, xi) := by
    with_unfolding_all exact hsol
  let chartSel := c2RadiusNormalBallChart (I := I) Yl x0
  have htgtSel : ∀ i, (zc, xi i) ∈ eSel.target := by
    intro i
    have hzcTarget : chartSel.hom zc ∈ chartSel.restrictBall.target := by
      have hmap := chartSel.restrictBall.map_source hsolSel.1
      change chartSel.hom zc ∈ chartSel.restrictBall.target at hmap
      exact hmap
    have hxiTarget : chartSel.hom (xi i) ∈ chartSel.restrictBall.target := by
      have hmap := chartSel.restrictBall.map_source (hsolSel.2.1 i)
      change chartSel.hom (xi i) ∈ chartSel.restrictBall.target at hmap
      exact hmap
    have hout := IsNormalDiag.target_of_inv_dom (I := I) Yl
      (hcomplete.complete (Lphi.φ l)) (hconn (Lphi.φ l))
      x0 hqSel heSel hzcTarget hxiTarget (hsolSel.2.2.1 i).1
    have hzcDecode : chartSel.inv (chartSel.hom zc) = zc :=
      chartSel.hom.left_inv (chartSel.ball_subset hsolSel.1)
    have hxiDecode : chartSel.inv (chartSel.hom (xi i)) = xi i :=
      chartSel.hom.left_inv (chartSel.ball_subset (hsolSel.2.1 i))
    rwa [hzcDecode, hxiDecode] at hout
  have hselZero : invVelocitySum eSel (mu z) xi zc = 0 := by
    exact (IsNormalDiag.chartCenterOfMassEquation_zero_iff (I := I) Yl
      (hcomplete.complete (Lphi.φ l)) (hconn (Lphi.φ l))
      x0 hqSel heSel hfSel zc (mu z) xi htgtSel).mp hsolSel.2.2.2.1
  have hzcBall := hsolSel.1
  have heCanon : IsNormalDiag (I := I) Yl
      (hcomplete.complete (Lphi.φ l)) (hconn (Lphi.φ l)) x0
      (q alpha) (δ alpha) (e l) := by
    simpa only [Lphi, Yl, x0] using hdiag l
  have hfCanon : NormalDiagFence (I := I) Yl x0 (q alpha) (e l) := by
    simpa only [Lphi, Yl, x0] using hfence l
  have heq : e l ≈ eSel :=
    IsNormalDiag.eqOnSource (I := I) Yl
      (hcomplete.complete (Lphi.φ l)) (hconn (Lphi.φ l)) x0
      heCanon hfCanon heSel hfSel
  have hcanonXiZero : invVelocitySum (e l) (mu z) xi zc = 0 := by
    calc
      invVelocitySum (e l) (mu z) xi zc = invVelocitySum eSel (mu z) xi zc :=
        (invVelocitySum_congr_br eSel (e l) (mu z) xi zc (Setoid.symm heq)
          (fun i _hne => by
            simpa only [zc, xi, c, mu, points, join, p] using htgtSel i)).symm
      _ = 0 := hselZero
  obtain ⟨_hU, _hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr U C0 C1 aInf Jinf Jbarinf alpha
  have hzU : z ∈ U alpha := hC1U (interior_subset (hC01 hz))
  have hxi : ∀ i, mu z i ≠ 0 →
      xi i = stagePointsSub inp.toSeedWithDivisor P L phi hphi alpha k l z i := by
    intro i hi
    have hdecode := htgtTail k hkTarget l hlTarget alpha z hzU i hi
    dsimp only at hdecode
    dsimp only [xi, points]
    simp only [centerAverage.activeFill, hi, ↓reduceIte]
    simpa only [stagePoints, chiL, chiK, Lphi, Yk, Yl] using hdecode.2
  have hcanonPointsZero : invVelocitySum (e l) (mu z)
      (stagePointsSub inp.toSeedWithDivisor P L phi hphi alpha k l z) zc = 0 := by
    calc
      invVelocitySum (e l) (mu z)
          (stagePointsSub inp.toSeedWithDivisor P L phi hphi alpha k l z) zc =
          invVelocitySum (e l) (mu z) xi zc :=
        (invVelocitySum_congr_ne (e l) (mu z) xi
          (stagePointsSub inp.toSeedWithDivisor P L phi hphi alpha k l z) zc hxi).symm
      _ = 0 := hcanonXiZero
  have hstageZero : stageInvVelocitySub inp P L hr phi hphi alpha e
      l k l (z, zc) = 0 := by
    simpa only [stageInvVelocitySub, stageConfigurationSub, mu] using hcanonPointsZero
  have hzC1 : z ∈ C1 alpha := interior_subset (hC01 hz)
  have hzClosure : z ∈ closure W := subset_closure (hC1W hzC1)
  have hrootData := hrootTail l hlRoot k hkRoot l hlRoot
  have hspec := hrootData.2 z hzClosure
  rcases hspec with
    ⟨_hPhiClose, _hPhiZero, _hInvertible, _hPhiTarget, huniq⟩
  have hPhiInfZ : PhiInf z = z := by
    simpa only [id_eq] using hPhiInf hzC1
  have hzcTube : dist zc (PhiInf z) < rootRho := by
    rw [hPhiInfZ]
    exact hzcClose
  have hcenterRoot : zc = Phi3 l k l z :=
    (huniq zc hzcTube).mp hstageZero
  let x : Yk.M := chiK.symm z
  let i0 := baseIndex inp.decay inp.realizes inp.pack hr
  have hseq :
      seqAtom inp.decay inp.divisor_pos P Lphi inp.pack r k =
        seqAtom inp.decay inp.divisor_pos P L inp.pack r (phi k) := by
    funext gamma
    exact seqAtom_subseq inp.decay inp.divisor_pos P L inp.pack r hphi k gamma
  obtain ⟨_hRadK, hExpK, _hMapsK⟩ :=
    hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf k alpha
  have hzBallK := hExpK hzU
  have hzNormK : ‖z‖ < expMapC2Radius (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) := by
    simpa only [Metric.mem_ball, dist_zero_right, Yk, Lphi,
      NetLimitData.subseq_phi, Function.comp_apply, seqCenterD_subseq,
      NormalChartFamily.radius, c2RadiusNormalChartFamily,
      c2_radius_normal_ball_chart_radius] using hzBallK
  have hzTargetK : z ∈ chiK.target := by
    exact ball_subset_normalChartAt_target (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) hzNormK
  have hzExpSourceK : z ∈
      (NormalCoordinates.expMapDiffeo (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).source := by
    simpa only [chiK, NormalCoordinates.normalChartAt_target_eq] using
      hzTargetK
  have hzChartSourceK : z ∈
      (NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).symm.source := by
    change z ∈ (NormalCoordinates.normalChartAt (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).target
    simpa only [NormalCoordinates.normalChartAt_target_eq] using hzExpSourceK
  have hchiK : x =
      (c2RadiusNormalChartFamily (I := I) X).hom (L.φ (phi k))
        (seqCenterD inp.decay P L (phi k) (alpha.1 : Nat)) z := by
    change (NormalCoordinates.normalChartAt (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).symm z = _
    rw [NormalCoordinates.normalChartAt_symm_apply (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) hzChartSourceK]
    rw [← NormalCoordinates.expMapDiffeo_apply_eq (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) hzExpSourceK]
    simp only [Yk, Lphi, NetLimitData.subseq_phi, Function.comp_apply,
      seqCenterD_subseq, NormalChartFamily.hom, c2RadiusNormalChartFamily,
      c2_radius_normal_ball_chart_apply]
  let muM := fun (y : Yk.M) (gamma : Fin (inp.pack.A r)) =>
    rawWeights
      (cutRaw
        (seqAtom inp.decay inp.divisor_pos P Lphi inp.pack r k i0)
        (seqAtom inp.decay inp.divisor_pos P Lphi inp.pack r k) i0)
      y gamma
  let qstarM : Yk.M → Yl.M := fun _ => p
  let pM : Yk.M → Yl.M := fun _ => p
  let radM : Yk.M → Real := fun _ => rad
  have hmu : muM x = mu z := by
    funext gamma
    change muM x gamma =
      stageWeightSub inp.toSeedWithDivisor P L hr phi hphi alpha k z gamma
    simp only [stageWeightSub, seqAtomOn, rawWeights, cutRaw,
      MetricCompactnessAssumptions.toSeedWithDivisor]
    rw [hchiK]
    simp only [muM, i0, hseq, rawWeights, cutRaw,
      NormalChartFamily.hom, c2RadiusNormalChartFamily, c2_radius_normal_ball_chart_apply]
    rfl
  have hptsEq : centerAverage.activeFill muM
      (stageTarget inp.toSeedWithDivisor P Lphi r k l) qstarM x = points := by
    funext gamma
    simp only [centerAverage.activeFill]
    rw [congrFun hmu gamma]
    rfl
  have hcmM : CenterOfMassConditions (I := I) Yl.metric (muM x)
      (centerAverage.activeFill muM (stageTarget inp.toSeedWithDivisor P Lphi r k l)
        qstarM x) join (pM x) (radM x) := by
    rw [hmu, hptsEq]
    with_unfolding_all
      exact hcm
  have hmap := stageCompare_eq_cm (I := I) inp P Lphi r hr hconn k l
    qstarM join pM radM x hx
      (chart := c2RadiusNormalChartFamily (I := I) X) hcmM
  have hcGlobal : c = centerOfMass (I := I) Yl.metric (muM x)
      (centerAverage.activeFill muM (stageTarget inp.toSeedWithDivisor P Lphi r k l)
        qstarM x) join (pM x) (radM x) hcmM := by
    apply centerOfMass.unique hcmM c
    intro y
    rw [hmu, hptsEq]
    with_unfolding_all
      exact centerOfMass.min hcm y
  have hmapC : stageComparisonMap inp.toSeedWithDivisor P Lphi r hr k l x = c := by
    exact hmap.trans hcGlobal.symm
  have hchartDiagonalInverseCoordinates :
      chiL (stageComparisonMap inp.toSeedWithDivisor P Lphi r hr k l x) =
        Phi3 l k l z := by
    rw [hmapC]
    exact hcenterRoot
  have hrootBall : Phi3 l k l z ∈ normalBall (I := I) Yl x0 := by
    change Phi3 l k l z ∈
      Metric.ball 0 (expMapC2Radius (I := I) Yl.metric x0)
    rw [← hcenterRoot]
    with_unfolding_all
      exact hzcBall
  have hdecode : chiL.symm zc = c := by
    have hright :=
      (c2RadiusNormalBallChart (I := I) Yl x0).restrictBall.right_inv hcTarget
    with_unfolding_all
      exact hright
  have hmapDecode :
      stageComparisonMap inp.toSeedWithDivisor P Lphi r hr k l x =
        chiL.symm (Phi3 l k l z) := by
    calc
      stageComparisonMap inp.toSeedWithDivisor P Lphi r hr k l x = c := hmapC
      _ = chiL.symm zc := hdecode.symm
      _ = chiL.symm (Phi3 l k l z) := congrArg chiL.symm hcenterRoot
  have htarget :
      stageComparisonMap inp.toSeedWithDivisor P Lphi r hr k l x ∈
        (c2RadiusNormalBallChart (I := I) Yl x0).hom.target := by
    rw [hmapDecode]
    have hball :
        Phi3 l k l z ∈
          Metric.ball 0 (c2RadiusNormalBallChart (I := I) Yl x0).radius := by
      exact hrootBall
    have hExpSource := (c2RadiusNormalBallChart (I := I) Yl x0).ball_subset hball
    have hExpSource' : Phi3 l k l z ∈
        (NormalCoordinates.expMapDiffeo (I := I) Yl.metric x0).source := by
      with_unfolding_all
        exact hExpSource
    have hChartSource : Phi3 l k l z ∈
        (NormalCoordinates.normalChartAt (I := I) Yl.metric x0).symm.source := by
      change Phi3 l k l z ∈
        (NormalCoordinates.normalChartAt (I := I) Yl.metric x0).target
      simpa only [NormalCoordinates.normalChartAt_target_eq] using hExpSource'
    have hchiL : chiL.symm (Phi3 l k l z) =
        NormalCoordinates.expMapDiffeo (I := I) Yl.metric x0
          (Phi3 l k l z) := by
      change (NormalCoordinates.normalChartAt (I := I) Yl.metric x0).symm
        (Phi3 l k l z) = _
      rw [NormalCoordinates.normalChartAt_symm_apply (I := I) Yl.metric x0
        hChartSource]
      exact (NormalCoordinates.expMapDiffeo_apply_eq (I := I) Yl.metric x0
        hExpSource').symm
    rw [hchiL]
    exact (c2RadiusNormalBallChart (I := I) Yl x0).hom.map_source hExpSource
  exact ⟨hchartDiagonalInverseCoordinates, hrootBall, hmapDecode, htarget⟩

theorem HasSupportedCenterMapConvergence.stage_jet_of_root
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (alpha : LiveSlot L inp.pack r)
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (W : Set E) (PhiInf : E → E) (rootRho : Real)
    (Phi3 : Nat → Nat → Nat → E → E)
    (hroot : HasStageRootCube inp P L hr phi hphi C1 alpha e
      W PhiInf rootRho Phi3)
    (hread : HasStageRootChartEquation inp P L hr phi hphi C0 alpha Phi3)
    (R : Real) (hRr : R < r)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
      let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
        (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
      let Fkl := fun w =>
        chiL (stageComparisonMap inp P Lphi r hr k l (chiK.symm w))
      z ∈ interior (C0 alpha) →
      chiK.symm z ∈ Lphi.hatSourceBall inp.decay P R k →
        stageComparisonMap inp P Lphi r hr k l (chiK.symm z) ∈
            (normalExpPD (I := I) Yl
              (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))).target ∧
          ContDiffAt Real ∞ Fkl z ∧
          ∀ j ≤ p, mapDerivNorm j Fkl id z ≤ eps := by
  obtain ⟨_hU, hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr U C0 C1 aInf Jinf Jbarinf alpha
  let Lphi := L.subseq hphi
  let Psi : Nat → Nat → E → E := fun k l =>
    let Yk := X.obj (Lphi.φ k)
    let Yl := X.obj (Lphi.φ l)
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    letI : TopologicalSpace Yl.M := Yl.topology
    letI : ChartedSpace H Yl.M := Yl.charted
    letI : IsManifold I ∞ Yl.M := Yl.smooth
    letI : T2Space Yl.M := Yl.t2
    letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
    let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
      (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
    fun w => chiL
      (stageComparisonMap inp P Lphi r hr k l (chiK.symm w))
  let S : Nat → E → Prop := fun k z =>
    let Yk := X.obj (Lphi.φ k)
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    z ∈ interior (C0 alpha) ∧
      chiK.symm z ∈ Lphi.hatSourceBall inp.decay P R k
  dsimp only [HasStageRootChartEquation] at hread
  obtain ⟨Nread, hreadTail⟩ := hread
  have hEq : ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
      S k z → Psi k l =ᶠ[nhds z] Phi3 l k l := by
    refine ⟨Nread, ?_⟩
    intro k hk l hl z _hz hSz
    let Yk := X.obj (Lphi.φ k)
    let Yl := X.obj (Lphi.φ l)
    let : TopologicalSpace Yk.M := Yk.topology
    let : ChartedSpace H Yk.M := Yk.charted
    let : IsManifold I ∞ Yk.M := Yk.smooth
    let : T2Space Yk.M := Yk.t2
    let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
    let : TopologicalSpace Yl.M := Yl.topology
    let : ChartedSpace H Yl.M := Yl.charted
    let : IsManifold I ∞ Yl.M := Yl.smooth
    let : T2Space Yl.M := Yl.t2
    let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
    let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
      (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
    change z ∈ interior (C0 alpha) ∧
      chiK.symm z ∈ Lphi.hatSourceBall inp.decay P R k at hSz
    have hzU : z ∈ U alpha :=
      hC1U (interior_subset (hC01 (interior_subset hSz.1)))
    obtain ⟨_hRad, hExp, _hMaps⟩ :=
      hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf k alpha
    have hzBall := hExp hzU
    have hzTarget : z ∈ chiK.target := by
      have hzNorm : ‖z‖ < expMapC2Radius (I := I) Yk.metric
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) := by
        simpa only [Metric.mem_ball, dist_zero_right, Yk, Lphi,
          NetLimitData.subseq_phi, Function.comp_apply, seqCenterD_subseq,
          NormalChartFamily.radius, c2RadiusNormalChartFamily,
          c2_radius_normal_ball_chart_radius] using hzBall
      exact ball_subset_normalChartAt_target (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) hzNorm
    have hchi : ContinuousAt chiK.symm z :=
      chiK.contMDiffOn_invFun.continuousOn.continuousAt
        (chiK.open_target.mem_nhds hzTarget)
    have hbigNhd : Lphi.hatSourceBall inp.decay P r k ∈ nhds (chiK.symm z) :=
      NetLimitData.hatSource_nhds (I := I) (X := X) inp.decay P Lphi
        (n := k) (R := R) (s := r) hRr hSz.2
    have hsource : ∀ᶠ y in nhds z,
        chiK.symm y ∈ Lphi.hatSourceBall inp.decay P r k :=
      hchi.eventually hbigNhd
    have hreadKL := hreadTail k hk l hl
    change (fun w => chiL
      (stageComparisonMap inp P Lphi r hr k l (chiK.symm w)))
        =ᶠ[nhds z] Phi3 l k l
    filter_upwards [isOpen_interior.mem_nhds hSz.1, hsource] with y hy hySource
    exact (hreadKL y (interior_subset hy) hySource).1
  obtain ⟨N, hN⟩ := hroot.at_tail inp P L hr phi hphi C1 alpha e
    W PhiInf rootRho Phi3 hC0 hC01 Psi S hEq p eps heps
  refine ⟨max N Nread, ?_⟩
  intro k hk l hl z hz
  dsimp only
  intro hzInt hxR
  have hSk : S k z := by
    dsimp only [S]
    exact ⟨hzInt, hxR⟩
  have hkRoot : N ≤ k := (Nat.le_max_left N Nread).trans hk
  have hlRoot : N ≤ l := (Nat.le_max_left N Nread).trans hl
  have hkRead : Nread ≤ k := (Nat.le_max_right N Nread).trans hk
  have hlRead : Nread ≤ l := (Nat.le_max_right N Nread).trans hl
  have hout := hN k hkRoot l hlRoot z hz hSk
  let Yk := X.obj (Lphi.φ k)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric
    (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : T2Space Yl.M := Yl.t2
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric
    (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
  let x0 := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  have hxBig : chiK.symm z ∈ Lphi.hatSourceBall inp.decay P r k :=
    mem_of_mem_nhds (NetLimitData.hatSource_nhds
      (I := I) (X := X) inp.decay P Lphi
      (n := k) (R := R) (s := r) hRr hxR)
  have hreadAt := hreadTail k hkRead l hlRead z hz hxBig
  have hrootBall : Phi3 l k l z ∈ normalBall (I := I) Yl x0 := by
    change Phi3 l k l z ∈
      Metric.ball 0 (expMapC2Radius (I := I) Yl.metric x0)
    with_unfolding_all
      exact hreadAt.2.1
  have hzU : z ∈ U alpha :=
    hC1U (interior_subset (hC01 (interior_subset hzInt)))
  obtain ⟨_hRadK, hExpK, _hMapsK⟩ :=
    hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf k alpha
  have hzBallK := hExpK hzU
  have hzNormK : ‖z‖ < expMapC2Radius (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) := by
    simpa only [Metric.mem_ball, dist_zero_right, Yk, Lphi,
      NetLimitData.subseq_phi, Function.comp_apply, seqCenterD_subseq,
      NormalChartFamily.radius, c2RadiusNormalChartFamily,
      c2_radius_normal_ball_chart_radius] using hzBallK
  have hzTargetK : z ∈ chiK.target := by
    exact ball_subset_normalChartAt_target (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) hzNormK
  have hzExpSourceK : z ∈
      (NormalCoordinates.expMapDiffeo (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).source := by
    simpa only [chiK, NormalCoordinates.normalChartAt_target_eq] using
      hzTargetK
  have hzChartSourceK : z ∈
      (NormalCoordinates.normalChartAt (I := I) Yk.metric
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).symm.source := by
    change z ∈ (NormalCoordinates.normalChartAt (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).target
    simpa only [NormalCoordinates.normalChartAt_target_eq] using hzExpSourceK
  have hchiK : chiK.symm z =
      (c2RadiusNormalChartFamily (I := I) X).hom (L.φ (phi k))
        (seqCenterD inp.decay P L (phi k) (alpha.1 : Nat)) z := by
    change (NormalCoordinates.normalChartAt (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).symm z = _
    rw [NormalCoordinates.normalChartAt_symm_apply (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) hzChartSourceK]
    rw [← NormalCoordinates.expMapDiffeo_apply_eq (I := I) Yk.metric
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)) hzExpSourceK]
    simp only [Yk, Lphi, NetLimitData.subseq_phi, Function.comp_apply,
      seqCenterD_subseq, NormalChartFamily.hom, c2RadiusNormalChartFamily,
      c2_radius_normal_ball_chart_apply]
  have htarget :
      stageComparisonMap inp P Lphi r hr k l (chiK.symm z) ∈
        (normalExpPD (I := I) Yl x0).target := by
    have hdecode := hreadAt.2.2.1
    have hdecodeExp :
        stageComparisonMap inp P Lphi r hr k l
            ((c2RadiusNormalChartFamily (I := I) X).hom (L.φ (phi k))
              (seqCenterD inp.decay P L (phi k) (alpha.1 : Nat)) z) =
          NormalCoordinates.expMapDiffeo (I := I) Yl.metric x0
            (Phi3 l k l z) := by
      with_unfolding_all
        exact hdecode
    have hdecode' :
        stageComparisonMap inp P Lphi r hr k l (chiK.symm z) =
          normalExpPD (I := I) Yl x0 (Phi3 l k l z) := by
      calc
        stageComparisonMap inp P Lphi r hr k l (chiK.symm z) =
            stageComparisonMap inp P Lphi r hr k l
              ((c2RadiusNormalChartFamily (I := I) X).hom (L.φ (phi k))
                (seqCenterD inp.decay P L (phi k) (alpha.1 : Nat)) z) :=
          congrArg (stageComparisonMap inp P Lphi r hr k l) hchiK
        _ = NormalCoordinates.expMapDiffeo (I := I) Yl.metric x0
              (Phi3 l k l z) := hdecodeExp
        _ = normalExpPD (I := I) Yl x0 (Phi3 l k l z) := by
          with_unfolding_all
            rfl
    rw [hdecode']
    apply (normalExpPD (I := I) Yl x0).map_source
    rw [normalExpPD_source]
    change Phi3 l k l z ∈
      Metric.ball 0 (expMapC2Radius (I := I) Yl.metric x0)
    exact hrootBall
  refine ⟨?_, ?_⟩
  · simpa only [chiK, Yk, Lphi] using htarget
  · simpa only [Psi] using hout

def HasStageJetTail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (C0 : LiveSlot L inp.pack r → Set E)
    (R : Real) (p : Nat) (eps : Real)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) : Prop :=
  ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
    ∀ alpha : LiveSlot L inp.pack r, ∀ z ∈ C0 alpha,
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      let chiK := chart (Lphi.φ k)
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
      let chiL := chart (Lphi.φ l)
        (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
      let Fkl := fun w =>
        chiL.inv
          (stageComparisonMap inp P Lphi r hr k l
            (chiK.hom w) (chart := chart))
      z ∈ interior (C0 alpha) →
      chiK.hom z ∈ Lphi.hatSourceBall inp.decay P R k →
        stageComparisonMap inp P Lphi r hr k l
            (chiK.hom z) (chart := chart) ∈ chiL.restrictBall.target ∧
          ContDiffAt Real ∞ Fkl z ∧
          ∀ j ≤ p, mapDerivNorm j Fkl id z ≤ eps

theorem HasStageJetTail.subseq
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    {phi : Nat → Nat} (hphi : StrictMono phi)
    (C0 : LiveSlot L inp.pack r → Set E)
    (R : Real) (p : Nat) (eps : Real)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X)
    (h : HasStageJetTail inp P L hr phi hphi C0 R p eps
      (chart := chart))
    {ψ : Nat → Nat} (hψ : StrictMono ψ) :
    HasStageJetTail inp P L hr (phi ∘ ψ) (hphi.comp hψ)
      C0 R p eps (chart := chart) := by
  dsimp only [HasStageJetTail] at h ⊢
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  intro k hk l hl alpha z hz
  have hkψ : N ≤ ψ k := hk.trans (hψ.id_le k)
  have hlψ : N ≤ ψ l := hl.trans (hψ.id_le l)
  have hmap : ∀ x,
      stageComparisonMap inp P (L.subseq (hphi.comp hψ)) r hr k l x
          (chart := chart) =
        stageComparisonMap inp P (L.subseq hphi) r hr
          (ψ k) (ψ l) x (chart := chart) := by
    intro x
    exact congrFun (by
      simpa only [NetLimitData.subseq, Function.comp_apply] using
        (stageCompare_subseq (I := I) inp P (L.subseq hphi)
          r hr hψ k l (chart := chart))) x
  have hball :
      (L.subseq (hphi.comp hψ)).hatSourceBall inp.decay P R k =
        (L.subseq hphi).hatSourceBall inp.decay P R (ψ k) := rfl
  rw [hball]
  simp_rw [hmap]
  with_unfolding_all
    exact hN (ψ k) hkψ (ψ l) hlψ alpha z hz

theorem HasSupportedCenterMapConvergence.stage_jet_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (e : (alpha : LiveSlot L inp.pack r) →
      Nat → OpenPartialHomeomorph (E × E) (E × E))
    (W : LiveSlot L inp.pack r → Set E)
    (PhiInf : LiveSlot L inp.pack r → E → E)
    (rootRho : LiveSlot L inp.pack r → Real)
    (Phi3 : LiveSlot L inp.pack r → Nat → Nat → Nat → E → E)
    (hroot : ∀ alpha, HasStageRootCube inp P L hr phi hphi C1 alpha
      (e alpha) (W alpha) (PhiInf alpha) (rootRho alpha) (Phi3 alpha))
    (hread : ∀ alpha,
      HasStageRootChartEquation inp P L hr phi hphi C0 alpha (Phi3 alpha))
    (R : Real) (hRr : R < r)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    HasStageJetTail inp P L hr phi hphi C0 R p eps := by
  classical
  dsimp only [HasStageJetTail]
  have hlocal : ∀ alpha : LiveSlot L inp.pack r,
      ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z ∈ C0 alpha,
        let Lphi := L.subseq hphi
        let Yk := X.obj (Lphi.φ k)
        let Yl := X.obj (Lphi.φ l)
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : TopologicalSpace Yl.M := Yl.topology
        letI : ChartedSpace H Yl.M := Yl.charted
        letI : IsManifold I ∞ Yl.M := Yl.smooth
        letI : T2Space Yl.M := Yl.t2
        letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
        let chiK := c2RadiusNormalChartFamily (I := I) X (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
        let chiL := c2RadiusNormalChartFamily (I := I) X (Lphi.φ l)
          (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
        let Fkl := fun w =>
          chiL.inv
            (stageComparisonMap inp P Lphi r hr k l
              (chiK.hom w) (chart := c2RadiusNormalChartFamily (I := I) X))
        z ∈ interior (C0 alpha) →
        chiK.hom z ∈ Lphi.hatSourceBall inp.decay P R k →
          stageComparisonMap inp P Lphi r hr k l
              (chiK.hom z) (chart := c2RadiusNormalChartFamily (I := I) X) ∈
              chiL.restrictBall.target ∧
            ContDiffAt Real ∞ Fkl z ∧
            ∀ j ≤ p, mapDerivNorm j Fkl id z ≤ eps := by
    intro alpha
    with_unfolding_all
      exact hdata.stage_jet_of_root inp P L hr phi hphi U C0 C1 aInf
        Jinf Jbarinf alpha (e alpha) (W alpha) (PhiInf alpha)
        (rootRho alpha) (Phi3 alpha) (hroot alpha) (hread alpha)
        R hRr p eps heps
  let := Fintype.ofFinite (LiveSlot L inp.pack r)
  choose N hN using hlocal
  refine ⟨Finset.univ.sup N, ?_⟩
  intro k hk l hl alpha z hz
  let alpha' : LiveSlot L inp.pack r := by
    with_unfolding_all
      exact alpha
  have hAlpha : N alpha' ≤ Finset.univ.sup N :=
    Finset.le_sup (f := N) (Finset.mem_univ alpha')
  have hz' : z ∈ C0 alpha' := by
    with_unfolding_all
      exact hz
  with_unfolding_all
    exact hN alpha' k (hAlpha.trans hk) l (hAlpha.trans hl) z hz'

theorem HasSupportedCenterMapConvergence.exists_stage_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (aMin : Real) (haMin : 0 < aMin)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (h8 : (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D)
    (hradRatio : 2 * exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (hdata : HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (q : LiveSlot L inp.pack r → NNReal)
    (δ : LiveSlot L inp.pack r → Real)
    (hqdata : ∀ gamma : LiveSlot L inp.pack r,
      let rho := aMin * inp.decay.mu (L.rInf (gamma.1 : Nat) + 1)
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rho ∧
        2 * rho < (q gamma : Real))
    (hqAcc : ∀ gamma : LiveSlot L inp.pack r,
      3 * inp.normalBounds.metricC 1 * (2 * (q gamma : Real)) ^ 2 ≤
        (2 / 3 : Real) * (q gamma : Real))
    (hC1q : ∀ gamma : LiveSlot L inp.pack r,
      C1 gamma ⊆ Metric.ball 0 ((q gamma : Real) / 2))
    (hbranch : ∀ n, HasControlledLiveNormalBranches (I := I) P (L.subseq hphi)
      inp.pack r n hcomplete hconn aMin q δ)
    (hscale : ∀ n (gamma : LiveSlot L inp.pack r),
      let Lphi := L.subseq hphi
      let rho := aMin * inp.decay.mu (Lphi.rInf (gamma.1 : Nat) + 1)
      let x := seqCenterD inp.decay P Lphi n (gamma.1 : Nat)
      letI : TopologicalSpace (X.obj (Lphi.φ n)).M :=
        (X.obj (Lphi.φ n)).topology
      letI : ChartedSpace H (X.obj (Lphi.φ n)).M :=
        (X.obj (Lphi.φ n)).charted
      letI : IsManifold I ∞ (X.obj (Lphi.φ n)).M :=
        (X.obj (Lphi.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (Lphi.φ n)).M) :=
        (X.obj (Lphi.φ n)).t2TangentBundle
      Metric.ball (0 : E) rho ⊆
          normalQuarter (I := I) (X.obj (Lphi.φ n)) x ∧
        rho ≤ inp.normalBounds.radius (Lphi.φ n) x ∧
        rho / 2 ≤ metricCoerciveExpRadius
          (I := I) (X.obj (Lphi.φ n)).metric x)
    (deltaInf : LiveSlot L inp.pack r → Real)
    (e : LiveSlot L inp.pack r →
      Nat → OpenPartialHomeomorph (E × E) (E × E))
    (eInf : LiveSlot L inp.pack r →
      OpenPartialHomeomorph (E × E) (E × E))
    (hpair :
      let Lphi := L.subseq hphi
      let index : Nat → Nat := fun n => Lphi.φ n
      let Xphi : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
      let c : LiveSlot L inp.pack r → ∀ n : Nat, (Xphi.obj n).M :=
        fun alpha n => seqCenterD inp.decay P Lphi n (alpha.1 : Nat)
      ∀ alpha, HasDiagPairConvergence (I := I) (hcomplete.subseq index)
        (PointedRiemannianSeq.connected_subseq hconn index)
        (c alpha) (q alpha) (q alpha / 2) (δ alpha) (deltaInf alpha)
        (e alpha) (eInf alpha)
        (chart := c2RadiusNormalChartFamily (I := I) Xphi))
    (hfence :
      let Lphi := L.subseq hphi
      let index : Nat → Nat := fun n => Lphi.φ n
      let Xphi : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
      let c : LiveSlot L inp.pack r → ∀ n : Nat, (Xphi.obj n).M :=
        fun alpha n => seqCenterD inp.decay P Lphi n (alpha.1 : Nat)
      ∀ alpha n, NormalDiagFence (I := I) (Xphi.obj n)
        (c alpha n) (q alpha) (e alpha n)
        (c := c2RadiusNormalBallChart (I := I) (Xphi.obj n) (c alpha n))) :
    ∃ (W : LiveSlot L inp.pack r → Set E)
        (PhiInf : LiveSlot L inp.pack r → E → E)
        (rootRho : LiveSlot L inp.pack r → Real)
        (Phi3 : LiveSlot L inp.pack r → Nat → Nat → Nat → E → E),
      (∀ alpha, HasStageRootCube inp P L hr phi hphi C1 alpha
        (e alpha) (W alpha) (PhiInf alpha) (rootRho alpha) (Phi3 alpha)) ∧
      (∀ alpha,
        HasStageRootChartEquation inp P L hr phi hphi C0 alpha (Phi3 alpha)) ∧
      ∀ R, R < r → ∀ p eps, 0 < eps →
        HasStageJetTail inp P L hr phi hphi C0 R p eps := by
  classical
  let Lphi := L.subseq hphi
  let index : Nat → Nat := fun n => Lphi.φ n
  let Xphi : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
  let c : LiveSlot L inp.pack r → ∀ n : Nat, (Xphi.obj n).M :=
    fun alpha n => seqCenterD inp.decay P Lphi n (alpha.1 : Nat)
  dsimp only at hpair hfence
  have hcube : ∀ alpha : LiveSlot L inp.pack r,
      ∃ (W : Set E) (PhiInf : E → E) (rootRho : Real)
          (Phi3 : Nat → Nat → Nat → E → E),
        HasStageRootCube inp P L hr phi hphi C1 alpha (e alpha)
          W PhiInf rootRho Phi3 := by
    intro alpha
    exact hdata.exists_stage_cube inp P L hr phi hphi U C0 C1 aInf
      Jinf Jbarinf alpha (hpair alpha) (by simpa using hC1q alpha)
  choose W PhiInf rootRho Phi3 hroot using hcube
  have hread : ∀ alpha : LiveSlot L inp.pack r,
      HasStageRootChartEquation inp P L hr phi hphi C0 alpha
        (Phi3 alpha) := by
    intro alpha
    have hdiag : ∀ n, IsNormalDiag (I := I) (X.obj (Lphi.φ n))
        (hcomplete.complete (Lphi.φ n)) (hconn (Lphi.φ n))
        (seqCenterD inp.decay P Lphi n (alpha.1 : Nat))
        (q alpha) (δ alpha) (e alpha n) := by
      with_unfolding_all
        exact (hpair alpha).2.2.2.2.2.1
    have hfenceAlpha : ∀ n, NormalDiagFence (I := I)
        (X.obj (Lphi.φ n))
        (seqCenterD inp.decay P Lphi n (alpha.1 : Nat))
        (q alpha) (e alpha n) := by
      with_unfolding_all
        exact hfence alpha
    exact hdata.stage_root_tail inp aMin haMin hphys h8 hradRatio
      P L hstable hr phi hphi U C0 C1 aInf Jinf Jbarinf hcomplete hconn
      q δ hqdata hqAcc (Filter.Eventually.of_forall hbranch)
      (Filter.Eventually.of_forall hscale) alpha (e alpha) hdiag hfenceAlpha
      (W alpha) (PhiInf alpha) (rootRho alpha) (Phi3 alpha) (hroot alpha)
  refine ⟨W, PhiInf, rootRho, Phi3, hroot, hread, ?_⟩
  intro R hRr p eps heps
  exact hdata.stage_jet_tail inp P L hr phi hphi U C0 C1 aInf Jinf
    Jbarinf e W PhiInf rootRho Phi3 hroot hread R hRr p eps heps

def HasStageBaseTail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) : Prop :=
  let Lphi := L.subseq hphi
  ∀ᶠ k in Filter.atTop, ∀ l,
    stageComparisonMap inp P Lphi r hr k l (chart := chart)
        (X.obj (Lphi.φ k)).basepoint =
      (X.obj (Lphi.φ l)).basepoint

theorem HasStageBaseTail.subseq
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    {phi : Nat → Nat} (hphi : StrictMono phi)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X)
    (h : HasStageBaseTail inp P L hr phi hphi (chart := chart))
    {ψ : Nat → Nat} (hψ : StrictMono ψ) :
    HasStageBaseTail inp P L hr (phi ∘ ψ) (hphi.comp hψ)
      (chart := chart) := by
  dsimp only [HasStageBaseTail] at h ⊢
  filter_upwards [hψ.tendsto_atTop.eventually h] with k hk
  intro l
  have hL : L.subseq (hphi.comp hψ) = (L.subseq hphi).subseq hψ := by
    cases L
    rfl
  rw [hL]
  have hmap := stageCompare_subseq (I := I) inp P (L.subseq hphi)
    r hr hψ k l (chart := chart)
  rw [congrFun hmap _]
  simpa only [NetLimitData.subseq_phi, Function.comp_apply] using hk (ψ l)

def HasStageMetricOn
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real}
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (chart : NormalChartFamily (I := I) X)
    (V C1 : LiveSlot L inp.pack r → Set E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real)) : Prop :=
  ∀ alpha,
    let Lphi := L.subseq hphi
    C1 alpha ⊆ V alpha ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) (V alpha) ∧
    MapCInfConvergenceOnCompacts (V alpha)
      (fun n => chart.metric (Lphi.φ n)
        (seqCenterD inp.decay P Lphi n (alpha.1 : Nat)))
      (gInf alpha) ∧
    ∀ z ∈ V alpha, ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
        gInf alpha z v v ≤ 2 * ‖v‖ ^ 2


theorem HasStageMetricOn.subseq
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real}
    {phi : Nat → Nat} (hphi : StrictMono phi)
    (chart : NormalChartFamily (I := I) X)
    (V C1 : LiveSlot L inp.pack r → Set E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (h : HasStageMetricOn inp P L phi hphi chart V C1 gInf)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) :
    HasStageMetricOn inp P L (phi ∘ ψ) (hphi.comp hψ)
      chart V C1 gInf := by
  intro alpha
  rcases h alpha with ⟨hC1, hgInf, hconv, hequiv⟩
  refine ⟨hC1, hgInf, ?_, hequiv⟩
  simpa only [NetLimitData.subseq_phi, Function.comp_apply,
    seqCenterD_subseq] using
    hconv.comp_tendsto_atTop hψ.tendsto_atTop

def HasStageJetConvergenceOn
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (chart : NormalChartFamily (I := I) X)
    (V U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real)) : Prop :=
  HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi chart U C0 C1
      aInf Jinf Jbarinf ∧
  HasStageMetricOn inp P L phi hphi chart V C1 gInf ∧
  (∀ R, R < r → ∀ p eps, 0 < eps →
    HasStageJetTail inp P L hr phi hphi C0 R p eps
      (chart := chart)) ∧
  HasStageBaseTail inp P L hr phi hphi (chart := chart)

theorem HasStageJetConvergenceOn.subseq
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    {phi : Nat → Nat} (hphi : StrictMono phi)
    (chart : NormalChartFamily (I := I) X)
    (V U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (h : HasStageJetConvergenceOn (I := I) inp P L hr phi hphi chart
      V U C0 C1 aInf Jinf Jbarinf gInf)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) :
    HasStageJetConvergenceOn (I := I) inp P L hr
      (phi ∘ ψ) (hphi.comp hψ) chart
      V U C0 C1 aInf Jinf Jbarinf gInf := by
  rcases h with ⟨hdata, hmetric, hjets, hbase⟩
  refine ⟨hdata.subseq inp P L r hr hphi chart
      U C0 C1 aInf Jinf Jbarinf hψ,
    hmetric.subseq inp P L hphi chart V C1 gInf hψ,
    ?_, hbase.subseq inp P L hr hphi
      (chart := chart) (hψ := hψ)⟩
  intro R hR p eps heps
  exact (hjets R hR p eps heps).subseq inp P L hr hphi
    C0 R p eps (chart := chart) (hψ := hψ)

def HasStageJetConvergence
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real)) : Prop :=
  HasSupportedCenterMapConvergence (I := I) inp P L r hr phi hphi U C0 C1
      aInf Jinf Jbarinf ∧
  (∀ alpha,
    let Lphi := L.subseq hphi
    let Ralpha := L.rInf (alpha.1 : Nat) + 1
    let Ualpha := Metric.ball (0 : E)
      (inp.normalRadius.phaseRadius Ralpha)
    C1 alpha ⊆ Ualpha ∧
    ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) Ualpha ∧
    MapCInfConvergenceOnCompacts Ualpha
      (fun n => normalCoordMetric (I := I)
        (X.obj (Lphi.φ n))
        (seqCenterD inp.decay P Lphi n (alpha.1 : Nat)))
      (gInf alpha) ∧
    ∀ z ∈ Ualpha, ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
        gInf alpha z v v ≤ 2 * ‖v‖ ^ 2) ∧
  (∀ R, R < r → ∀ p eps, 0 < eps →
    HasStageJetTail inp P L hr phi hphi C0 R p eps) ∧
  HasStageBaseTail inp P L hr phi hphi

theorem HasStageJetConvergence.subseq
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    {phi : Nat → Nat} (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (h : HasStageJetConvergence (I := I) inp P L hr phi hphi
      U C0 C1 aInf Jinf Jbarinf gInf)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) :
    HasStageJetConvergence (I := I) inp P L hr (phi ∘ ψ) (hphi.comp hψ)
      U C0 C1 aInf Jinf Jbarinf gInf := by
  rcases h with ⟨hdata, hmetric, hjets, hbase⟩
  refine ⟨hdata.subseq inp P L r hr hphi U C0 C1 aInf Jinf Jbarinf hψ,
    ?_, ?_, hbase.subseq inp P L hr hphi (hψ := hψ)⟩
  · intro alpha
    rcases hmetric alpha with ⟨hC1, hgInf, hconv, hequiv⟩
    exact ⟨hC1, hgInf, hconv.comp_tendsto_atTop hψ.tendsto_atTop, hequiv⟩
  · intro R hR p eps heps
    exact (hjets R hR p eps heps).subseq inp P L hr hphi C0 R p eps
      (hψ := hψ)

theorem HasStageJetConvergence.hloc_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergence (I := I) inp P L hr phi hphi
      U C0 C1 aInf Jinf Jbarinf gInf)
    (R : Real) (hRr : R < r) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞)
        (stageComparisonMap inp P Lphi r hr k l)
        (Lphi.hatSourceBall inp.decay P R k) := by
  classical
  rcases hstage with ⟨hdata, _hmetric, hjets, _hbase⟩
  let Rmid := (R + r) / 2
  have hRmid : R < Rmid := by
    dsimp only [Rmid]
    linarith
  have hmidr : Rmid < r := by
    dsimp only [Rmid]
    linarith
  obtain ⟨N, hN⟩ := hjets Rmid hmidr 1 (1 / 2 : Real) (by norm_num)
  refine ⟨N, ?_⟩
  intro k hk l hl
  dsimp only
  let Lphi := L.subseq hphi
  let Yk := X.obj (Lphi.φ k)
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : T2Space Yl.M := Yl.t2
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let F := stageComparisonMap inp P Lphi r hr k l
  rintro ⟨x, hx⟩
  have hxLarge : x ∈ Lphi.hatSourceBall inp.decay P r k := by
    let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
    exact cball_subset_of_le hRr.le
      (by simpa only [NetLimitData.hatSourceBall, Yk] using hx)
  have hcover := hdata.source_cover inp P L r hr U C0 C1 aInf
    Jinf Jbarinf k
  obtain ⟨alpha, z, hzInt, hzx⟩ :=
    Set.mem_iUnion.mp (hcover hxLarge)
  let xk0 := seqCenterD inp.decay P Lphi k (alpha.1 : Nat)
  let xl0 := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let chiK := NormalCoordinates.normalChartAt (I := I) Yk.metric xk0
  let chiL := NormalCoordinates.normalChartAt (I := I) Yl.metric xl0
  have hxEq : chiK.symm z = x := by
    with_unfolding_all
      exact hzx
  obtain ⟨_hUopen, _hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨_hRad, hExp, _hMaps⟩ :=
    hdata.geom_on inp P L r hr U C0 C1 aInf Jinf Jbarinf k alpha
  have hzC0 : z ∈ C0 alpha := interior_subset hzInt
  have hzU : z ∈ U alpha :=
    hC1U (interior_subset (hC01 hzC0))
  have hzBall := hExp hzU
  have hzNormal : z ∈
      Metric.ball 0 (expMapC2Radius (I := I) Yk.metric xk0) := by
    simpa only [Yk, xk0, Lphi, NetLimitData.subseq_phi,
      Function.comp_apply, seqCenterD_subseq, NormalChartFamily.radius,
      c2RadiusNormalChartFamily, c2_radius_normal_ball_chart_radius] using hzBall
  have hzTarget : z ∈ chiK.target := by
    have hzNorm : ‖z‖ < expMapC2Radius (I := I) Yk.metric xk0 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hzNormal
    exact ball_subset_normalChartAt_target (I := I) Yk.metric xk0 hzNorm
  let c := (normalExpPD (I := I) Yk xk0).symm
  let d := (normalExpPD (I := I) Yl xl0).symm
  have hzSource : z ∈ (normalExpPD (I := I) Yk xk0).source := by
    rw [normalExpPD_source]
    change z ∈ Metric.ball 0 (expMapC2Radius (I := I) Yk.metric xk0)
    exact hzNormal
  have hnormalEq : normalExpPD (I := I) Yk xk0 z = x := by
    with_unfolding_all
      exact hxEq
  have hxc : x ∈ c.source := by
    have hout := (normalExpPD (I := I) Yk xk0).map_source hzSource
    rw [hnormalEq] at hout
    with_unfolding_all
      exact hout
  have hcx : c x = z := by
    have hout := (normalExpPD (I := I) Yk xk0).left_inv hzSource
    rw [hnormalEq] at hout
    with_unfolding_all
      exact hout
  let Bmid : Set Yk.M :=
    letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
    Metric.ball Yk.basepoint Rmid
  have hBopen : IsOpen Bmid := by
    have hb :
        @IsOpen Yk.M
          (P (Lphi.φ k)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          Bmid := by
      let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      exact Metric.isOpen_ball
    rw [ProperMetricOn.top_eq Yk (P (Lphi.φ k))] at hb
    exact hb
  let V : Set E :=
    interior (C0 alpha) ∩ (chiK.target ∩ chiK.symm ⁻¹' Bmid)
  have hV : IsOpen V := by
    dsimp only [V]
    exact isOpen_interior.inter
      (chiK.toOpenPartialHomeomorph.continuousOn_invFun.isOpen_inter_preimage
        chiK.open_target hBopen)
  have hxBmid : x ∈ Bmid := by
    let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
    exact Metric.closedBall_subset_ball hRmid
      (by simpa only [Bmid, NetLimitData.hatSourceBall, Yk] using hx)
  have hcxV : c x ∈ V := by
    rw [hcx]
    refine ⟨hzInt, hzTarget, ?_⟩
    change chiK.symm z ∈ Bmid
    rw [hxEq]
    exact hxBmid
  have hjetAt (w : E) (hw : w ∈ V) :
      stageComparisonMap inp P Lphi r hr k l (chiK.symm w) ∈
          (normalExpPD (I := I) Yl xl0).target ∧
        ContDiffAt Real ∞
          (fun u => chiL
            (stageComparisonMap inp P Lphi r hr k l (chiK.symm u))) w ∧
        ∀ j ≤ 1,
          mapDerivNorm j
            (fun u => chiL
              (stageComparisonMap inp P Lphi r hr k l (chiK.symm u)))
            id w ≤ (1 / 2 : Real) := by
    have hwMid : chiK.symm w ∈
        Lphi.hatSourceBall inp.decay P Rmid k := by
      let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      have hwB : chiK.symm w ∈ Bmid := hw.2.2
      change chiK.symm w ∈ Metric.closedBall Yk.basepoint Rmid
      apply Metric.ball_subset_closedBall
      simpa only [Bmid] using hwB
    with_unfolding_all
      exact hN k hk l hl alpha w (interior_subset hw.1) hw.1 hwMid
  have hmap : Set.MapsTo (fun w => F (c.symm w)) V d.source := by
    intro w hw
    have hout := (hjetAt w hw).1
    with_unfolding_all
      exact hout
  have hG : ContDiffOn Real ∞ (fun w => d (F (c.symm w))) V := by
    intro w hw
    have hout := (hjetAt w hw).2.1
    have hout' : ContDiffAt Real ∞ (fun u => d (F (c.symm u))) w := by
      with_unfolding_all
        exact hout
    exact hout'.contDiffWithinAt
  have hinv : ∀ w ∈ V,
      (fderiv Real (fun u => d (F (c.symm u))) w).IsInvertible := by
    intro w hw
    have hcd := (hjetAt w hw).2.1
    have hdiff : DifferentiableAt Real
        (fun u => chiL
          (stageComparisonMap inp P Lphi r hr k l (chiK.symm u))) w :=
      hcd.differentiableAt (by simp)
    have hneu := neumannOfDerivNorm hdiff ((hjetAt w hw).2.2 1 le_rfl)
    have hlt :
        ‖ContinuousLinearMap.id Real E -
          fderiv Real
            (fun u => chiL
              (stageComparisonMap inp P Lphi r hr k l (chiK.symm u))) w‖ <
            1 :=
      hneu.trans_lt (by norm_num)
    have hout := Coordinates.isInvertible_of_norm_id_sub_lt hlt
    with_unfolding_all
      exact hout
  exact Coordinates.isLocalDiffeomorphAt_of_coordinates c d hV hxc hcxV hmap hG hinv

theorem MetricCompactBase.exists_stage_jet_convergence
    (b : MetricCompactBase (I := I) X)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (r : Real) (hr : 0 ≤ r) :
    ∃ (inp : MetricCompactnessAssumptions (I := I) X)
        (L : NetLimitData inp.decay inp.D
          (properMetricsOfCompleteConnected (I := I) hcomplete hconn))
        (phi : Nat → Nat) (hphi : StrictMono phi)
        (U : LiveSlot L inp.pack r → Set E)
        (C0 C1 : LiveSlot L inp.pack r → Set E)
        (aInf : (alpha : LiveSlot L inp.pack r) →
          Fin (inp.pack.A r) → E → Real)
        (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
          InterSlot L inp.pack r alpha → E → E)
        (gInf : LiveSlot L inp.pack r →
          E → (E →L[Real] E →L[Real] Real)),
      let P := properMetricsOfCompleteConnected (I := I) hcomplete hconn
      HasStageJetConvergence inp P L hr phi hphi U C0 C1
        aInf Jinf Jbarinf gInf := by
  classical
  obtain ⟨aMin, haMin, inp, L, phi, hphi, U, C0, C1, aInf, Jinf,
      Jbarinf, q, δ, gInf, deltaInf, e, eInf, hAll⟩ :=
    b.exists_support_diag_fin hcomplete hconn r hr
  let P := properMetricsOfCompleteConnected (I := I) hcomplete hconn
  dsimp only at hAll
  obtain ⟨hdata, hAll⟩ := hAll
  obtain ⟨hstable, hAll⟩ := hAll
  obtain ⟨hphys, hAll⟩ := hAll
  obtain ⟨h8, hAll⟩ := hAll
  obtain ⟨_hradD, hAll⟩ := hAll
  obtain ⟨hradRatio, hAll⟩ := hAll
  obtain ⟨hqdata, hAll⟩ := hAll
  obtain ⟨hqWide, hAll⟩ := hAll
  obtain ⟨hqAcc, hAll⟩ := hAll
  obtain ⟨_herr, hAll⟩ := hAll
  obtain ⟨_hinvErr, hAll⟩ := hAll
  obtain ⟨hC1q, hAll⟩ := hAll
  obtain ⟨_hcenter, hAll⟩ := hAll
  obtain ⟨hmetric, hAll⟩ := hAll
  obtain ⟨hbranch, hAll⟩ := hAll
  obtain ⟨hscale, hAll⟩ := hAll
  obtain ⟨hpairFence, _hcap⟩ := hAll
  obtain ⟨W, PhiInf, rootRho, Phi3, hroot, hread, hjet⟩ :=
    hdata.exists_stage_tail inp aMin haMin hphys h8 hradRatio
      P L hstable hr phi hphi U C0 C1 aInf Jinf Jbarinf hcomplete hconn
      q δ hqdata hqAcc hC1q hbranch hscale deltaInf e eInf
      (fun alpha => (hpairFence alpha).1)
      (fun alpha n => (hpairFence alpha).2 n)
  obtain ⟨hgp, _hrad⟩ :=
    inp.exponential_scale_tails h8 hradRatio P L r
  have hgpPhi : ExponentialRadiusScaleTail (I := I) inp.decay inp.D P
      (L.subseq hphi) inp.pack r :=
    hgp.subseq inp.decay inp.D P L inp.pack r hphi
  have hbase : HasStageBaseTail (I := I) inp P L hr phi hphi := by
    dsimp only [HasStageBaseTail]
    filter_upwards [hgpPhi] with k hk
    intro l
    exact stageCompare_base inp P (L.subseq hphi) r hr k l
  have hmetric' : ∀ alpha : LiveSlot L inp.pack r,
      let Ralpha := L.rInf (alpha.1 : Nat) + 1
      let Ualpha := Metric.ball (0 : E)
        (inp.normalRadius.phaseRadius Ralpha)
      C1 alpha ⊆ Ualpha ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) Ualpha ∧
      MapCInfConvergenceOnCompacts Ualpha
        (fun n => normalCoordMetric (I := I)
          (X.obj ((L.subseq hphi).φ n))
          (seqCenterD inp.decay P (L.subseq hphi) n (alpha.1 : Nat)))
        (gInf alpha) ∧
      ∀ z ∈ Ualpha, ∀ v : E,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
          gInf alpha z v v ≤ 2 * ‖v‖ ^ 2 := by
    intro alpha
    dsimp only
    refine ⟨?_, hmetric alpha⟩
    have hqPos : 0 < (q alpha : Real) := by
      exact_mod_cast (hqdata alpha).1
    have hhalfSix : (q alpha : Real) / 2 < 6 * (q alpha : Real) := by
      linarith
    have hhalfPhase : (q alpha : Real) / 2 <
        inp.normalRadius.phaseRadius (L.rInf (alpha.1 : Nat) + 1) :=
      hhalfSix.trans (hqWide alpha)
    exact (hC1q alpha).trans (Metric.ball_subset_ball hhalfPhase.le)
  refine ⟨inp, L, phi, hphi, U, C0, C1, aInf, Jinf, Jbarinf, gInf, ?_⟩
  dsimp only [HasStageJetConvergence]
  exact ⟨hdata, hmetric', hjet, hbase⟩

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageComparison/Basic.lean ======
