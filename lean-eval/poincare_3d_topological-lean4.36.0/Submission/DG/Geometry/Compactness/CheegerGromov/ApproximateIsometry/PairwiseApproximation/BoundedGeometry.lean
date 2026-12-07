-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricDerivativeBounds/BoundedGeometry.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/StageJet.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/BoundedGeometry.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageConstruction/Seed.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageConstruction/Diagonal.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalCoordinates/Convergence.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalChart/MetricLimits.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageComparison/MetricLimits.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalChart/TransitionLimits.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Convergence/HigherRegularity.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageComparison/HigherRegularity.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageConstruction/RadiusTail.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/PairwiseApproximation/BoundedGeometry.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.InverseCovariantDerivativeComponents.BoundedGeometry
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricDerivativeBounds.StageJet
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.MappingControl.LocalDiffeomorphism
import Submission.DG.Geometry.Metric.Convergence.Metric.Tower
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Monotonicity
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.OfMetricDerivNorm
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.PairwiseApproximation.Basic
import Submission.DG.Geometry.Metric.Pullback.PartialDiffeomorph.CompactExtension
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.ChartFamily
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.StageComparison.Basic
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Construction.Support
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.DiagonalInverse.Branch
import Submission.DG.Geometry.Compactness.CheegerGromov.NormalCoordinates.DiagonalInverse.Convergence
import Submission.DG.Analysis.Calculus.Compactness.BilinearForm
import Submission.DG.Analysis.Calculus.MapConvergence.SmoothInverseOn
import Submission.DG.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalCoordinates.TransitionBounds
import Submission.DG.Geometry.Compactness.CheegerGromov.Gluing.CenterMap.Convergence.Support
import Submission.DG.Geometry.Compactness.CheegerGromov.ApproximateIsometry.InverseChartConvergence.StageJet

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricDerivativeBounds/BoundedGeometry.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Filter Topology
open Bundle Manifold
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.PDE.RicciFlow

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

local instance higherDualNormedAddCommGroup : NormedAddCommGroup (E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance higherDualNormedSpace : NormedSpace Real (E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace

local instance higherBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance higherBilinearNormedSpace :
    NormedSpace Real (E →L[Real] E →L[Real] Real) :=
  ContinuousLinearMap.toNormedSpace

theorem BoundedGeometryNormalChartData.cov_comp_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (Vmetric U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergenceOn (I := I) inp P L hr phi hphi
      d.chart Vmetric U C0 C1 aInf Jinf Jbarinf gInf)
    {R S : Real} (hRS : R < S) (hSr : S < r)
    (e : Module.Basis (Fin (Module.finrank Real E)) Real E)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    let Lphi := L.subseq hphi
    let A : LiveSlot L inp.pack r → Nat → Nat → E → E :=
      fun alpha k l z =>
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
        let chiK := d.chart (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
        let chiL := d.chart (Lphi.φ l)
          (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
        chiL.inv (stageComparisonMap inp P Lphi r hr k l
          (chiK.hom z) (chart := d.chart))
    let B : LiveSlot L inp.pack r → Nat →
        E → (E →L[Real] E →L[Real] Real) := fun alpha k =>
      d.chartMetric (Lphi.φ k)
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    let Q : LiveSlot L inp.pack r → Nat → Nat →
        E → (E →L[Real] E →L[Real] Real) := fun alpha k l z =>
      _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm
        (B alpha l (A alpha k l z), fderiv Real (A alpha k l) z)
    let Gamma : LiveSlot L inp.pack r → Nat → E →
        Fin (Module.finrank Real E) → Fin (Module.finrank Real E) →
          Fin (Module.finrank Real E) → Real := fun alpha k z i j m =>
      e.coord m
        (MetricKoszul.raisedKoszulOp
          (B alpha k z) (fderiv Real (B alpha k) z)
          (e i) (e j))
    let tower : (alpha : LiveSlot L inp.pack r) →
        (k l a : Nat) → E →
          (Fin (2 + a) → Fin (Module.finrank Real E)) → Real :=
      fun alpha k l a =>
        iterCovComp (I := 𝓘(Real, E))
          (fun i _ => e i) (Gamma alpha k)
          (fun z slots => (Q alpha k l z - B alpha k z)
            (e (slots 0)) (e (slots 1))) a
    ∃ eta : LiveSlot L inp.pack r → Real,
      (∀ alpha, 0 < eta alpha) ∧
      ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
        let Yk := X.obj (Lphi.φ k)
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
        ∀ y ∈ Lphi.hatSourceBall inp.decay P R k,
          ∃ (alpha : LiveSlot L inp.pack r) (z : E),
            (d.chart (Lphi.φ k)
              (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).hom z = y ∧
            Metric.closedBall z (eta alpha) ⊆ interior (C0 alpha) ∧
            ∀ a ≤ p, ∀ slots : Fin (2 + a) → Fin (Module.finrank Real E),
              |tower alpha k l a z slots| < eps := by
  classical
  dsimp only
  let Lphi := L.subseq hphi
  let A : LiveSlot L inp.pack r → Nat → Nat → E → E :=
    fun alpha k l z =>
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
      let chiK := d.chart (Lphi.φ k)
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
      let chiL := d.chart (Lphi.φ l)
        (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
      chiL.inv (stageComparisonMap inp P Lphi r hr k l
        (chiK.hom z) (chart := d.chart))
  let B : LiveSlot L inp.pack r → Nat →
      E → (E →L[Real] E →L[Real] Real) := fun alpha k =>
    d.chartMetric (Lphi.φ k)
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
  let Q : LiveSlot L inp.pack r → Nat → Nat →
      E → (E →L[Real] E →L[Real] Real) := fun alpha k l z =>
    _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm
      (B alpha l (A alpha k l z), fderiv Real (A alpha k l) z)
  let Gamma : LiveSlot L inp.pack r → Nat → E →
      Fin (Module.finrank Real E) → Fin (Module.finrank Real E) →
        Fin (Module.finrank Real E) → Real := fun alpha k z i j m =>
    e.coord m
      (MetricKoszul.raisedKoszulOp
        (B alpha k z) (fderiv Real (B alpha k) z)
        (e i) (e j))
  let tower : (alpha : LiveSlot L inp.pack r) →
      (k l a : Nat) → E →
        (Fin (2 + a) → Fin (Module.finrank Real E)) → Real :=
    fun alpha k l a =>
      iterCovComp (I := 𝓘(Real, E))
        (fun i _ => e i) (Gamma alpha k)
        (fun z slots => (Q alpha k l z - B alpha k z)
          (e (slots 0)) (e (slots 1))) a
  rcases hstage with ⟨hdata, hmetric, hjets, hbase⟩
  have hshape := hdata
  dsimp only [HasSupportedCenterMapConvergenceOn] at hshape
  rcases hshape with
    ⟨_hopen, _hU8, _hC0compact, _hC1compact, _hC01, _hC1U,
      _hconvex, _hzero, hbuffer, _hcore, _hgeom, _hrest⟩
  obtain ⟨eta, heta, hcover⟩ := hbuffer
  have hlocal : ∀ (alpha : LiveSlot L inp.pack r) (a : Fin (p + 1)),
      ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N, ∀ z : E,
        Metric.closedBall z (eta alpha) ⊆ interior (C0 alpha) →
        let Yk := X.obj (Lphi.φ k)
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
        let chiK := d.chart (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
        chiK.hom z ∈ Lphi.hatSourceBall inp.decay P R k →
          ∀ slots : Fin (2 + (a : Nat)) → Fin (Module.finrank Real E),
            |tower alpha k l a z slots| < eps := by
    intro alpha a
    obtain ⟨_hUopen, hC0compact, _hC1compact, hC01, hC1U⟩ :=
      hdata.core_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf alpha
    have hIntU : interior (C0 alpha) ⊆ U alpha :=
      interior_subset.trans (hC01.trans (interior_subset.trans hC1U))
    by_contra htail
    push Not at htail
    choose k hk l hl z hbuffer hrest using htail
    have hrest' : ∀ n,
        let Yk := X.obj (Lphi.φ (k n))
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : MetricSpace Yk.M := (P (Lphi.φ (k n))).ms
        let chiK := d.chart (Lphi.φ (k n))
          (seqCenterD inp.decay P Lphi (k n) (alpha.1 : Nat))
        chiK.hom (z n) ∈ Lphi.hatSourceBall inp.decay P R (k n) ∧
          ∃ slots : Fin (2 + (a : Nat)) → Fin (Module.finrank Real E),
            eps ≤ |tower alpha (k n) (l n) a (z n) slots| := by
      intro n
      have hn := hrest n
      dsimp only at hn ⊢
      push Not at hn
      exact hn
    have hsource : ∀ n,
        let Yk := X.obj (Lphi.φ (k n))
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : MetricSpace Yk.M := (P (Lphi.φ (k n))).ms
        (d.chart (Lphi.φ (k n))
          (seqCenterD inp.decay P Lphi (k n) (alpha.1 : Nat))).hom (z n) ∈
            Lphi.hatSourceBall inp.decay P R (k n) :=
      fun n => (hrest' n).1
    choose slots hbad using fun n => (hrest' n).2
    have hzC0 : ∀ n, z n ∈ C0 alpha := by
      intro n
      exact interior_subset (hbuffer n
        (Metric.mem_closedBall_self (heta alpha).le))
    obtain ⟨zInf, _hzInf, ψ, hψ, hzconv⟩ :=
      hC0compact.tendsto_subseq hzC0
    let kn : Nat → Nat := fun n => k (ψ n)
    let ln : Nat → Nat := fun n => l (ψ n)
    let zn : Nat → E := fun n => z (ψ n)
    let slotn : Nat → (Fin (2 + (a : Nat)) →
        Fin (Module.finrank Real E)) := fun n => slots (ψ n)
    have hkn : Tendsto kn atTop atTop :=
      (tendsto_atTop_mono hk tendsto_id).comp hψ.tendsto_atTop
    have hln : Tendsto ln atTop atTop :=
      (tendsto_atTop_mono hl tendsto_id).comp hψ.tendsto_atTop
    have hzn : Tendsto zn atTop (𝓝 zInf) := by
      change Tendsto (Function.comp z ψ) atTop (𝓝 zInf)
      exact hzconv
    have hbuffer' : ∀ n, Metric.closedBall (zn n) (eta alpha) ⊆
        interior (C0 alpha) := fun n => hbuffer (ψ n)
    have hsource' : ∀ n,
        let Yk := X.obj (Lphi.φ (kn n))
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
        (d.chart (Lphi.φ (kn n))
          (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).hom (zn n) ∈
            Lphi.hatSourceBall inp.decay P R (kn n) := by
      intro n
      simpa only [kn, zn, Lphi] using hsource (ψ n)
    obtain ⟨q, hq, hVopen, hVcompact, hVW, hWint, hstay⟩ :=
      d.source_stay inp P L hr phi hphi U C0 C1 aInf Jinf Jbarinf
        hdata alpha hRS (heta alpha) kn zn zInf hzn hbuffer' hsource'
    let V : Set E := Metric.ball zInf q
    let W : Set E := Metric.ball zInf (2 * q)
    have hstay' : ∀ᶠ n in atTop,
        let Yk := X.obj (Lphi.φ (kn n))
        letI : TopologicalSpace Yk.M := Yk.topology
        letI : ChartedSpace H Yk.M := Yk.charted
        letI : IsManifold I ∞ Yk.M := Yk.smooth
        letI : T2Space Yk.M := Yk.t2
        letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
        letI : MetricSpace Yk.M := (P (Lphi.φ (kn n))).ms
        Set.MapsTo
          (d.chart (Lphi.φ (kn n))
            (seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat))).hom
          W (Lphi.hatSourceBall inp.decay P S (kn n)) := by
      simpa only [V, W, Lphi] using hstay
    have hQconv : MapCInfConvergenceOnCompacts V
        (fun n => Q alpha (kn n) (ln n)) (gInf alpha) := by
      have hraw := HasStageJetConvergenceOn.pb_convergence (I := I) inp P L hr phi hphi
        d.chart Vmetric U C0 C1 aInf Jinf Jbarinf gInf
        ⟨hdata, hmetric, hjets, hbase⟩ S hSr alpha V W
        hVopen hVcompact hVW hWint kn ln hkn hln hstay'
      with_unfolding_all
        exact hraw
    let D : Set E := interior (C0 alpha)
    have hDopen : IsOpen D := isOpen_interior
    obtain ⟨hC1V, hgInf, hBconv, hgEquiv⟩ := hmetric alpha
    have hDVmetric : D ⊆ Vmetric alpha :=
      interior_subset.trans (hC01.trans (interior_subset.trans hC1V))
    have hWD : W ⊆ D := hWint
    have hVD : V ⊆ D := subset_closure.trans (hVW.trans hWD)
    have hclosureD : closure V ⊆ D := hVW.trans hWD
    have hVU : V ⊆ U alpha := hVD.trans hIntU
    have hGconvD : MapCInfConvergenceOnCompacts D
        (fun n => B alpha (kn n)) (gInf alpha) := by
      intro K hK hKD p'
      exact (hBconv.comp_tendsto_atTop hkn) K hK
        (hKD.trans hDVmetric) p'
    have hGconvV : MapCInfConvergenceOnCompacts V
        (fun n => B alpha (kn n)) (gInf alpha) := by
      intro K hK hKV p'
      exact hGconvD K hK (hKV.trans hVD) p'
    have hBcd : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞)
        (B alpha (kn n)) V := by
      intro n
      let Yk := X.obj (Lphi.φ (kn n))
      let : TopologicalSpace Yk.M := Yk.topology
      let : ChartedSpace H Yk.M := Yk.charted
      let : IsManifold I ∞ Yk.M := Yk.smooth
      let : T2Space Yk.M := Yk.t2
      let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      let ck := seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat)
      let chiK := d.chart (Lphi.φ (kn n)) ck
      obtain ⟨hRad, _hmap⟩ :=
        hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf
          (kn n) alpha
      have hsmooth := chiK.metric_cont_diff_on Yk.metric hVopen
        (chiK.smooth_to.mono (hVU.trans hRad))
      simpa only [B, BoundedGeometryNormalChartData.chartMetric, Yk, ck, chiK, Lphi] using hsmooth
    have hBco : ∀ n z, z ∈ V → IsCoercive (B alpha (kn n) z) := by
      intro n z hz
      let Yk := X.obj (Lphi.φ (kn n))
      let : TopologicalSpace Yk.M := Yk.topology
      let : ChartedSpace H Yk.M := Yk.charted
      let : IsManifold I ∞ Yk.M := Yk.smooth
      let : T2Space Yk.M := Yk.t2
      let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      let ck := seqCenterD inp.decay P Lphi (kn n) (alpha.1 : Nat)
      let chiK := d.chart (Lphi.φ (kn n)) ck
      obtain ⟨hRad, _hmap⟩ :=
        hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf
          (kn n) alpha
      have hEquiv : chiK.MetricEquivOn Yk.metric (U alpha) := by
        intro w hw v
        exact d.metric_equiv (Lphi.φ (kn n)) ck w (hRad hw) v
      simpa only [B, BoundedGeometryNormalChartData.chartMetric, Yk, ck, chiK, Lphi] using
        hEquiv.coercive Yk.metric (hVU hz)
    have hgInfV : ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) V :=
      hgInf.mono (hVD.trans hDVmetric)
    have hgInfCo : ∀ z, z ∈ V → IsCoercive (gInf alpha z) := by
      intro z hz
      refine ⟨1 / 2, by norm_num, ?_⟩
      intro v
      simpa only [pow_two, mul_assoc] using
        (hgEquiv z (hDVmetric (hVD hz)) v).1
    obtain ⟨rho, hrho, hthick⟩ :=
      hVcompact.exists_cthickening_subset_open hDopen hclosureD
    have hAconvW : MapCInfConvergenceOnCompacts W
        (fun n => A alpha (kn n) (ln n)) id := by
      simpa only [A, Lphi] using
        HasStageJetConvergenceOn.chart_convergence (I := I) inp P L hr phi hphi
          d.chart Vmetric U C0 C1 aInf Jinf Jbarinf gInf
          ⟨hdata, hmetric, hjets, hbase⟩ S hSr alpha W hWint
          kn ln hkn hln hstay'
    obtain ⟨Nclose, hNclose⟩ :=
      hAconvW (closure V) hVcompact hVW 0 (rho / 2) (by positivity)
    obtain ⟨Njet, hNjet⟩ := hjets S hSr 0 1 (by norm_num)
    have hgood : ∀ᶠ n in atTop,
        ContDiffOn Real (∞ : WithTop ℕ∞) (A alpha (kn n) (ln n)) V ∧
        Set.MapsTo (A alpha (kn n) (ln n)) V D ∧
        ContDiffOn Real (∞ : WithTop ℕ∞) (B alpha (ln n)) D := by
      filter_upwards [hkn.eventually_ge_atTop Njet,
        hln.eventually_ge_atTop Njet, hstay',
        eventually_atTop.2 ⟨Nclose, hNclose⟩] with n hnk hnl hsrc hclose
      have hAcd : ContDiffOn Real (∞ : WithTop ℕ∞)
          (A alpha (kn n) (ln n)) V := by
        intro z hzV
        have hzW : z ∈ W := hVW (subset_closure hzV)
        have hzInt : z ∈ interior (C0 alpha) := hWint hzW
        have hjet := hNjet (kn n) hnk (ln n) hnl alpha z
          (interior_subset hzInt)
        have hsrcz := hsrc hzW
        simpa only [A, Lphi] using (hjet hzInt hsrcz).2.1.contDiffWithinAt
      have hAmap : Set.MapsTo (A alpha (kn n) (ln n)) V D := by
        intro z hzV
        have hzClosure : z ∈ closure V := subset_closure hzV
        have hzero := hclose 0 le_rfl z hzClosure
        have hdist : dist (A alpha (kn n) (ln n) z) z ≤ rho / 2 := by
          simpa only [mapDerivNorm, norm_iteratedFDeriv_zero, id_eq,
            dist_eq_norm, A, Lphi] using hzero
        have hdistRho : dist (A alpha (kn n) (ln n) z) z < rho := by
          linarith
        exact hthick (Metric.mem_cthickening_of_dist_le
          (A alpha (kn n) (ln n) z) z rho
          (closure V) hzClosure hdistRho.le)
      have hBtarget : ContDiffOn Real (∞ : WithTop ℕ∞)
          (B alpha (ln n)) D := by
        let Yl := X.obj (Lphi.φ (ln n))
        let : TopologicalSpace Yl.M := Yl.topology
        let : ChartedSpace H Yl.M := Yl.charted
        let : IsManifold I ∞ Yl.M := Yl.smooth
        let : T2Space Yl.M := Yl.t2
        let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
        let cl := seqCenterD inp.decay P Lphi (ln n) (alpha.1 : Nat)
        let chiL := d.chart (Lphi.φ (ln n)) cl
        obtain ⟨hRad, _hmap⟩ :=
          hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf
            (ln n) alpha
        have hsmooth := chiL.metric_cont_diff_on Yl.metric hDopen
          (chiL.smooth_to.mono (hIntU.trans hRad))
        simpa only [B, BoundedGeometryNormalChartData.chartMetric, Yl, cl, chiL, Lphi] using hsmooth
      exact ⟨hAcd, hAmap, hBtarget⟩
    obtain ⟨Nsm, hNsm⟩ := eventually_atTop.mp hgood
    have hQsmooth : ∀ n, Nsm ≤ n →
        ContDiffOn Real (∞ : WithTop ℕ∞)
          (Q alpha (kn n) (ln n)) V := by
      intro n hn
      have hBAc : ContDiffOn Real (∞ : WithTop ℕ∞)
          (fun z => B alpha (ln n) (A alpha (kn n) (ln n) z)) V := by
        simpa only [Function.comp_def] using
          ContDiffOn.comp (hNsm n hn).2.2 (hNsm n hn).1 (hNsm n hn).2.1
      have hDAc : ContDiffOn Real (∞ : WithTop ℕ∞)
          (fun z => fderiv Real (A alpha (kn n) (ln n)) z) V := by
        intro z hz
        exact ((((hNsm n hn).1).contDiffAt (hVopen.mem_nhds hz)).fderiv_right
          (m := (∞ : WithTop ℕ∞)) (by simp)).contDiffWithinAt
      have hpull :=
        (_root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm.contDiff
          (E := E) (F := E)).comp_contDiffOn (hBAc.prodMk hDAc)
      with_unfolding_all
        exact hpull
    let Qp : Nat → E → (E →L[Real] E →L[Real] Real) := fun n =>
      if Nsm ≤ n then Q alpha (kn n) (ln n) else gInf alpha
    have hQpconv : MapCInfConvergenceOnCompacts V Qp (gInf alpha) := by
      apply hQconv.congr_eventually hVopen
      · filter_upwards [eventually_atTop.2 ⟨Nsm, fun n hn => hn⟩] with n hn
        intro z _hz
        simp only [Qp, ite_eq_left hn]
      · exact Set.eqOn_refl (gInf alpha) V
    have hQpcd : ∀ n, ContDiffOn Real (∞ : WithTop ℕ∞) (Qp n) V := by
      intro n
      by_cases hn : Nsm ≤ n
      · simpa only [Qp, ite_eq_left hn] using hQsmooth n hn
      · simpa only [Qp, ite_eq_right hn] using hgInfV
    have htower := metric_tower_convergence hVopen e
      (fun n => B alpha (kn n)) Qp (gInf alpha)
      hGconvV hQpconv hBcd hQpcd hgInfV hBco hgInfCo (a : Nat)
    let K : Set E := Metric.closedBall zInf (q / 2)
    have hKcompact : IsCompact K := isCompact_closedBall zInf (q / 2)
    have hKV : K ⊆ V := Metric.closedBall_subset_ball (by linarith)
    obtain ⟨Ntower, hNtower⟩ :=
      htower K hKcompact hKV 0 (eps / 2) (by positivity)
    obtain ⟨Nz, hNz⟩ := Metric.tendsto_atTop.1 hzn (q / 2) (by positivity)
    let n := max (max Ntower Nz) Nsm
    have hnTower : Ntower ≤ n :=
      (le_max_left Ntower Nz).trans (le_max_left _ _)
    have hnZ : Nz ≤ n :=
      (le_max_right Ntower Nz).trans (le_max_left _ _)
    have hnSm : Nsm ≤ n := le_max_right _ _
    have hznK : zn n ∈ K := by
      change dist (zn n) zInf ≤ q / 2
      exact (hNz n hnZ).le
    have hnorm :
        ‖iterCovComp (I := 𝓘(Real, E))
          (fun i _ => e i)
          (fun z i j m =>
            e.coord m
              (MetricKoszul.raisedKoszulOp
                (B alpha (kn n) z) (fderiv Real (B alpha (kn n)) z)
                (e i) (e j)))
          (fun z (slots : Fin 2 → Fin (Module.finrank Real E)) =>
            (Qp n z - B alpha (kn n) z)
            (e (slots 0)) (e (slots 1)))
          (a : Nat) (zn n)‖ ≤ eps / 2 := by
      have hraw := hNtower n hnTower 0 le_rfl (zn n) hznK
      simp only [mapDerivNorm, norm_iteratedFDeriv_zero] at hraw
      rw [show (fun _ : Fin (2 + (a : Nat)) →
        Fin (Module.finrank Real E) => (0 : Real)) = 0 by rfl, sub_zero] at hraw
      exact hraw
    have hcomponent :
        ‖tower alpha (kn n) (ln n) a (zn n) (slotn n)‖ ≤ eps / 2 := by
      have hpi := (norm_le_pi_norm
        (iterCovComp (I := 𝓘(Real, E))
          (fun i _ => e i)
          (fun z i j m =>
            e.coord m
              (MetricKoszul.raisedKoszulOp
                (B alpha (kn n) z) (fderiv Real (B alpha (kn n)) z)
                (e i) (e j)))
          (fun z (slots : Fin 2 → Fin (Module.finrank Real E)) =>
            (Qp n z - B alpha (kn n) z)
            (e (slots 0)) (e (slots 1)))
          (a : Nat) (zn n)) (slotn n)).trans hnorm
      simpa only [Qp, ite_eq_left hnSm, tower, Gamma] using hpi
    have hsmall :
        |tower alpha (kn n) (ln n) a (zn n) (slotn n)| < eps := by
      have habs :
          |tower alpha (kn n) (ln n) a (zn n) (slotn n)| ≤ eps / 2 := by
        simpa only [Real.norm_eq_abs] using hcomponent
      linarith
    have hbadn := hbad (ψ n)
    have hbadn' :
        eps ≤ |tower alpha (kn n) (ln n) a (zn n) (slotn n)| := by
      simpa only [kn, ln, zn, slotn] using hbadn
    exact (not_lt_of_ge hbadn') hsmall
  choose Naa hNaa using hlocal
  let := Fintype.ofFinite (LiveSlot L inp.pack r)
  let Nalpha : LiveSlot L inp.pack r → Nat := fun alpha =>
    Finset.univ.sup (fun a : Fin (p + 1) => Naa alpha a)
  refine ⟨eta, heta, Finset.univ.sup Nalpha, ?_⟩
  intro k hk l hl
  let Yk := X.obj (Lphi.φ k)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
  intro y hy
  have hyBig : y ∈ Lphi.hatSourceBall inp.decay P r k :=
    cball_subset_of_le (hRS.trans hSr).le hy
  obtain ⟨alpha, z, hzy, hzbuffer⟩ := hcover k y hyBig
  let chiK := d.chart (Lphi.φ k)
    (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
  have hzy' : chiK.hom z = y := by
    with_unfolding_all
      exact hzy
  have hzSource : chiK.hom z ∈ Lphi.hatSourceBall inp.decay P R k := by
    simpa only [hzy'] using hy
  have hAlpha : Nalpha alpha ≤ Finset.univ.sup Nalpha :=
    Finset.le_sup (f := Nalpha) (Finset.mem_univ alpha)
  have hkAlpha : Nalpha alpha ≤ k := hAlpha.trans hk
  have hlAlpha : Nalpha alpha ≤ l := hAlpha.trans hl
  refine ⟨alpha, z, hzy', hzbuffer, ?_⟩
  intro a ha slots
  let afin : Fin (p + 1) := ⟨a, Nat.lt_succ_iff.mpr ha⟩
  have hAfin : Naa alpha afin ≤ Nalpha alpha :=
    Finset.le_sup (f := fun b : Fin (p + 1) => Naa alpha b)
      (Finset.mem_univ afin)
  have hkAfin : Naa alpha afin ≤ k := hAfin.trans hkAlpha
  have hlAfin : Naa alpha afin ≤ l := hAfin.trans hlAlpha
  simpa only [chiK, Yk, Lphi, afin] using
    hNaa alpha afin k hkAfin l hlAfin z hzbuffer hzSource slots

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem chart_norm_eq
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) {x : M}
    (c : NormalBallChart (I := I) x) :
    letI : LocallyCompactSpace c.ball := c.ball.2.locallyCompactSpace
    letI : SigmaCompactSpace c.ball := inferInstance
    ∀ (G : SmoothRiemannianMetric I M) (a : Nat) (z : c.ball),
      metricDerivNorm (I := 𝓘(Real, E)) a
          (c.localMetric G) (c.localMetric g) (c.localMetric g) z =
        metricDerivNorm (I := I) a G g g (c.hom (z : E)) := by
  let : LocallyCompactSpace c.ball := c.ball.2.locallyCompactSpace
  let : SigmaCompactSpace c.ball := inferInstance
  let : SigmaCompactSpace c.image := by
    apply isSigmaCompact_univ_iff.mp
    have hrange : Set.range (c.ballDiffeo : c.ball → c.image) = Set.univ :=
      Set.range_eq_univ.mpr c.ballDiffeo.surjective
    rw [← hrange]
    exact isSigmaCompact_range c.ballDiffeo.continuous
  intro G a z
  unfold NormalBallChart.localMetric
  rw [metricDerivNorm_pullbackCross (I := 𝓘(Real, E)) (J := I)]
  rw [metricDerivNorm_restrictOpen (I := I) G g g]
  congr 1

private noncomputable def flatApproximationModelMetric :
    SmoothRiemannianMetric 𝓘(Real, E) E where
  inner := (riemannianMetricVectorSpace E).inner
  symm := (riemannianMetricVectorSpace E).symm
  pos := (riemannianMetricVectorSpace E).pos
  isVonNBounded := (riemannianMetricVectorSpace E).isVonNBounded
  contMDiff := (riemannianMetricVectorSpace E).contMDiff.of_le le_top

omit [CompleteSpace E] [NeZero (Module.finrank Real E)] [I.Boundaryless] in
private theorem normalBallLocalMetric_inner_model
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) {x : M}
    (c : NormalBallChart (I := I) x) (z : c.ball) (u v : E) :
    (c.localMetric g).inner z
        (show TangentSpace (modelWithCornersSelf Real E) z from u)
        (show TangentSpace (modelWithCornersSelf Real E) z from v) =
      c.metric g z u v := by
  have hu :
      (tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) z).symm u =
        (show TangentSpace (modelWithCornersSelf Real E) z from u) := by
    apply (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real E) z).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    with_unfolding_all
      rfl
  have hv :
      (tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) z).symm v =
        (show TangentSpace (modelWithCornersSelf Real E) z from v) := by
    apply (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real E) z).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    with_unfolding_all
      rfl
  have hinner := c.localMetric_inner g z u v
  rw [hu, hv] at hinner
  exact hinner

omit [NeZero (Module.finrank Real E)] in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] in
private theorem chart_pull_coeff
    {Mk Ml : Type u}
    [TopologicalSpace Mk] [ChartedSpace H Mk] [IsManifold I ∞ Mk]
    [TopologicalSpace Ml] [ChartedSpace H Ml] [IsManifold I ∞ Ml]
    (gl : SmoothRiemannianMetric I Ml)
    {ck0 : Mk} {cl0 : Ml}
    (ck : NormalBallChart (I := I) ck0)
    (cl : NormalBallChart (I := I) cl0)
    (F : Mk → Ml) (G : SmoothRiemannianMetric I Mk)
    (z : E) (hz : z ∈ Metric.ball (0 : E) ck.radius)
    (htarget : F (ck.hom z) ∈ cl.restrictBall.target)
    (hF : MDifferentiableAt I I F (ck.hom z))
    (hG : ∀ v w : TangentSpace I (ck.hom z),
      G.inner (ck.hom z) v w =
        gl.inner (F (ck.hom z))
          (mfderiv I I F (ck.hom z) v)
          (mfderiv I I F (ck.hom z) w))
    (u v : E) :
    let A : E → E := fun q ↦ cl.inv (F (ck.hom q))
    ck.metric G z u v =
      _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm
        (cl.metric gl (A z), fderiv Real A z) u v := by
  let A : E → E := fun q ↦ cl.inv (F (ck.hom q))
  dsimp only
  have hzK : z ∈ ck.hom.source := ck.ball_subset hz
  have hK : MDifferentiableAt 𝓘(Real, E) I ck.hom z :=
    ((ck.hom.contMDiffOn_toFun.mdifferentiableOn one_ne_zero z hzK).mdifferentiableAt
      (ck.hom.open_source.mem_nhds hzK))
  have hFK : MDifferentiableAt 𝓘(Real, E) I (F ∘ ck.hom) z :=
    hF.comp z hK
  have hLinv : MDifferentiableAt I 𝓘(Real, E) cl.inv (F (ck.hom z)) := by
    have hraw :=
      ((cl.restrictBall.symm.contMDiffOn_toFun.mdifferentiableOn
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
        (F (ck.hom z)) htarget).mdifferentiableAt
          (cl.restrictBall.open_target.mem_nhds htarget))
    with_unfolding_all
      exact hraw
  have hA : MDifferentiableAt 𝓘(Real, E) 𝓘(Real, E) A z := by
    exact (hLinv.comp z hFK).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => rfl)
  have hzL : A z ∈ cl.restrictBall.source := by
    have hraw := cl.restrictBall.map_target htarget
    with_unfolding_all
      exact hraw
  have hL : MDifferentiableAt 𝓘(Real, E) I cl.hom (A z) :=
    ((cl.hom.contMDiffOn_toFun.mdifferentiableOn one_ne_zero
      (A z) (cl.ball_subset (by
        simpa only [NormalBallChart.restrict_ball_source] using hzL))).mdifferentiableAt
        (cl.hom.open_source.mem_nhds
          (cl.ball_subset (by
            simpa only [NormalBallChart.restrict_ball_source] using hzL))))
  have hnear : ∀ᶠ q in nhds z, F (ck.hom q) ∈ cl.restrictBall.target :=
    hFK.continuousAt.eventually (cl.restrictBall.open_target.mem_nhds htarget)
  have heq : cl.hom ∘ A =ᶠ[nhds z] F ∘ ck.hom := by
    filter_upwards [hnear] with q hq
    change cl.hom (cl.inv (F (ck.hom q))) = F (ck.hom q)
    exact cl.restrictBall.right_inv hq
  have hcomp :
      (mfderiv 𝓘(Real, E) I cl.hom (A z)).comp
          (fderiv Real A z) =
        (mfderiv I I F (ck.hom z)).comp
          (mfderiv 𝓘(Real, E) I ck.hom z) := by
    have hderiv := Filter.EventuallyEq.mfderiv_eq
      (I := 𝓘(Real, E)) (I' := I) heq
    rw [mfderiv_comp z hL hA, mfderiv_comp z hF hK] at hderiv
    rw [mfderiv_eq_fderiv] at hderiv
    convert hderiv using 1 ; with_unfolding_all rfl
  have hbase : cl.hom (A z) = F (ck.hom z) := heq.self_of_nhds
  have hu := DFunLike.congr_fun hcomp u
  have hv := DFunLike.congr_fun hcomp v
  rw [ck.metric_apply G, hG]
  rw [_root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm_apply]
  rw [cl.metric_apply gl, hbase]
  exact congrArg₂
    (fun a b ↦ gl.inner (F (ck.hom z)) a b) hu.symm hv.symm

omit [NeZero (Module.finrank Real E)] in
omit [I.Boundaryless] in
private theorem chart_local_norm_le
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) {x : M}
    (c : NormalBallChart (I := I) x) :
    letI : LocallyCompactSpace c.ball := c.ball.2.locallyCompactSpace
    letI : SigmaCompactSpace c.ball := inferInstance
    ∀ (V : TopologicalSpace.Opens E) [T2Space V]
      (hVc : V ≤ c.ball) {z0 : E} (cut : ContDiffBump z0)
      (G : SmoothRiemannianMetric I M)
      (Q B : E → (E →L[Real] E →L[Real] Real))
      (a : Nat) (z : V) {bnd : Real},
      (∀ w ∈ V, cut w = 1) →
      tsupport (cut : E → Real) ⊆ (c.ball : Set E) →
      ContDiffOn Real (∞ : WithTop ℕ∞) B V →
      0 ≤ bnd →
      (∀ w : V, ∀ u v : E,
        ((c.localMetric G).restrictOpenOfSubset
          (I := 𝓘(Real, E)) hVc).inner w u v = Q (w : E) u v) →
      (∀ w : V, ∀ u v : E,
        ((c.localMetric g).restrictOpenOfSubset
          (I := 𝓘(Real, E)) hVc).inner w u v = B (w : E) u v) →
      (∀ w : E, w ∈ V → IsCoercive (B w)) →
      (∀ v : E,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ B (z : E) v v ∧
          B (z : E) v v ≤ 2 * ‖v‖ ^ 2) →
      (let e := (stdOrthonormalBasis Real E).toBasis
       let Gamma := fun w i j m ↦ e.coord m
         (MetricKoszul.raisedKoszulOp (B w) (fderiv Real B w)
           (e i) (e j))
       let base := fun w (slots : Fin 2 → Fin (Module.finrank Real E)) ↦
         (Q w - B w) (e (slots 0)) (e (slots 1))
       ∀ q : Nat, ∀ w : V,
         ∀ slots : Fin (2 + q) → Fin (Module.finrank Real E),
           MDifferentiableAt 𝓘(Real, E) 𝓘(Real, Real)
             (fun y : E ↦ iterCovComp (I := 𝓘(Real, E))
               (fun i _ ↦ e i) Gamma base q y slots) (w : E)) →
      (let e := (stdOrthonormalBasis Real E).toBasis
       let Gamma := fun w i j m ↦ e.coord m
         (MetricKoszul.raisedKoszulOp (B w) (fderiv Real B w)
           (e i) (e j))
       let base := fun w (slots : Fin 2 → Fin (Module.finrank Real E)) ↦
         (Q w - B w) (e (slots 0)) (e (slots 1))
       ∀ slots : Fin (2 + a) → Fin (Module.finrank Real E),
         |iterCovComp (I := 𝓘(Real, E)) (fun i _ ↦ e i)
            Gamma base a (z : E) slots| ≤ bnd) →
      metricDerivNorm (I := 𝓘(Real, E)) a
          ((c.localMetric G).restrictOpenOfSubset
            (I := 𝓘(Real, E)) hVc)
          ((c.localMetric g).restrictOpenOfSubset
            (I := 𝓘(Real, E)) hVc)
          ((c.localMetric g).restrictOpenOfSubset
            (I := 𝓘(Real, E)) hVc) z ≤
        Real.sqrt (2 ^ (2 + a)) *
          (Real.sqrt
            (Fintype.card
              (Fin (2 + a) → Fin (Module.finrank Real E)) : Real) * bnd) := by
  let : LocallyCompactSpace c.ball := c.ball.2.locallyCompactSpace
  let : SigmaCompactSpace c.ball := inferInstance
  intro V _ hVc z0 cut G Q B a z bnd
    hcut_one hcut_support hBcd hbnd hQ hB hco hequiv hdiff hcomp
  classical
  let e : Module.Basis (Fin (Module.finrank Real E)) Real E :=
    (stdOrthonormalBasis Real E).toBasis
  let Gamma := fun w i j m ↦ e.coord m
    (MetricKoszul.raisedKoszulOp (B w) (fderiv Real B w)
      (e i) (e j))
  let base := fun w (slots : Fin 2 → Fin (Module.finrank Real E)) ↦
    (Q w - B w) (e (slots 0)) (e (slots 1))
  let Gv := (c.localMetric G).restrictOpenOfSubset
    (I := 𝓘(Real, E)) hVc
  let gv := (c.localMetric g).restrictOpenOfSubset
    (I := 𝓘(Real, E)) hVc
  have hequivV : ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gv.inner z v v ∧
        gv.inner z v v ≤ 2 * ‖v‖ ^ 2 := by
    intro v
    rw [hB z v v]
    exact hequiv v
  apply metricDerivNorm_le_of_iterCovComp_le V Gv gv a z hbnd hequivV
  intro slots
  let frame : Fin (Module.finrank Real E) →
      (w : V) → TangentSpace 𝓘(Real, E) w := fun i _ ↦ e i
  let hframe : IsLocalFrameOn 𝓘(Real, E) E (1 : WithTop ℕ∞)
      frame Set.univ := constantBasis_isLocalFrameOn V e
  have hcut_smooth : ContMDiff 𝓘(Real, E) 𝓘(Real, Real) ∞
      (cut : E → Real) := cut.contDiff.contMDiff
  have hcut_range : ∀ w : E, cut w ∈ Set.Icc (0 : Real) 1 :=
    fun w ↦ ⟨cut.nonneg, cut.le_one⟩
  let gTot : SmoothRiemannianMetric 𝓘(Real, E) E :=
    (flatApproximationModelMetric (E := E)).bumpExtendOpen c.ball (c.localMetric g)
      (cut : E → Real) hcut_smooth hcut_range hcut_support
  have hgv : gv =
      gTot.restrictOpen (I := 𝓘(Real, E)) V := by
    apply SmoothRiemannianMetric.ext_inner
    intro w u v
    rw [SmoothRiemannianMetric.restrictOpen_inner]
    change (c.localMetric g).inner
        (TopologicalSpace.Opens.inclusion hVc w) u v =
      gTot.inner (w : E) u v
    symm
    simpa only [gTot] using
      bumpExtendOpen_eq_gU_on (I := 𝓘(Real, E))
        (flatApproximationModelMetric (E := E)) c.ball (c.localMetric g)
        (cut : E → Real) hcut_smooth hcut_range hcut_support
        (V : Set E) hcut_one hVc (w : E) w.2 u v
  have hchrEq :
      (fun w ↦ Tensor.Coordinates.christoffelSymbolInFrame
        (Geometry.Connection.leviCivitaConnectionOfMetric
          (I := 𝓘(Real, E)) gv) frame hframe w) =
        fun (w : V) ↦ Gamma (w : E) := by
    funext w i j m
    have hfield : DifferentialGeometry.Geometry.Curvature.restrictOpenTangentField
        (I := 𝓘(Real, E)) V
        (fun y : E ↦ (constantModelVectorFieldSection (E := E) (e j)) y) =
          fun y : V ↦ (show TangentSpace 𝓘(Real, E) y from e j) := by
      funext y
      rw [DifferentialGeometry.Geometry.Curvature.restrictOpenTangentField_apply]
      with_unfolding_all
        rfl
    have hres := DifferentialGeometry.Geometry.Curvature.metricCov_restrictOpen_globalSection
      (I := 𝓘(Real, E)) gTot V
      (constantModelVectorFieldSection (E := E) (e j)) w (e i)
    rw [hfield] at hres
    have hres' :
        ((Geometry.Connection.leviCivitaConnectionOfMetric
            (I := 𝓘(Real, E)) gv (frame j) w) (e i)) =
          ((Geometry.Connection.leviCivitaConnectionOfMetric
            (I := 𝓘(Real, E)) gTot (fun _ : E ↦ e j) (w : E)) (e i)) := by
      rw [hgv]
      have hconst : (fun y : E => (constantModelVectorFieldSection (E := E) (e j)) y) =
          fun _ : E => e j := by
        funext y
        with_unfolding_all
          rfl
      rw [hconst] at hres
      simpa only [DifferentialGeometry.Geometry.Curvature.metricCov, frame] using hres
    have hEq :
        (fun y : E ↦ gTot.inner y) =ᶠ[nhds (w : E)] B := by
      filter_upwards [V.2.mem_nhds w.2] with y hy
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro v
      calc
        gTot.inner y u v =
            (c.localMetric g).inner
              (TopologicalSpace.Opens.inclusion hVc ⟨y, hy⟩) u v := by
          simpa only [gTot] using
            bumpExtendOpen_eq_gU_on (I := 𝓘(Real, E))
              (flatApproximationModelMetric (E := E)) c.ball (c.localMetric g)
              (cut : E → Real) hcut_smooth hcut_range hcut_support
              (V : Set E) hcut_one hVc y hy u v
        _ = B y u v := hB ⟨y, hy⟩ u v
    have hBdiff : DifferentiableAt Real B (w : E) :=
      ((hBcd.contDiffAt (V.2.mem_nhds w.2)).differentiableAt (by simp))
    have hcov :
        ((Geometry.Connection.leviCivitaConnectionOfMetric
            (I := 𝓘(Real, E)) gv (frame j) w) (frame i w)) =
          MetricKoszul.koszulVec (hco (w : E) w.2)
            (fderiv Real B (w : E)) (e i) (e j) := by
      rw [hres']
      exact Geometry.Connection.const_cov_eq_nhds
        gTot B hEq hBdiff (hco (w : E) w.2) (e i) (e j)
    have hbasis : hframe.toBasisAt (Set.mem_univ w) = e := by
      ext q
      rw [hframe.toBasisAt_coe]
      with_unfolding_all
        rfl
    change hframe.coeff m w _ = _
    rw [hcov]
    simp only [IsLocalFrameOn.coeff, Set.mem_univ, dite_true, hbasis]
    exact congrArg (e.coord m)
      (MetricKoszul.raisedKoszulOp_eq (hco (w : E) w.2)
        (fderiv Real B (w : E)) (e i) (e j)).symm
  have hbaseEq :
      frameComp0S (I := 𝓘(Real, E))
          (Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) Gv -
            Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) gv) frame =
        fun (w : V) ↦ base (w : E) := by
    funext w s
    change Gv.inner w (e (s 0)) (e (s 1)) -
        gv.inner w (e (s 0)) (e (s 1)) =
      (Q (w : E) - B (w : E)) (e (s 0)) (e (s 1))
    rw [hQ w (e (s 0)) (e (s 1)), hB w (e (s 0)) (e (s 1))]
    rfl
  have hres := DifferentialGeometry.PDE.RicciFlow.iterCovComp_restrict
    V (fun i ↦ e i) Gamma base hdiff a z slots
  calc
    |iterCovComp (I := 𝓘(Real, E)) (M := V)
        (fun i _ ↦ (stdOrthonormalBasis Real E).toBasis i)
        (fun w ↦ Tensor.Coordinates.christoffelSymbolInFrame
          (Geometry.Connection.leviCivitaConnectionOfMetric
            (I := 𝓘(Real, E)) gv)
          (fun i (_ : V) ↦ (stdOrthonormalBasis Real E).toBasis i)
          (constantBasis_isLocalFrameOn V
            (stdOrthonormalBasis Real E).toBasis) w)
        (frameComp0S (I := 𝓘(Real, E))
          (Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) Gv -
            Tensor0SBundle.metricTensorField (I := 𝓘(Real, E)) gv)
          (fun i (_ : V) ↦ (stdOrthonormalBasis Real E).toBasis i))
        a z slots| =
      |iterCovComp (I := 𝓘(Real, E)) (M := V)
        (fun i _ ↦ e i) (fun w ↦ Gamma (w : E))
        (fun w ↦ base (w : E)) a z slots| := by
          simp only [e, frame, hchrEq, hbaseEq]
    _ = |iterCovComp (I := 𝓘(Real, E)) (fun i _ ↦ e i)
        Gamma base a (z : E) slots| := congrArg abs hres
    _ ≤ bnd := by simpa only [e, Gamma, base] using hcomp slots

theorem BoundedGeometryNormalChartData.fwd_norm_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (Vmetric U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergenceOn (I := I) inp P L hr phi hphi
      d.chart Vmetric U C0 C1 aInf Jinf Jbarinf gInf)
    {R S : Real} (hRS : R < S) (hSr : S < r)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : SigmaCompactSpace Yk.M := Yk.sigmaCompact
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : SigmaCompactSpace Yl.M := Yl.sigmaCompact
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      let F := stageComparisonMap inp P Lphi r hr k l
        (chart := d.chart)
      ∀ (G : SmoothRiemannianMetric I Yk.M),
        (∀ y ∈ Lphi.hatSourceBall inp.decay P S k,
          ∀ v w : TangentSpace I y,
            G.inner y v w =
              Yl.metric.inner (F y) (mfderiv I I F y v)
                (mfderiv I I F y w)) →
        ∀ a ≤ p, ∀ y ∈ Lphi.hatSourceBall inp.decay P R k,
          metricDerivNorm (I := I) a G Yk.metric Yk.metric y ≤ eps := by
  classical
  let e : Module.Basis (Fin (Module.finrank Real E)) Real E :=
    (stdOrthonormalBasis Real E).toBasis
  let fac : Fin (p + 1) → Real := fun a ↦
    Real.sqrt (2 ^ (2 + (a : Nat))) *
      Real.sqrt
        (Fintype.card
          (Fin (2 + (a : Nat)) → Fin (Module.finrank Real E)) : Real)
  let Cmax : Real := Finset.univ.sup' Finset.univ_nonempty fac
  have hfac_nonneg : ∀ a, 0 ≤ fac a := by
    intro a
    dsimp only [fac]
    positivity
  have hfac_le : ∀ a, fac a ≤ Cmax := by
    intro a
    exact Finset.le_sup' fac (Finset.mem_univ a)
  have hCmax_nonneg : 0 ≤ Cmax := by
    let a0 : Fin (p + 1) := ⟨0, Nat.zero_lt_succ p⟩
    exact (hfac_nonneg a0).trans (hfac_le a0)
  let epsComp := eps / (Cmax + 1)
  have hden : 0 < Cmax + 1 := by linarith
  have hepsComp : 0 < epsComp := div_pos heps hden
  have hbudget : ∀ a, fac a * epsComp ≤ eps := by
    intro a
    refine (mul_le_mul_of_nonneg_right (hfac_le a) hepsComp.le).trans ?_
    dsimp only [epsComp]
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  obtain ⟨eta, heta, Ncomp, hcomp⟩ :=
    d.cov_comp_tail inp P L hr phi hphi
      Vmetric U C0 C1 aInf Jinf Jbarinf gInf hstage
      hRS hSr e p epsComp hepsComp
  obtain ⟨Njet, hjet⟩ := hstage.2.2.1 S hSr 0 1 (by norm_num)
  obtain ⟨Nloc, hloc⟩ :=
    hstage.hloc_tail inp P L hr phi hphi d.chart
      Vmetric U C0 C1 aInf Jinf Jbarinf gInf S hSr
  refine ⟨max Ncomp (max Njet Nloc), ?_⟩
  intro k hk l hl
  dsimp only
  let Lphi := L.subseq hphi
  let Yk := X.obj (Lphi.φ k)
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : SigmaCompactSpace Yk.M := Yk.sigmaCompact
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : SigmaCompactSpace Yl.M := Yl.sigmaCompact
  let : T2Space Yl.M := Yl.t2
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let F := stageComparisonMap inp P Lphi r hr k l
    (chart := d.chart)
  have hkComp : Ncomp ≤ k := (Nat.le_max_left _ _).trans hk
  have hlComp : Ncomp ≤ l := (Nat.le_max_left _ _).trans hl
  have hkJet : Njet ≤ k :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right Ncomp _).trans hk)
  have hlJet : Njet ≤ l :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right Ncomp _).trans hl)
  have hkLocal : Nloc ≤ k :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right Ncomp _).trans hk)
  have hlLocal : Nloc ≤ l :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right Ncomp _).trans hl)
  have hjetKL := hjet k hkJet l hlJet
  have hlocKL := hloc k hkLocal l hlLocal
  intro G hG a ha y hy
  obtain ⟨alpha, z, hzy, hbuffer, hcompZ⟩ :=
    hcomp k hkComp l hlComp y hy
  rcases hstage with ⟨hdata, _hmetric, _hjets, _hbase⟩
  let ck := seqCenterD inp.decay P Lphi k (alpha.1 : Nat)
  let cl := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let chiK := d.chart (Lphi.φ k) ck
  let chiL := d.chart (Lphi.φ l) cl
  let A : E → E := fun q ↦ chiL.inv (F (chiK.hom q))
  let B : E → (E →L[Real] E →L[Real] Real) :=
    d.chartMetric (Lphi.φ k) ck
  let BL : E → (E →L[Real] E →L[Real] Real) :=
    d.chartMetric (Lphi.φ l) cl
  let Q : E → (E →L[Real] E →L[Real] Real) := fun q ↦
    _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm
      (BL (A q), fderiv Real A q)
  obtain ⟨_hUopen, _hC0compact, _hC1compact, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨hRadK, _hmapK⟩ :=
    hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf
      k alpha
  let Bmid : Set Yk.M := Metric.ball Yk.basepoint S
  have hBopen : IsOpen Bmid := by
    have hb :
        @IsOpen Yk.M
          (P (Lphi.φ k)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          Bmid := Metric.isOpen_ball
    rw [ProperMetricOn.top_eq Yk (P (Lphi.φ k))] at hb
    exact hb
  let Vset : Set E :=
    Metric.ball z (eta alpha / 2) ∩
      (chiK.restrictBall.source ∩ chiK.restrictBall ⁻¹' Bmid)
  have hVopen : IsOpen Vset := by
    dsimp only [Vset]
    exact Metric.isOpen_ball.inter
      (chiK.restrictBall.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
        chiK.restrictBall.open_source hBopen)
  let V : TopologicalSpace.Opens E := ⟨Vset, hVopen⟩
  let : SigmaCompactSpace V :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(Real, E) V.isOpen)
  have hzInt : z ∈ interior (C0 alpha) :=
    hbuffer (Metric.mem_closedBall_self (heta alpha).le)
  have hzU : z ∈ U alpha :=
    hC1U (interior_subset (hC01 (interior_subset hzInt)))
  have hzBall : z ∈ Metric.ball (0 : E) chiK.radius := hRadK hzU
  have hyBmid : y ∈ Bmid := by
    exact Metric.closedBall_subset_ball hRS
      (by simpa only [Bmid, NetLimitData.hatSourceBall, Yk] using hy)
  have hzV : z ∈ V := by
    refine ⟨Metric.mem_ball_self (by linarith [heta alpha]), ?_⟩
    refine ⟨?_, ?_⟩
    · simpa only [NormalBallChart.restrict_ball_source] using hzBall
    · change chiK.restrictBall z ∈ Bmid
      rw [NormalBallChart.restrict_ball_apply, hzy]
      exact hyBmid
  have hVclosed : ∀ w : V, (w : E) ∈ Metric.closedBall z (eta alpha) := by
    intro w
    have hw : dist (w : E) z < eta alpha / 2 := by
      simpa only [V, Vset, Metric.mem_ball] using w.2.1
    rw [Metric.mem_closedBall]
    linarith [heta alpha]
  have hVint : ∀ w : V, (w : E) ∈ interior (C0 alpha) :=
    fun w ↦ hbuffer (hVclosed w)
  have hVU : ∀ w : V, (w : E) ∈ U alpha := by
    intro w
    exact hC1U (interior_subset (hC01 (interior_subset (hVint w))))
  have hVc : V ≤ chiK.ball := by
    intro w hw
    exact hRadK (hVU ⟨w, hw⟩)
  have hsourceS (w : V) :
      chiK.hom (w : E) ∈ Lphi.hatSourceBall inp.decay P S k := by
    have hwBmid : chiK.restrictBall (w : E) ∈ Bmid := w.2.2.2
    rw [NormalBallChart.restrict_ball_apply] at hwBmid
    exact Metric.ball_subset_closedBall
      (by simpa only [Bmid] using hwBmid)
  have hjetAt (w : V) :
      F (chiK.hom (w : E)) ∈ chiL.restrictBall.target ∧
        ContDiffAt Real ∞ A (w : E) := by
    have hout := hjetKL alpha (w : E) (interior_subset (hVint w))
      (hVint w) (hsourceS w)
    simpa only [A, F, chiK, chiL, ck, cl, Yk, Yl, Lphi] using
      ⟨hout.1, hout.2.1⟩
  have hQcoeff : ∀ (w : V) (u v : E),
      ((chiK.localMetric G).restrictOpenOfSubset
        (I := 𝓘(Real, E)) hVc).inner w u v =
        Q (w : E) u v := by
    intro w u v
    have hFdiff : MDifferentiableAt I I F (chiK.hom (w : E)) :=
      (hlocKL ⟨chiK.hom (w : E), hsourceS w⟩).mdifferentiableAt (by simp)
    have hmetricEq : ∀ v' w' : TangentSpace I (chiK.hom (w : E)),
        G.inner (chiK.hom (w : E)) v' w' =
          Yl.metric.inner (F (chiK.hom (w : E)))
            (mfderiv I I F (chiK.hom (w : E)) v')
            (mfderiv I I F (chiK.hom (w : E)) w') :=
      hG _ (hsourceS w)
    change (chiK.localMetric G).inner
        (TopologicalSpace.Opens.inclusion hVc w) u v = Q (w : E) u v
    rw [normalBallLocalMetric_inner_model]
    have hout := chart_pull_coeff (I := I) Yl.metric chiK chiL F G
      (w : E) (hVc w.2) (hjetAt w).1 hFdiff hmetricEq u v
    simpa only [Q, BL, A, BoundedGeometryNormalChartData.chartMetric] using hout
  have hBcoeff : ∀ (w : V) (u v : E),
      ((chiK.localMetric Yk.metric).restrictOpenOfSubset
        (I := 𝓘(Real, E)) hVc).inner w u v =
        B (w : E) u v := by
    intro w u v
    change (chiK.localMetric Yk.metric).inner
        (TopologicalSpace.Opens.inclusion hVc w) u v = B (w : E) u v
    rw [normalBallLocalMetric_inner_model]
    rfl
  have hBco : ∀ w : E, w ∈ V → IsCoercive (B w) := by
    intro w hw
    have hEquiv : chiK.MetricEquivOn Yk.metric (U alpha) := by
      intro q hq v
      exact d.metric_equiv (Lphi.φ k) ck q (hRadK hq) v
    simpa only [B, BoundedGeometryNormalChartData.chartMetric, chiK, ck, Yk, Lphi] using
      hEquiv.coercive Yk.metric (hVU ⟨w, hw⟩)
  have hequiv : ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ B z v v ∧
        B z v v ≤ 2 * ‖v‖ ^ 2 := by
    intro v
    simpa only [B, BoundedGeometryNormalChartData.chartMetric, chiK, ck, Yk, Lphi] using
      d.metric_equiv (Lphi.φ k) ck z hzBall v
  have hBcd : ContDiffOn Real (∞ : WithTop ℕ∞) B V := by
    have hsmooth := chiK.metric_cont_diff_on Yk.metric hVopen
      (chiK.smooth_to.mono hVc)
    with_unfolding_all
      exact hsmooth
  have hAcd : ContDiffOn Real (∞ : WithTop ℕ∞) A V := by
    intro w hw
    exact (hjetAt ⟨w, hw⟩).2.contDiffWithinAt
  have hAmap : Set.MapsTo A V chiL.ball := by
    intro w hw
    have hout := chiL.restrictBall.map_target (hjetAt ⟨w, hw⟩).1
    with_unfolding_all
      exact hout
  have hBLcd : ContDiffOn Real (∞ : WithTop ℕ∞) BL chiL.ball := by
    have hsmooth := chiL.metric_cont_diff_on Yl.metric Metric.isOpen_ball
      chiL.smooth_to
    with_unfolding_all
      exact hsmooth
  have hBAcd : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun w ↦ BL (A w)) V := by
    simpa only [Function.comp_def] using hBLcd.comp hAcd hAmap
  have hDAcd : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun w ↦ fderiv Real A w) V := by
    intro w hw
    exact (((hAcd.contDiffAt (hVopen.mem_nhds hw)).fderiv_right
      (m := (∞ : WithTop ℕ∞)) (by simp)).contDiffWithinAt)
  have hQcd : ContDiffOn Real (∞ : WithTop ℕ∞) Q V := by
    have hpull :=
      (_root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm.contDiff
        (E := E) (F := E)).comp_contDiffOn (hBAcd.prodMk hDAcd)
    with_unfolding_all
      exact hpull
  let Gamma := fun w i j m ↦ e.coord m
    (MetricKoszul.raisedKoszulOp (B w) (fderiv Real B w)
      (e i) (e j))
  let base := fun w (slots : Fin 2 → Fin (Module.finrank Real E)) ↦
    (Q w - B w) (e (slots 0)) (e (slots 1))
  have hdiff : ∀ q : Nat, ∀ w : V,
      ∀ slots : Fin (2 + q) → Fin (Module.finrank Real E),
        MDifferentiableAt 𝓘(Real, E) 𝓘(Real, Real)
          (fun y : E ↦ iterCovComp (I := 𝓘(Real, E))
            (fun i _ ↦ e i) Gamma base q y slots) (w : E) := by
    simpa only [Gamma, base] using
      metric_iterCovComp_mdifferentiableAt V e B Q hBcd hQcd hBco
  have hcompLe : ∀ slots : Fin (2 + a) → Fin (Module.finrank Real E),
      |iterCovComp (I := 𝓘(Real, E)) (fun i _ ↦ e i)
          Gamma base a z slots| ≤ epsComp := by
    intro slots
    have hraw := (hcompZ a ha slots).le
    simpa only [Gamma, base, B, BL, Q, A, chiK, chiL, F, ck, cl,
      BoundedGeometryNormalChartData.chartMetric, Yk, Yl, Lphi] using hraw
  let cut : ContDiffBump z :=
    { rIn := eta alpha / 2
      rOut := eta alpha
      rIn_pos := by linarith [heta alpha]
      rIn_lt_rOut := by linarith [heta alpha] }
  have hcut_one : ∀ w ∈ V, cut w = 1 := by
    intro w hw
    apply cut.one_of_mem_closedBall
    change w ∈ Metric.closedBall z (eta alpha / 2)
    exact Metric.ball_subset_closedBall hw.1
  have hcut_support :
      tsupport (cut : E → Real) ⊆ (chiK.ball : Set E) := by
    rw [cut.tsupport_eq]
    change Metric.closedBall z (eta alpha) ⊆ (chiK.ball : Set E)
    exact hbuffer.trans fun q hq ↦
      hRadK (hC1U (interior_subset (hC01 (interior_subset hq))))
  let zV : V := ⟨z, hzV⟩
  have hlocal := chart_local_norm_le (I := I) Yk.metric chiK
    V hVc cut G Q B a zV hcut_one hcut_support hBcd
    hepsComp.le hQcoeff hBcoeff hBco hequiv hdiff hcompLe
  let : LocallyCompactSpace chiK.ball := chiK.ball.2.locallyCompactSpace
  let : SigmaCompactSpace chiK.ball := inferInstance
  let zK : chiK.ball := TopologicalSpace.Opens.inclusion hVc zV
  have hpoint : chiK.hom (zK : E) = y := by
    simpa only [zK, zV] using hzy
  calc
    metricDerivNorm (I := I) a G Yk.metric Yk.metric y =
        metricDerivNorm (I := I) a G Yk.metric Yk.metric
          (chiK.hom (zK : E)) :=
      congrArg (fun q ↦ metricDerivNorm (I := I) a
        G Yk.metric Yk.metric q) hpoint.symm
    _ = metricDerivNorm (I := 𝓘(Real, E)) a
          (chiK.localMetric G) (chiK.localMetric Yk.metric)
          (chiK.localMetric Yk.metric) zK :=
      (chart_norm_eq (I := I) Yk.metric chiK G a zK).symm
    _ = metricDerivNorm (I := 𝓘(Real, E)) a
          ((chiK.localMetric G).restrictOpenOfSubset
            (I := 𝓘(Real, E)) hVc)
          ((chiK.localMetric Yk.metric).restrictOpenOfSubset
            (I := 𝓘(Real, E)) hVc)
          ((chiK.localMetric Yk.metric).restrictOpenOfSubset
            (I := 𝓘(Real, E)) hVc) zV :=
      (metricDerivNorm_flat (I := 𝓘(Real, E)) hVc
        (chiK.localMetric G) (chiK.localMetric Yk.metric)
        (chiK.localMetric Yk.metric) a zV).symm
    _ ≤ Real.sqrt (2 ^ (2 + a)) *
          (Real.sqrt
            (Fintype.card
              (Fin (2 + a) → Fin (Module.finrank Real E)) : Real) * epsComp) :=
      hlocal
    _ ≤ eps := by
      let afin : Fin (p + 1) := ⟨a, Nat.lt_succ_iff.mpr ha⟩
      simpa only [fac, afin, mul_assoc] using hbudget afin

theorem BoundedGeometryNormalChartData.inv_norm_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (hcomplete : ∀ j, MetricComplete (I := I) (X.obj j))
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (Vmetric U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergenceOn (I := I) inp P L hr phi hphi
      d.chart Vmetric U C0 C1 aInf Jinf Jbarinf gInf)
    {R S T Vrad : Real} (hRS : R < S) (hST : S < T)
    (hroom : T + (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 < Vrad)
    (hVr : Vrad < r)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : SigmaCompactSpace Yk.M := Yk.sigmaCompact
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      letI : Nonempty Yk.M := ⟨Yk.basepoint⟩
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : SigmaCompactSpace Yl.M := Yl.sigmaCompact
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      letI : MetricSpace Yl.M := (P (Lphi.φ l)).ms
      let F := stageComparisonMap inp P Lphi r hr k l
        (chart := d.chart)
      let Hinv := Function.invFunOn F (Metric.ball Yk.basepoint T)
      ∀ (G : SmoothRiemannianMetric I Yl.M),
        (∀ y ∈ F '' Lphi.hatSourceBall inp.decay P S k,
          ∀ v w : TangentSpace I y,
            G.inner y v w =
              Yk.metric.inner (Hinv y) (mfderiv I I Hinv y v)
                (mfderiv I I Hinv y w)) →
        ∀ a ≤ p, ∀ y ∈ F '' Lphi.hatSourceBall inp.decay P R k,
          metricDerivNorm (I := I) a G Yl.metric Yl.metric y ≤ eps := by
  classical
  let e : Module.Basis (Fin (Module.finrank Real E)) Real E :=
    (stdOrthonormalBasis Real E).toBasis
  let fac : Fin (p + 1) → Real := fun a ↦
    Real.sqrt (2 ^ (2 + (a : Nat))) *
      Real.sqrt
        (Fintype.card
          (Fin (2 + (a : Nat)) → Fin (Module.finrank Real E)) : Real)
  let Cmax : Real := Finset.univ.sup' Finset.univ_nonempty fac
  have hfac_nonneg : ∀ a, 0 ≤ fac a := by
    intro a
    dsimp only [fac]
    positivity
  have hfac_le : ∀ a, fac a ≤ Cmax := by
    intro a
    exact Finset.le_sup' fac (Finset.mem_univ a)
  have hCmax_nonneg : 0 ≤ Cmax := by
    let a0 : Fin (p + 1) := ⟨0, Nat.zero_lt_succ p⟩
    exact (hfac_nonneg a0).trans (hfac_le a0)
  let epsComp := eps / (Cmax + 1)
  have hden : 0 < Cmax + 1 := by linarith
  have hepsComp : 0 < epsComp := div_pos heps hden
  have hbudget : ∀ a, fac a * epsComp ≤ eps := by
    intro a
    refine (mul_le_mul_of_nonneg_right (hfac_le a) hepsComp.le).trans ?_
    dsimp only [epsComp]
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  have hgap : 0 ≤
      (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 :=
    mul_nonneg (by positivity) (inp.decay.lambda_pos inp.divisor_pos 0).le
  have hTr : T < r := by linarith
  have hSr : S < r := hST.trans hTr
  obtain ⟨eta, heta, Ncomp, hcomp⟩ :=
    d.inv_cov_comp_tail inp P L hr phi hphi hcomplete hconn
      Vmetric U C0 C1 aInf Jinf Jbarinf gInf hstage
      hRS hST hroom hVr e p epsComp hepsComp
  have hmove : ∀ alpha : LiveSlot L inp.pack r,
      HasStageJetTail (I := I) inp P L hr phi hphi C0 S 0
        (eta alpha / 2) (chart := d.chart) := by
    intro alpha
    exact hstage.2.2.1 S hSr 0 (eta alpha / 2)
      (div_pos (heta alpha) (by norm_num))
  choose Nmove hNmove using hmove
  let := Fintype.ofFinite (LiveSlot L inp.pack r)
  let NmoveAll : Nat := Finset.univ.sup Nmove
  obtain ⟨Nloc, hloc⟩ :=
    hstage.hloc_tail inp P L hr phi hphi d.chart
      Vmetric U C0 C1 aInf Jinf Jbarinf gInf T hTr
  obtain ⟨Ninj, hinj⟩ :=
    d.inj_tail inp P L hr phi hphi hcomplete hconn
      Vmetric U C0 C1 aInf Jinf Jbarinf gInf hstage
      T Vrad hroom hVr
  let N := max Ncomp (max Nloc (max Ninj NmoveAll))
  refine ⟨N, ?_⟩
  intro k hk l hl
  dsimp only
  let Lphi := L.subseq hphi
  let Yk := X.obj (Lphi.φ k)
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : SigmaCompactSpace Yk.M := Yk.sigmaCompact
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
  let : Nonempty Yk.M := ⟨Yk.basepoint⟩
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : SigmaCompactSpace Yl.M := Yl.sigmaCompact
  let : T2Space Yl.M := Yl.t2
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let : MetricSpace Yl.M := (P (Lphi.φ l)).ms
  let F := stageComparisonMap inp P Lphi r hr k l
    (chart := d.chart)
  let Hinv := Function.invFunOn F (Metric.ball Yk.basepoint T)
  have hkComp : Ncomp ≤ k := by dsimp only [N] at hk; omega
  have hlComp : Ncomp ≤ l := by dsimp only [N] at hl; omega
  have hkLocal : Nloc ≤ k := by dsimp only [N] at hk; omega
  have hlLocal : Nloc ≤ l := by dsimp only [N] at hl; omega
  have hkInj : Ninj ≤ k := by dsimp only [N] at hk; omega
  have hlInj : Ninj ≤ l := by dsimp only [N] at hl; omega
  have hmoveLe (alpha : LiveSlot L inp.pack r) : Nmove alpha ≤ NmoveAll :=
    Finset.le_sup (f := Nmove) (Finset.mem_univ alpha)
  have hlocKL := hloc k hkLocal l hlLocal
  have hinjKL := hinj k hkInj l hlInj
  intro G hG a ha q hq
  rcases hq with ⟨y, hy, rfl⟩
  obtain ⟨alpha, z, hzy, hbuffer, hcompZ⟩ :=
    hcomp k hkComp l hlComp y hy
  rcases hstage with ⟨hdata, _hmetric, _hjets, _hbase⟩
  let ck := seqCenterD inp.decay P Lphi k (alpha.1 : Nat)
  let cl := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let chiK := d.chart (Lphi.φ k) ck
  let chiL := d.chart (Lphi.φ l) cl
  let A : E → E := fun w => chiL.inv (F (chiK.hom w))
  let Grev : E → E := fun w => chiK.inv (Hinv (chiL.hom w))
  let BK : E → (E →L[Real] E →L[Real] Real) :=
    d.chartMetric (Lphi.φ k) ck
  let BL : E → (E →L[Real] E →L[Real] Real) :=
    d.chartMetric (Lphi.φ l) cl
  let Q : E → (E →L[Real] E →L[Real] Real) := fun w =>
    _root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm
      (BK (Grev w), fderiv Real Grev w)
  have hzInt : z ∈ interior (C0 alpha) :=
    hbuffer (Metric.mem_closedBall_self (heta alpha).le)
  have hyS : chiK.hom z ∈
      Lphi.hatSourceBall inp.decay P S k := by
    have hzy' : chiK.hom z = y := by
      simpa only [chiK, ck, Yk, Lphi] using hzy
    rw [hzy']
    exact cball_subset_of_le hRS.le hy
  have hkMove : Nmove alpha ≤ k :=
    (hmoveLe alpha).trans (by dsimp only [N] at hk; omega)
  have hlMove : Nmove alpha ≤ l :=
    (hmoveLe alpha).trans (by dsimp only [N] at hl; omega)
  have hjetZraw := hNmove alpha k hkMove l hlMove alpha z
    (interior_subset hzInt) hzInt hyS
  have hjetZ :
      F (chiK.hom z) ∈ chiL.restrictBall.target ∧
        ContDiffAt Real ∞ A z ∧
        ∀ j ≤ 0, mapDerivNorm j A id z ≤ eta alpha / 2 := by
    simpa only [A, F, chiK, chiL, ck, cl, Yk, Yl, Lphi] using hjetZraw
  have hAzDist : dist (A z) z ≤ eta alpha / 2 := by
    have hraw := hjetZ.2.2 0 le_rfl
    simpa only [mapDerivNorm, norm_iteratedFDeriv_zero, id_eq,
      dist_eq_norm] using hraw
  have hAzInt : A z ∈ interior (C0 alpha) := by
    apply hbuffer
    change dist (A z) z ≤ eta alpha
    linarith [heta alpha]
  obtain ⟨_hUopen, _hC0compact, _hC1compact, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf alpha
  obtain ⟨hRadK, _hmapK⟩ :=
    hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf
      k alpha
  obtain ⟨hRadL, _hmapL⟩ :=
    hdata.geom_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf
      l alpha
  have hzU : z ∈ U alpha :=
    hC1U (interior_subset (hC01 (interior_subset hzInt)))
  have hzBall : z ∈ Metric.ball (0 : E) chiK.radius := hRadK hzU
  have hBallOpen : IsOpen (Metric.ball Yk.basepoint T) := by
    have hb :
        @IsOpen Yk.M
          (P (Lphi.φ k)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (Metric.ball Yk.basepoint T) := Metric.isOpen_ball
    rw [ProperMetricOn.top_eq Yk (P (Lphi.φ k))] at hb
    exact hb
  have hlocBall : IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞) F
      (Metric.ball Yk.basepoint T) := by
    rintro ⟨x, hx⟩
    exact hlocKL ⟨x, Metric.ball_subset_closedBall hx⟩
  have hinjBall : Set.InjOn F (Metric.ball Yk.basepoint T) :=
    hinjKL.mono Metric.ball_subset_closedBall
  obtain ⟨Phi, hPhiSource, hPhiTarget, hPhiEq⟩ :=
    exists_partial_diffeomorph_of_is_local_diffeomorph_on_inj_on hlocBall hBallOpen hinjBall
  have hsymmEq : Set.EqOn (Phi.symm : Yl.M → Yk.M) Hinv Phi.target := by
    intro q hq
    rw [hPhiTarget] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    have hPhix : (Phi : Yk.M → Yl.M) x = F x := hPhiEq hx
    have hleft : (Phi.symm : Yl.M → Yk.M) (F x) = x := by
      rw [← hPhix]
      exact Phi.toPartialEquiv.left_inv (by rw [hPhiSource]; exact hx)
    have hinv : Hinv (F x) = x :=
      hinjBall.leftInvOn_invFunOn hx
    rw [hleft, hinv]
  have hBallSOpen : IsOpen (Metric.ball Yk.basepoint S) := by
    have hb :
        @IsOpen Yk.M
          (P (Lphi.φ k)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (Metric.ball Yk.basepoint S) := Metric.isOpen_ball
    rw [ProperMetricOn.top_eq Yk (P (Lphi.φ k))] at hb
    exact hb
  have hBallSsub : Metric.ball Yk.basepoint S ⊆ Phi.source := by
    rw [hPhiSource]
    exact Metric.ball_subset_ball hST.le
  have hImageOpen : IsOpen ((Phi : Yk.M → Yl.M) ''
      Metric.ball Yk.basepoint S) :=
    Phi.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      hBallSOpen hBallSsub
  let Wphi : Set Yl.M :=
    (Phi : Yk.M → Yl.M) '' Metric.ball Yk.basepoint S ∩
      (Phi.target ∩
        (Phi.symm : Yl.M → Yk.M) ⁻¹' chiK.restrictBall.target)
  have hWphiOpen : IsOpen Wphi := by
    dsimp only [Wphi]
    exact hImageOpen.inter
      (Phi.symm.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
        Phi.open_target chiK.restrictBall.open_target)
  let Wcoord : Set E :=
    chiL.restrictBall.source ∩ chiL.restrictBall ⁻¹' Wphi
  have hWcoordOpen : IsOpen Wcoord := by
    dsimp only [Wcoord]
    exact chiL.restrictBall.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
      chiL.restrictBall.open_source hWphiOpen
  let Vset : Set E :=
    Metric.ball (A z) (eta alpha / 4) ∩
      (interior (C0 alpha) ∩ Wcoord)
  have hVopen : IsOpen Vset :=
    Metric.isOpen_ball.inter (isOpen_interior.inter hWcoordOpen)
  let V : TopologicalSpace.Opens E := ⟨Vset, hVopen⟩
  let : SigmaCompactSpace V :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(Real, E) V.isOpen)
  have hySopen : y ∈ Metric.ball Yk.basepoint S := by
    have hyR : dist y Yk.basepoint ≤ R := by
      exact Metric.mem_closedBall.mp
        (by simpa only [NetLimitData.hatSourceBall, Yk] using hy)
    rw [Metric.mem_ball]
    exact hyR.trans_lt hRS
  have hPhiY : (Phi : Yk.M → Yl.M) y = F y :=
    hPhiEq (Metric.ball_subset_ball hST.le hySopen)
  have hPhiSymmY : (Phi.symm : Yl.M → Yk.M) (F y) = y := by
    rw [← hPhiY]
    exact Phi.toPartialEquiv.left_inv (hBallSsub hySopen)
  have hdecode : chiL.hom (A z) = F y := by
    have hzy' : chiK.hom z = y := by
      simpa only [chiK, ck, Yk, Lphi] using hzy
    change chiL.hom (chiL.inv (F (chiK.hom z))) = F y
    rw [hzy']
    have hright :=
      chiL.restrictBall.right_inv (by simpa only [hzy'] using hjetZ.1)
    with_unfolding_all
      exact hright
  have hyKtarget : y ∈ chiK.restrictBall.target := by
    refine ⟨z, ?_, ?_⟩
    · with_unfolding_all
        exact hzBall
    · simpa only [NormalBallChart.restrict_ball_apply] using hzy
  have hAzV : A z ∈ V := by
    refine ⟨Metric.mem_ball_self (by linarith [heta alpha]), hAzInt, ?_⟩
    have hAzSource : A z ∈ chiL.restrictBall.source :=
      chiL.restrictBall.map_target hjetZ.1
    refine ⟨hAzSource, ?_⟩
    change chiL.restrictBall (A z) ∈ Wphi
    rw [NormalBallChart.restrict_ball_apply, hdecode]
    refine ⟨⟨y, hySopen, hPhiY⟩, ?_, ?_⟩
    · rw [hPhiTarget]
      exact ⟨y, Metric.ball_subset_ball hST.le hySopen, rfl⟩
    · change Phi.symm (F y) ∈ chiK.restrictBall.target
      rw [hPhiSymmY]
      exact hyKtarget
  have hVc : V ≤ chiL.ball := by
    intro w hw
    with_unfolding_all
      exact hw.2.2.1
  have hImageEq : (Phi : Yk.M → Yl.M) '' Metric.ball Yk.basepoint S =
      F '' Metric.ball Yk.basepoint S :=
    Set.EqOn.image_eq (fun x hx =>
      hPhiEq (Metric.ball_subset_ball hST.le hx))
  have hHcdOn : ContMDiffOn I I ∞ Hinv Phi.target :=
    Phi.symm.contMDiffOn_toFun.congr
      (fun q hq => (hsymmEq hq).symm)
  let Gaux : E → E := fun w =>
    chiK.restrictBall.symm (Phi.symm (chiL.restrictBall w))
  have hauxMD : ContMDiffOn 𝓘(Real, E) 𝓘(Real, E) ∞ Gaux V := by
    have h1 := chiL.restrictBall.contMDiffOn_toFun.mono
      (fun (w : E) (hw : w ∈ (V : Set E)) => hw.2.2.1)
    have h2 := Phi.symm.contMDiffOn_toFun.comp h1
      (fun (w : E) (hw : w ∈ (V : Set E)) => hw.2.2.2.2.1)
    have h3 := chiK.restrictBall.symm.contMDiffOn_toFun.comp h2
      (fun (w : E) (hw : w ∈ (V : Set E)) => hw.2.2.2.2.2)
    exact h3.congr (fun w _ ↦ rfl)
  have hauxEq : Set.EqOn Gaux Grev V := by
    intro w hw
    have heq := hsymmEq hw.2.2.2.2.1
    have hcongr := congrArg chiK.inv heq
    with_unfolding_all
      exact hcongr
  have hGrevcd : ContDiffOn Real (∞ : WithTop ℕ∞) Grev V := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hauxMD.congr (fun w hw => (hauxEq hw).symm)
  have hGrevMap : Set.MapsTo Grev V chiK.ball := by
    intro w hw
    rw [← hauxEq hw]
    have hout := chiK.restrictBall.map_target hw.2.2.2.2.2
    with_unfolding_all
      exact hout
  have hQcoeff : ∀ (w : V) (u v : E),
      ((chiL.localMetric G).restrictOpenOfSubset
        (I := 𝓘(Real, E)) hVc).inner w u v =
        Q (w : E) u v := by
    intro w u v
    have hPhiTarget : chiL.hom (w : E) ∈ Phi.target := by
      simpa only [NormalBallChart.restrict_ball_apply] using
        w.2.2.2.2.2.1
    have hInvTarget :
        Hinv (chiL.hom (w : E)) ∈ chiK.restrictBall.target := by
      have hmem := w.2.2.2.2.2.2
      rw [NormalBallChart.restrict_ball_apply] at hmem
      change Phi.symm (chiL.hom (w : E)) ∈
        chiK.restrictBall.target at hmem
      rw [hsymmEq hPhiTarget] at hmem
      exact hmem
    have hHdiff : MDifferentiableAt I I Hinv (chiL.hom (w : E)) := by
      have hraw := (hHcdOn.contMDiffAt
        (Phi.open_target.mem_nhds hPhiTarget)).mdifferentiableAt (by simp)
      exact hraw
    have hstageBall : chiL.hom (w : E) ∈
        F '' Metric.ball Yk.basepoint S := by
      have hraw := w.2.2.2.2.1
      rw [hImageEq] at hraw
      simpa only [NormalBallChart.restrict_ball_apply] using hraw
    have hstageClosed : chiL.hom (w : E) ∈
        F '' Lphi.hatSourceBall inp.decay P S k := by
      apply Set.image_mono _ hstageBall
      intro x hx
      simpa only [NetLimitData.hatSourceBall, Yk] using
        Metric.ball_subset_closedBall hx
    have hmetricEq :
        ∀ v' w' : TangentSpace I (chiL.hom (w : E)),
          G.inner (chiL.hom (w : E)) v' w' =
            Yk.metric.inner (Hinv (chiL.hom (w : E)))
              (mfderiv I I Hinv (chiL.hom (w : E)) v')
              (mfderiv I I Hinv (chiL.hom (w : E)) w') :=
      hG _ hstageClosed
    change (chiL.localMetric G).inner
        (TopologicalSpace.Opens.inclusion hVc w) u v = Q (w : E) u v
    rw [normalBallLocalMetric_inner_model]
    have hout := chart_pull_coeff (I := I) Yk.metric chiL chiK Hinv G
      (w : E) (hVc w.2) hInvTarget hHdiff hmetricEq u v
    simpa only [Q, BK, Grev, BoundedGeometryNormalChartData.chartMetric] using hout
  have hBcoeff : ∀ (w : V) (u v : E),
      ((chiL.localMetric Yl.metric).restrictOpenOfSubset
        (I := 𝓘(Real, E)) hVc).inner w u v =
        BL (w : E) u v := by
    intro w u v
    change (chiL.localMetric Yl.metric).inner
        (TopologicalSpace.Opens.inclusion hVc w) u v = BL (w : E) u v
    rw [normalBallLocalMetric_inner_model]
    rfl
  have hVU : ∀ w : V, (w : E) ∈ U alpha := by
    intro w
    exact hC1U
      (interior_subset (hC01 (interior_subset w.2.2.1)))
  have hBLco : ∀ w : E, w ∈ V → IsCoercive (BL w) := by
    intro w hw
    have hEquiv : chiL.MetricEquivOn Yl.metric (U alpha) := by
      intro q hq v
      exact d.metric_equiv (Lphi.φ l) cl q (hRadL hq) v
    simpa only [BL, BoundedGeometryNormalChartData.chartMetric, chiL, cl, Yl, Lphi] using
      hEquiv.coercive Yl.metric (hVU ⟨w, hw⟩)
  have hequiv : ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ BL (A z) v v ∧
        BL (A z) v v ≤ 2 * ‖v‖ ^ 2 := by
    intro v
    simpa only [BL, BoundedGeometryNormalChartData.chartMetric, chiL, cl, Yl, Lphi] using
      d.metric_equiv (Lphi.φ l) cl (A z) (hRadL (hVU ⟨A z, hAzV⟩)) v
  have hBLcd : ContDiffOn Real (∞ : WithTop ℕ∞) BL V := by
    have hsmooth := chiL.metric_cont_diff_on Yl.metric hVopen
      (chiL.smooth_to.mono hVc)
    with_unfolding_all
      exact hsmooth
  have hBKcd : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun w => BK (Grev w)) V := by
    have hsource : ContDiffOn Real (∞ : WithTop ℕ∞) BK chiK.ball := by
      have hsmooth := chiK.metric_cont_diff_on Yk.metric Metric.isOpen_ball
        chiK.smooth_to
      with_unfolding_all
        exact hsmooth
    simpa only [Function.comp_def] using hsource.comp hGrevcd hGrevMap
  have hDGrev : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun w => fderiv Real Grev w) V := by
    intro w hw
    exact (((hGrevcd.contDiffAt (hVopen.mem_nhds hw)).fderiv_right
      (m := (∞ : WithTop ℕ∞)) (by simp)).contDiffWithinAt)
  have hQcd : ContDiffOn Real (∞ : WithTop ℕ∞) Q V := by
    have hpull :=
      (_root_.DifferentialGeometry.CheegerGromovCompactness.pullbackForm.contDiff
        (E := E) (F := E)).comp_contDiffOn (hBKcd.prodMk hDGrev)
    with_unfolding_all
      exact hpull
  let Gamma := fun w i j m ↦ e.coord m
    (MetricKoszul.raisedKoszulOp (BL w) (fderiv Real BL w)
      (e i) (e j))
  let base := fun w (slots : Fin 2 → Fin (Module.finrank Real E)) ↦
    (Q w - BL w) (e (slots 0)) (e (slots 1))
  have hdiff : ∀ q' : Nat, ∀ w : V,
      ∀ slots : Fin (2 + q') → Fin (Module.finrank Real E),
        MDifferentiableAt 𝓘(Real, E) 𝓘(Real, Real)
          (fun x : E ↦ iterCovComp (I := 𝓘(Real, E))
            (fun i _ ↦ e i) Gamma base q' x slots) (w : E) := by
    simpa only [Gamma, base] using
      metric_iterCovComp_mdifferentiableAt V e BL Q hBLcd hQcd hBLco
  have hcompLe : ∀ slots : Fin (2 + a) → Fin (Module.finrank Real E),
      |iterCovComp (I := 𝓘(Real, E)) (fun i _ ↦ e i)
          Gamma base a (A z) slots| ≤ epsComp := by
    intro slots
    have hraw := (hcompZ a ha slots).le
    with_unfolding_all
      exact hraw
  let cut : ContDiffBump (A z) :=
    { rIn := eta alpha / 4
      rOut := eta alpha / 2
      rIn_pos := by linarith [heta alpha]
      rIn_lt_rOut := by linarith [heta alpha] }
  have hcut_one : ∀ w ∈ V, cut w = 1 := by
    intro w hw
    apply cut.one_of_mem_closedBall
    change w ∈ Metric.closedBall (A z) (eta alpha / 4)
    exact Metric.ball_subset_closedBall hw.1
  have hcut_support :
      tsupport (cut : E → Real) ⊆ (chiL.ball : Set E) := by
    rw [cut.tsupport_eq]
    intro w hw
    have hwAz : dist w (A z) ≤ eta alpha / 2 :=
      Metric.mem_closedBall.mp hw
    have hwz : dist w z ≤ eta alpha := by
      calc
        dist w z ≤ dist w (A z) + dist (A z) z := dist_triangle _ _ _
        _ ≤ eta alpha / 2 + eta alpha / 2 :=
          add_le_add hwAz hAzDist
        _ = eta alpha := by ring
    exact hRadL
      (hC1U (interior_subset
        (hC01 (interior_subset (hbuffer
          (Metric.mem_closedBall.mpr hwz))))))
  let wV : V := ⟨A z, hAzV⟩
  have hlocal := chart_local_norm_le (I := I) Yl.metric chiL
    V hVc cut G Q BL a wV hcut_one hcut_support hBLcd
    hepsComp.le hQcoeff hBcoeff hBLco hequiv hdiff hcompLe
  let : LocallyCompactSpace chiL.ball := chiL.ball.2.locallyCompactSpace
  let : SigmaCompactSpace chiL.ball := inferInstance
  let wL : chiL.ball := TopologicalSpace.Opens.inclusion hVc wV
  have hpoint : chiL.hom (wL : E) = F y := by
    simpa only [wL, wV] using hdecode
  calc
    metricDerivNorm (I := I) a G Yl.metric Yl.metric (F y) =
        metricDerivNorm (I := I) a G Yl.metric Yl.metric
          (chiL.hom (wL : E)) :=
      congrArg (fun q' ↦ metricDerivNorm (I := I) a
        G Yl.metric Yl.metric q') hpoint.symm
    _ = metricDerivNorm (I := 𝓘(Real, E)) a
          (chiL.localMetric G) (chiL.localMetric Yl.metric)
          (chiL.localMetric Yl.metric) wL :=
      (chart_norm_eq (I := I) Yl.metric chiL G a wL).symm
    _ = metricDerivNorm (I := 𝓘(Real, E)) a
          ((chiL.localMetric G).restrictOpenOfSubset
            (I := 𝓘(Real, E)) hVc)
          ((chiL.localMetric Yl.metric).restrictOpenOfSubset
            (I := 𝓘(Real, E)) hVc)
          ((chiL.localMetric Yl.metric).restrictOpenOfSubset
            (I := 𝓘(Real, E)) hVc) wV :=
      (metricDerivNorm_flat (I := 𝓘(Real, E)) hVc
        (chiL.localMetric G) (chiL.localMetric Yl.metric)
        (chiL.localMetric Yl.metric) a wV).symm
    _ ≤ Real.sqrt (2 ^ (2 + a)) *
          (Real.sqrt
            (Fintype.card
              (Fin (2 + a) → Fin (Module.finrank Real E)) : Real) * epsComp) :=
      hlocal
    _ ≤ eps := by
      let afin : Fin (p + 1) := ⟨a, Nat.lt_succ_iff.mpr ha⟩
      simpa only [fac, afin, mul_assoc] using hbudget afin

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricDerivativeBounds/BoundedGeometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/StageJet.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Filter Bundle Manifold
open scoped ContDiff Manifold

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

omit [I.Boundaryless] in
theorem preapprox_pair
    {M N : Type u}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    [IsManifold I ∞ M] [SigmaCompactSpace M]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) M]
    [TopologicalSpace N] [ChartedSpace H N] [T2Space N]
    [IsManifold I ∞ N] [SigmaCompactSpace N]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) N]
    [Nonempty M]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    {K K' U : Set M} {eps : Real} {p : Nat} (F : M → N)
    (heps : 0 < eps) (heps1 : eps < 1)
    (hU : IsOpen U) (hK'c : IsCompact K')
    (hKK' : K ⊆ K') (hK'U : K' ⊆ U)
    (hloc : IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞) F U)
    (hinj : Set.InjOn F U)
    (hfwd : ∀ (G : SmoothRiemannianMetric I M),
      (∀ x ∈ K', ∀ v w : TangentSpace I x,
        G.inner x v w = h.inner (F x)
          (mfderiv I I F x v) (mfderiv I I F x w)) →
      ∀ a ≤ p, ∀ x ∈ K,
        metricDerivNorm (I := I) a G g g x ≤ eps)
    (hrev : ∀ (G : SmoothRiemannianMetric I N),
      (∀ y ∈ F '' K', ∀ v w : TangentSpace I y,
        G.inner y v w = g.inner (Function.invFunOn F U y)
          (mfderiv I I (Function.invFunOn F U) y v)
          (mfderiv I I (Function.invFunOn F U) y w)) →
      ∀ a ≤ p, ∀ y ∈ F '' K,
        metricDerivNorm (I := I) a G h h y ≤ eps) :
    Nonempty (MapMetricApproximationOn (I := I) K eps p F g h) ∧
      Nonempty (MapMetricApproximationOn (I := I) (F '' K) eps p
        (Function.invFunOn F U) h g) := by
  classical
  obtain ⟨Φ, hsrc, htgt, hEq⟩ :=
    Geometry.Riemannian.exists_partial_diffeomorph_of_is_local_diffeomorph_on_inj_on hloc hU hinj
  have hK'source : K' ⊆ Φ.source := by
    rw [hsrc]
    exact hK'U
  have hKsrc : K ⊆ Φ.source := hKK'.trans hK'source
  obtain ⟨Pf, Gf, hPf, hGfΦ, hTfΦ⟩ :=
    exists_metric_tensor_field_eq_pullback_on_compact (I := I) Φ hK'c hK'source h g
  have hevF : ∀ x ∈ K', (Φ : M → N) =ᶠ[nhds x] F := by
    intro x hx
    exact Filter.eventuallyEq_of_mem (hU.mem_nhds (hK'U hx)) hEq
  have hGfF : ∀ x ∈ K', ∀ v w : TangentSpace I x,
      Gf.inner x v w = h.inner (F x)
        (mfderiv I I F x v) (mfderiv I I F x w) := by
    intro x hx v w
    have hout := hGfΦ x hx v w
    rw [(hevF x hx).self_of_nhds, (hevF x hx).mfderiv_eq] at hout
    exact hout
  have hTf : ∀ x ∈ K, ∀ v : Fin 2 → TangentSpace I x,
      Tensor0SBundle.metricTensorField (I := I) Gf x v =
        h.inner ((Φ : M → N) x)
          (mfderiv I I (Φ : M → N) x (v 0))
          (mfderiv I I (Φ : M → N) x (v 1)) := by
    intro x hx v
    rw [← hPf]
    exact hTfΦ x (hKK' hx) v
  have hfwdΦ : MapMetricApproximationOn (I := I) K eps p
      (Φ : M → N) g h :=
    MapMetricApproximationOn.ofMetricDerivNorm (I := I) Gf g h heps heps1
      (Φ.contMDiffOn_toFun.mono hKsrc) hTf (hfwd Gf hGfF)
  have hfwdF : MapMetricApproximationOn (I := I) K eps p F g h :=
    hfwdΦ.congr (fun x hx ↦ (hevF x (hKK' hx)).symm)
  have himage : (Φ : M → N) '' K' = F '' K' :=
    Set.EqOn.image_eq (fun x hx ↦ hEq (hK'U hx))
  have hFK'c : IsCompact (F '' K') := by
    rw [← himage]
    exact hK'c.image_of_continuousOn
      (Φ.contMDiffOn_toFun.continuousOn.mono hK'source)
  have hFK'target : F '' K' ⊆ Φ.target := by
    rw [htgt]
    exact Set.image_mono hK'U
  have hFK'source : F '' K' ⊆ Φ.symm.source := by
    with_unfolding_all
      change F '' K' ⊆ Φ.target
    exact hFK'target
  obtain ⟨Pr, Gr, hPr, hGrΦ, hTrΦ⟩ :=
    exists_metric_tensor_field_eq_pullback_on_compact (I := I) Φ.symm hFK'c hFK'source g h
  have hsymmEq : Set.EqOn (Φ.symm : N → M)
      (Function.invFunOn F U) Φ.target := by
    intro z hz
    rw [htgt] at hz
    obtain ⟨x, hxU, rfl⟩ := hz
    have hΦx : (Φ : M → N) x = F x := hEq hxU
    have hleft : (Φ.symm : N → M) (F x) = x := by
      rw [← hΦx]
      exact Φ.toPartialEquiv.left_inv (by rw [hsrc]; exact hxU)
    have hinv : Function.invFunOn F U (F x) = x :=
      hinj.leftInvOn_invFunOn hxU
    rw [hleft, hinv]
  have hevR : ∀ y ∈ F '' K', (Φ.symm : N → M) =ᶠ[nhds y]
      Function.invFunOn F U := by
    intro y hy
    exact Filter.eventuallyEq_of_mem
      (Φ.open_target.mem_nhds (hFK'target hy)) hsymmEq
  have hGrInv : ∀ y ∈ F '' K', ∀ v w : TangentSpace I y,
      Gr.inner y v w = g.inner (Function.invFunOn F U y)
        (mfderiv I I (Function.invFunOn F U) y v)
        (mfderiv I I (Function.invFunOn F U) y w) := by
    intro y hy v w
    have hout := hGrΦ y hy v w
    rw [(hevR y hy).self_of_nhds, (hevR y hy).mfderiv_eq] at hout
    exact hout
  have hFKtgt : F '' K ⊆ Φ.target :=
    (Set.image_mono hKK').trans hFK'target
  have hFKsrc : F '' K ⊆ Φ.symm.source := by
    with_unfolding_all
      change F '' K ⊆ Φ.target
    exact hFKtgt
  have hTr : ∀ y ∈ F '' K, ∀ v : Fin 2 → TangentSpace I y,
      Tensor0SBundle.metricTensorField (I := I) Gr y v =
        g.inner ((Φ.symm : N → M) y)
          (mfderiv I I (Φ.symm : N → M) y (v 0))
          (mfderiv I I (Φ.symm : N → M) y (v 1)) := by
    intro y hy v
    rw [← hPr]
    exact hTrΦ y (Set.image_mono hKK' hy) v
  have hrevΦ : MapMetricApproximationOn (I := I) (F '' K) eps p
      (Φ.symm : N → M) h g :=
    MapMetricApproximationOn.ofMetricDerivNorm (I := I) Gr h g heps heps1
      (Φ.symm.contMDiffOn_toFun.mono hFKsrc) hTr (hrev Gr hGrInv)
  have hrevF : MapMetricApproximationOn (I := I) (F '' K) eps p
      (Function.invFunOn F U) h g :=
    hrevΦ.congr (fun y hy ↦
      (hevR y (Set.image_mono hKK' hy)).symm)
  exact ⟨⟨hfwdF⟩, ⟨hrevF⟩⟩

variable [NeZero (Module.finrank Real E)]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

theorem HasStageJetConvergence.preapprox_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {s : Real} (hs : 0 ≤ s)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (hcomplete : ∀ j, MetricComplete (I := I) (X.obj j))
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (U C0 C1 : LiveSlot L inp.pack s → Set E)
    (aInf : (alpha : LiveSlot L inp.pack s) →
      Fin (inp.pack.A s) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack s) →
      InterSlot L inp.pack s alpha → E → E)
    (gInf : LiveSlot L inp.pack s →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergence (I := I) inp P L hs phi hphi
      U C0 C1 aInf Jinf Jbarinf gInf)
    {R S T Vrad : Real} (hRS : R < S) (hST : S < T)
    (hroom : T + (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 < Vrad)
    (hVr : Vrad < s)
    (p : Nat) (eps : Real) (heps : 0 < eps) (heps1 : eps < 1) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : SigmaCompactSpace Yk.M := Yk.sigmaCompact
      letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      letI : Nonempty Yk.M := ⟨Yk.basepoint⟩
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : SigmaCompactSpace Yl.M := Yl.sigmaCompact
      letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) Yl.M := Yl.smooth
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      letI : MetricSpace Yl.M := (P (Lphi.φ l)).ms
      let F := stageComparisonMap inp P Lphi s hs k l
      Nonempty (MapMetricApproximationOn (I := I)
          (Metric.closedBall Yk.basepoint R) eps p F Yk.metric Yl.metric) ∧
        Nonempty (MapMetricApproximationOn (I := I)
          (F '' Metric.closedBall Yk.basepoint R) eps p
          (Function.invFunOn F (Metric.ball Yk.basepoint T))
          Yl.metric Yk.metric) := by
  classical
  have hgap : 0 ≤
      (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 :=
    mul_nonneg (by positivity) (inp.decay.lambda_pos inp.divisor_pos 0).le
  have hTr : T < s := by linarith
  have hSr : S < s := hST.trans hTr
  obtain ⟨Nfwd, hfwd⟩ :=
    hstage.fwd_norm_tail inp P L hs phi hphi U C0 C1 aInf
      Jinf Jbarinf gInf hRS hSr p eps heps
  obtain ⟨Nrev, hrev⟩ :=
    hstage.inv_norm_tail inp P L hs phi hphi hcomplete hconn U C0 C1
      aInf Jinf Jbarinf gInf hRS hST hroom hVr p eps heps
  obtain ⟨Nloc, hloc⟩ :=
    hstage.hloc_tail inp P L hs phi hphi U C0 C1 aInf
      Jinf Jbarinf gInf T hTr
  obtain ⟨Ninj, hinj⟩ :=
    hstage.inj_tail inp P L hs phi hphi hcomplete hconn U C0 C1 aInf
      Jinf Jbarinf gInf T Vrad hroom hVr
  let N := max Nfwd (max Nrev (max Nloc Ninj))
  refine ⟨N, ?_⟩
  intro k hk l hl
  have hkFwd : Nfwd ≤ k := (Nat.le_max_left _ _).trans hk
  have hlFwd : Nfwd ≤ l := (Nat.le_max_left _ _).trans hl
  have hkRev : Nrev ≤ k :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right Nfwd _).trans hk)
  have hlRev : Nrev ≤ l :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right Nfwd _).trans hl)
  have hkLocal : Nloc ≤ k :=
    (Nat.le_max_left _ _).trans
      ((Nat.le_max_right Nrev _).trans ((Nat.le_max_right Nfwd _).trans hk))
  have hlLocal : Nloc ≤ l :=
    (Nat.le_max_left _ _).trans
      ((Nat.le_max_right Nrev _).trans ((Nat.le_max_right Nfwd _).trans hl))
  have hkInj : Ninj ≤ k :=
    (Nat.le_max_right _ _).trans
      ((Nat.le_max_right Nrev _).trans ((Nat.le_max_right Nfwd _).trans hk))
  have hlInj : Ninj ≤ l :=
    (Nat.le_max_right _ _).trans
      ((Nat.le_max_right Nrev _).trans ((Nat.le_max_right Nfwd _).trans hl))
  dsimp only
  let Lphi := L.subseq hphi
  let Yk := X.obj (Lphi.φ k)
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : SigmaCompactSpace Yk.M := Yk.sigmaCompact
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
  let : Nonempty Yk.M := ⟨Yk.basepoint⟩
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : SigmaCompactSpace Yl.M := Yl.sigmaCompact
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) Yl.M := Yl.smooth
  let : T2Space Yl.M := Yl.t2
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let : MetricSpace Yl.M := (P (Lphi.φ l)).ms
  let F := stageComparisonMap inp P Lphi s hs k l
  let K : Set Yk.M := Metric.closedBall Yk.basepoint R
  let K' : Set Yk.M := Metric.closedBall Yk.basepoint S
  let W : Set Yk.M := Metric.ball Yk.basepoint T
  have hlocKL := hloc k hkLocal l hlLocal
  have hinjKL := hinj k hkInj l hlInj
  have hfwdKL := hfwd k hkFwd l hlFwd
  have hrevKL := hrev k hkRev l hlRev
  have hlocW : IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞) F W := by
    intro x
    have hxhat : (x : Yk.M) ∈
        Lphi.hatSourceBall inp.decay P T k := by
      simpa only [W, NetLimitData.hatSourceBall, Yk, Lphi] using
        Metric.ball_subset_closedBall x.2
    simpa only [F, Yk, Yl, Lphi] using hlocKL ⟨x, hxhat⟩
  have hinjW : Set.InjOn F W := by
    intro x hx y hy hxy
    apply hinjKL
    · simpa only [W, NetLimitData.hatSourceBall, Yk, Lphi] using
        Metric.ball_subset_closedBall hx
    · simpa only [W, NetLimitData.hatSourceBall, Yk, Lphi] using
        Metric.ball_subset_closedBall hy
    · exact hxy
  have hWopen : IsOpen W := by
    have hb :
        @IsOpen Yk.M
          (P (Lphi.φ k)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          W := by
      simpa only [W] using (Metric.isOpen_ball :
        @IsOpen Yk.M
          (P (Lphi.φ k)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (Metric.ball Yk.basepoint T))
    rw [ProperMetricOn.top_eq Yk (P (Lphi.φ k))] at hb
    exact hb
  have hK'c : IsCompact K' := by
    simpa only [K', NetLimitData.hatSourceBall, Yk, Lphi] using
      Lphi.hatSourceCompact inp.decay P S k
  have hKK' : K ⊆ K' := Metric.closedBall_subset_closedBall hRS.le
  have hK'W : K' ⊆ W := Metric.closedBall_subset_ball hST
  apply preapprox_pair Yk.metric Yl.metric F heps heps1 hWopen hK'c
    hKK' hK'W hlocW hinjW
  · intro G hG a ha x hx
    apply hfwdKL G
    · simpa only [K', NetLimitData.hatSourceBall, F, Yk, Yl, Lphi] using hG
    · exact ha
    · simpa only [K, NetLimitData.hatSourceBall, F, Yk, Yl, Lphi] using hx
  · intro G hG a ha y hy
    apply hrevKL G
    · simpa only [K', W, NetLimitData.hatSourceBall, F, Yk, Yl, Lphi] using hG
    · exact ha
    · simpa only [K, W, NetLimitData.hatSourceBall, F, Yk, Yl, Lphi] using hy

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/StageJet.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/BoundedGeometry.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Filter Bundle Manifold
open scoped ContDiff Manifold

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable [NeZero (Module.finrank Real E)]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

theorem BoundedGeometryNormalChartData.preapprox_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {s : Real} (hs : 0 ≤ s)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (hcomplete : ∀ j, MetricComplete (I := I) (X.obj j))
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (Vmetric U C0 C1 : LiveSlot L inp.pack s → Set E)
    (aInf : (alpha : LiveSlot L inp.pack s) →
      Fin (inp.pack.A s) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack s) →
      InterSlot L inp.pack s alpha → E → E)
    (gInf : LiveSlot L inp.pack s →
      E → (E →L[Real] E →L[Real] Real))
    (hstage : HasStageJetConvergenceOn (I := I) inp P L hs phi hphi
      d.chart Vmetric U C0 C1 aInf Jinf Jbarinf gInf)
    {R S T Vrad : Real} (hRS : R < S) (hST : S < T)
    (hroom : T + (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 < Vrad)
    (hVr : Vrad < s)
    (p : Nat) (eps : Real) (heps : 0 < eps) (heps1 : eps < 1) :
    ∃ N : Nat, ∀ k ≥ N, ∀ l ≥ N,
      let Lphi := L.subseq hphi
      let Yk := X.obj (Lphi.φ k)
      let Yl := X.obj (Lphi.φ l)
      letI : TopologicalSpace Yk.M := Yk.topology
      letI : ChartedSpace H Yk.M := Yk.charted
      letI : IsManifold I ∞ Yk.M := Yk.smooth
      letI : SigmaCompactSpace Yk.M := Yk.sigmaCompact
      letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) Yk.M := Yk.smooth
      letI : T2Space Yk.M := Yk.t2
      letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
      letI : MetricSpace Yk.M := (P (Lphi.φ k)).ms
      letI : Nonempty Yk.M := ⟨Yk.basepoint⟩
      letI : TopologicalSpace Yl.M := Yl.topology
      letI : ChartedSpace H Yl.M := Yl.charted
      letI : IsManifold I ∞ Yl.M := Yl.smooth
      letI : SigmaCompactSpace Yl.M := Yl.sigmaCompact
      letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) Yl.M := Yl.smooth
      letI : T2Space Yl.M := Yl.t2
      letI : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
      letI : MetricSpace Yl.M := (P (Lphi.φ l)).ms
      let F := stageComparisonMap inp P Lphi s hs k l
        (chart := d.chart)
      Nonempty (MapMetricApproximationOn (I := I)
          (Metric.closedBall Yk.basepoint R) eps p F Yk.metric Yl.metric) ∧
        Nonempty (MapMetricApproximationOn (I := I)
          (F '' Metric.closedBall Yk.basepoint R) eps p
          (Function.invFunOn F (Metric.ball Yk.basepoint T))
          Yl.metric Yk.metric) := by
  classical
  have hgap : 0 ≤
      (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 :=
    mul_nonneg (by positivity) (inp.decay.lambda_pos inp.divisor_pos 0).le
  have hTr : T < s := by linarith
  have hSr : S < s := hST.trans hTr
  obtain ⟨Nfwd, hfwd⟩ :=
    d.fwd_norm_tail inp P L hs phi hphi Vmetric U C0 C1 aInf
      Jinf Jbarinf gInf hstage hRS hSr p eps heps
  obtain ⟨Nrev, hrev⟩ :=
    d.inv_norm_tail inp P L hs phi hphi hcomplete hconn Vmetric U C0 C1
      aInf Jinf Jbarinf gInf hstage hRS hST hroom hVr p eps heps
  obtain ⟨Nloc, hloc⟩ :=
    hstage.hloc_tail inp P L hs phi hphi d.chart Vmetric
      U C0 C1 aInf Jinf Jbarinf gInf T hTr
  obtain ⟨Ninj, hinj⟩ :=
    d.inj_tail inp P L hs phi hphi hcomplete hconn Vmetric
      U C0 C1 aInf Jinf Jbarinf gInf hstage T Vrad hroom hVr
  let N := max Nfwd (max Nrev (max Nloc Ninj))
  refine ⟨N, ?_⟩
  intro k hk l hl
  have hkFwd : Nfwd ≤ k := (Nat.le_max_left _ _).trans hk
  have hlFwd : Nfwd ≤ l := (Nat.le_max_left _ _).trans hl
  have hkRev : Nrev ≤ k :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right Nfwd _).trans hk)
  have hlRev : Nrev ≤ l :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right Nfwd _).trans hl)
  have hkLocal : Nloc ≤ k :=
    (Nat.le_max_left _ _).trans
      ((Nat.le_max_right Nrev _).trans ((Nat.le_max_right Nfwd _).trans hk))
  have hlLocal : Nloc ≤ l :=
    (Nat.le_max_left _ _).trans
      ((Nat.le_max_right Nrev _).trans ((Nat.le_max_right Nfwd _).trans hl))
  have hkInj : Ninj ≤ k :=
    (Nat.le_max_right _ _).trans
      ((Nat.le_max_right Nrev _).trans ((Nat.le_max_right Nfwd _).trans hk))
  have hlInj : Ninj ≤ l :=
    (Nat.le_max_right _ _).trans
      ((Nat.le_max_right Nrev _).trans ((Nat.le_max_right Nfwd _).trans hl))
  dsimp only
  let Lphi := L.subseq hphi
  let Yk := X.obj (Lphi.φ k)
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yk.M := Yk.topology
  let : ChartedSpace H Yk.M := Yk.charted
  let : IsManifold I ∞ Yk.M := Yk.smooth
  let : SigmaCompactSpace Yk.M := Yk.sigmaCompact
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) Yk.M := Yk.smooth
  let : T2Space Yk.M := Yk.t2
  let : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
  let : MetricSpace Yk.M := (P (Lphi.φ k)).ms
  let : Nonempty Yk.M := ⟨Yk.basepoint⟩
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : SigmaCompactSpace Yl.M := Yl.sigmaCompact
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) Yl.M := Yl.smooth
  let : T2Space Yl.M := Yl.t2
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let : MetricSpace Yl.M := (P (Lphi.φ l)).ms
  let F := stageComparisonMap inp P Lphi s hs k l
    (chart := d.chart)
  let K : Set Yk.M := Metric.closedBall Yk.basepoint R
  let K' : Set Yk.M := Metric.closedBall Yk.basepoint S
  let W : Set Yk.M := Metric.ball Yk.basepoint T
  have hlocKL := hloc k hkLocal l hlLocal
  have hinjKL := hinj k hkInj l hlInj
  have hfwdKL := hfwd k hkFwd l hlFwd
  have hrevKL := hrev k hkRev l hlRev
  have hlocW : IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞) F W := by
    intro x
    have hxhat : (x : Yk.M) ∈
        Lphi.hatSourceBall inp.decay P T k := by
      simpa only [W, NetLimitData.hatSourceBall, Yk, Lphi] using
        Metric.ball_subset_closedBall x.2
    simpa only [F, Yk, Yl, Lphi] using hlocKL ⟨x, hxhat⟩
  have hinjW : Set.InjOn F W := by
    intro x hx y hy hxy
    apply hinjKL
    · simpa only [W, NetLimitData.hatSourceBall, Yk, Lphi] using
        Metric.ball_subset_closedBall hx
    · simpa only [W, NetLimitData.hatSourceBall, Yk, Lphi] using
        Metric.ball_subset_closedBall hy
    · exact hxy
  have hWopen : IsOpen W := by
    have hb :
        @IsOpen Yk.M
          (P (Lphi.φ k)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          W := by
      simpa only [W] using (Metric.isOpen_ball :
        @IsOpen Yk.M
          (P (Lphi.φ k)).ms.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          (Metric.ball Yk.basepoint T))
    rw [ProperMetricOn.top_eq Yk (P (Lphi.φ k))] at hb
    exact hb
  have hK'c : IsCompact K' := by
    simpa only [K', NetLimitData.hatSourceBall, Yk, Lphi] using
      Lphi.hatSourceCompact inp.decay P S k
  have hKK' : K ⊆ K' := Metric.closedBall_subset_closedBall hRS.le
  have hK'W : K' ⊆ W := Metric.closedBall_subset_ball hST
  apply preapprox_pair Yk.metric Yl.metric F heps heps1 hWopen hK'c
    hKK' hK'W hlocW hinjW
  · intro G hG a ha x hx
    apply hfwdKL G
    · simpa only [K', NetLimitData.hatSourceBall, F, Yk, Yl, Lphi] using hG
    · exact ha
    · simpa only [K, NetLimitData.hatSourceBall, F, Yk, Yl, Lphi] using hx
  · intro G hG a ha y hy
    apply hrevKL G
    · simpa only [K', W, NetLimitData.hatSourceBall, F, Yk, Yl, Lphi] using hG
    · exact ha
    · simpa only [K, W, NetLimitData.hatSourceBall, F, Yk, Yl, Lphi] using hy

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/MetricApproximation/BoundedGeometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageConstruction/Seed.lean ======
section



open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Set Bundle Manifold
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

def IsStableNet
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) : Prop :=
  ∀ a b : Nat,
    (∀ᶠ k in atTop,
      BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
    (∀ᶠ k in atTop,
      ¬ BInter inp.decay inp.D P L.lamInf a b (L.φ k))

def HasStageRefine
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P)
    (r : Real) (hr : 0 ≤ r) : Prop :=
  ∃ (phi : Nat → Nat) (hphi : StrictMono phi)
      (U : LiveSlot L inp.pack r → Set E)
      (C0 C1 : LiveSlot L inp.pack r → Set E)
      (aInf : (alpha : LiveSlot L inp.pack r) →
        Fin (inp.pack.A r) → E → Real)
      (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
        InterSlot L inp.pack r alpha → E → E)
      (gInf : LiveSlot L inp.pack r →
        E → (E →L[Real] E →L[Real] Real)),
    HasStageJetConvergence inp P L hr phi hphi U C0 C1
      aInf Jinf Jbarinf gInf

def HasStageRefineOn
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P)
    (chart : NormalChartFamily (I := I) X)
    (r : Real) (hr : 0 ≤ r) : Prop :=
  ∃ (phi : Nat → Nat) (hphi : StrictMono phi)
      (V U C0 C1 : LiveSlot L inp.pack r → Set E)
      (aInf : (alpha : LiveSlot L inp.pack r) →
        Fin (inp.pack.A r) → E → Real)
      (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
        InterSlot L inp.pack r alpha → E → E)
      (gInf : LiveSlot L inp.pack r →
        E → (E →L[Real] E →L[Real] Real)),
    HasStageJetConvergenceOn inp P L hr phi hphi chart
      V U C0 C1 aInf Jinf Jbarinf gInf

def HasStageSeed
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P) : Prop :=
  IsStableNet inp P L0 ∧
    ∀ (L : NetLimitData inp.decay inp.D P), IsStableNet inp P L →
      ∀ (r : Real) (hr : 0 ≤ r),
        HasStageRefine inp P L r hr

def HasStageSeedOn
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (chart : NormalChartFamily (I := I) X) : Prop :=
  IsStableNet inp P L0 ∧
    ∀ (L : NetLimitData inp.decay inp.D P), IsStableNet inp P L →
      ∀ (r : Real) (hr : 0 ≤ r),
        HasStageRefineOn inp P L chart r hr

theorem HasStageSeed.refine
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0)
    (L : NetLimitData inp.decay inp.D P) (hstable : IsStableNet inp P L)
    (r : Real) (hr : 0 ≤ r) :
    HasStageRefine inp P L r hr :=
  hseed.2 L hstable r hr

theorem HasStageSeed.subseq
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) (r : Real) (hr : 0 ≤ r) :
    HasStageRefine inp P (L0.subseq hψ) r hr := by
  apply hseed.refine inp P L0 (L0.subseq hψ) _ r hr
  exact NetLimitData.stable_subseq inp.decay P L0 hψ hseed.1

theorem HasStageSeedOn.refine
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (chart : NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart)
    (L : NetLimitData inp.decay inp.D P) (hstable : IsStableNet inp P L)
    (r : Real) (hr : 0 ≤ r) :
    HasStageRefineOn inp P L chart r hr :=
  hseed.2 L hstable r hr

theorem HasStageSeedOn.subseq
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (chart : NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart)
    {ψ : Nat → Nat} (hψ : StrictMono ψ) (r : Real) (hr : 0 ≤ r) :
    HasStageRefineOn inp P (L0.subseq hψ) chart r hr := by
  apply hseed.refine inp P L0 chart (L0.subseq hψ) _ r hr
  exact NetLimitData.stable_subseq inp.decay P L0 hψ hseed.1

theorem MetricCompactBase.exists_stage_seed
    (b : MetricCompactBase (I := I) X)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M) :
    ∃ (inp : MetricCompactnessAssumptions (I := I) X)
        (L0 : NetLimitData inp.decay inp.D
          (properMetricsOfCompleteConnected (I := I) hcomplete hconn)),
      HasStageSeed inp (properMetricsOfCompleteConnected (I := I) hcomplete hconn) L0 := by
  classical
  obtain ⟨aMin, haMin, hread⟩ :=
    exists_hat_center_of_mass_min (I := I) b.normalRadius b.realizes
      hcomplete hconn
  let c0 :=
    (8 * Real.exp b.decay.C / aMin) * b.normalRadius.metricCoerciveRatio
  obtain ⟨D, hD_one, _hmuD, hc0, h8, _h16, hradD, hradRatio, hcap⟩ :=
    b.exists_large_divisor_for_exponential_scales c0
  have hD : 0 < D := zero_lt_one.trans hD_one
  let inp := MetricCompactnessAssumptions.ofBase b D hD hcap
  have h8' : (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D := by
    simpa only [inp, MetricCompactnessAssumptions.ofBase] using h8
  have hradD' : 2 * exponentialBallRadiusFactor inp.decay inp.D < inp.D := by
    simpa only [inp, MetricCompactnessAssumptions.ofBase] using hradD
  have hradRatio' : 2 * exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D := by
    simpa only [inp, MetricCompactnessAssumptions.ofBase] using hradRatio
  have hc0' :
      (8 * Real.exp inp.decay.C / aMin) * inp.normalRadius.metricCoerciveRatio <
        inp.normalRadius.metricCoerciveRatio * inp.D := by
    simpa only [inp, c0, MetricCompactnessAssumptions.ofBase] using hc0
  have hphys : 8 * Real.exp inp.decay.C < aMin * inp.D :=
    inp.physScale_of_extra haMin hc0'
  let P := properMetricsOfCompleteConnected (I := I) hcomplete hconn
  obtain ⟨L0, hstable0⟩ := inp.exists_stable_net P
  refine ⟨inp, L0, ?_⟩
  dsimp only [HasStageSeed]
  refine ⟨hstable0, ?_⟩
  intro L hstable r hr
  dsimp only [IsStableNet] at hstable
  dsimp only [HasStageRefine]
  obtain ⟨phi, hphi, U, C0, C1, aInf, Jinf, Jbarinf, hconv,
      hptsTail⟩ :=
    inp.exists_support_points_fin h8' hradRatio' P L hstable r hr hconn
  let Lphi := L.subseq hphi
  obtain ⟨q, δ, hqdata, hqWide, hqAcc, herr, hinvErr,
      hbranchTail, hscaleTail, hreadTail⟩ :=
    hread inp.divisor_pos hphys P Lphi inp.pack r
  have hqdata0 : ∀ gamma : LiveSlot L inp.pack r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rhoMin := aMin * inp.decay.mu Rgamma
      0 < q gamma ∧ 0 < δ gamma ∧ 0 < rhoMin ∧
        2 * rhoMin < (q gamma : Real) := by
    with_unfolding_all
      exact hqdata
  have hqWide0 : ∀ gamma : LiveSlot L inp.pack r,
      6 * (q gamma : Real) < inp.normalRadius.phaseRadius
        (L.rInf (gamma.1 : Nat) + 1) := by
    with_unfolding_all
      exact hqWide
  have hqAcc0 := hqAcc
  have herr0 := herr
  have hinvErr0 := hinvErr
  simp only [Lphi, NetLimitData.subseq] at hqAcc0 herr0 hinvErr0
  have hC1q : ∀ gamma : LiveSlot L inp.pack r,
      C1 gamma ⊆ Metric.ball 0 ((q gamma : Real) / 2) := by
    intro gamma z hz
    have hconv0 := hconv
    dsimp only [HasSupportedCenterMapConvergence] at hconv0
    have hzBall := (hconv0.2.1 gamma)
      ((hconv0.2.2.2.2.2.1 gamma) hz)
    have hlam := lamInf_lt_halfMin inp.decay inp.divisor_pos hphys P L
      (gamma.1 : Nat)
    have hqGamma := hqdata0 gamma
    dsimp only at hqGamma
    rw [Metric.mem_ball] at hzBall ⊢
    linarith [hqGamma.2.2.2]
  have hcapTail : ∀ᶠ n in Filter.atTop,
      HasSupportedCenterMapConstruction (I := I) inp P L r hr phi hphi n
        hcomplete hconn U aInf q δ := by
    filter_upwards [hptsTail, hreadTail] with n hn hreadN
    let Y := X.obj (Lphi.φ n)
    let : TopologicalSpace Y.M := Y.topology
    let : ChartedSpace H Y.M := Y.charted
    let : IsManifold I ∞ Y.M := Y.smooth
    let : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    let : SigmaCompactSpace Y.M := Y.sigmaCompact
    let : T2Space Y.M := Y.t2
    let : ConnectedSpace Y.M := hconn (Lphi.φ n)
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
    let : CompleteSpace Y.M :=
      MetricComplete.complete (I := I) Y (hcomplete.complete (Lphi.φ n))
    let : MetricSpace Y.M :=
      HopfRinow.riemMetricSpace (I := I) (M := Y.M)
    let beta := fun (k : Nat) (alpha : LiveSlot L inp.pack r) =>
      seqCenterD inp.decay P Lphi k (alpha.1 : Nat)
    let weightInf := fun (alpha : LiveSlot L inp.pack r) (z : E)
        (gamma : Fin (inp.pack.A r)) =>
      rawWeights
        (cutRaw
          (aInf alpha (baseIndex inp.decay inp.realizes inp.pack hr))
          (aInf alpha) (baseIndex inp.decay inp.realizes inp.pack hr))
        z gamma
    let chi := fun (alpha : LiveSlot L inp.pack r) =>
      NormalCoordinates.normalChartAt (I := I) Y.metric (beta n alpha)
    let sourceBall := Lphi.hatSourceBall inp.decay P r n
    let sourcePatch : LiveSlot L inp.pack r → Set Y.M := fun alpha =>
      sourceBall ∩ (chi alpha).source ∩ (chi alpha) ⁻¹' U alpha
    let localWeight := fun (alpha : LiveSlot L inp.pack r)
        (x : Y.M) (gamma : Fin (inp.pack.A r)) =>
      weightInf alpha (chi alpha x) gamma
    let pairPoints : (alpha : LiveSlot L inp.pack r) →
        InterSlot L inp.pack r alpha → Nat → Nat → Y.M → Y.M :=
      fun alpha target a b x =>
        (chi alpha).symm
          (normalTransition (I := I) (X.obj (Lphi.φ b))
            (beta b target.1) (beta b alpha)
            (normalTransition (I := I) (X.obj (Lphi.φ a))
              (beta a alpha) (beta a target.1) (chi alpha x)))
    let points := fun (alpha : LiveSlot L inp.pack r) =>
      totalPoints (X := X) pairPoints alpha
    dsimp only at hn hreadN
    rcases hn with ⟨hcompact, hcover, hhat, hweight, hpts⟩
    dsimp only [HasSupportedCenterMapConstruction]
    refine ⟨hcompact, ?_⟩
    dsimp only [HasSupportedFiniteCenterMapConstruction]
    have hlocal := fun alpha =>
      hreadN.2 alpha (sourcePatch alpha) (hhat alpha)
        (localWeight alpha) (hweight alpha) (points alpha) (hpts alpha)
    choose radSeq hpos hactive hsmall hcapLocal using hlocal
    refine ⟨radSeq, hcover, hhat, hweight, hpos, hactive, ?_, ?_⟩
    · intro epsilon hepsilon
      exact @finite_cover_two_tail (LiveSlot Lphi inp.pack r) _
        (Finite.of_injective Subtype.val Subtype.val_injective) _
        (fun alpha a b x => radSeq alpha a b x < epsilon)
        (fun alpha => hsmall alpha epsilon hepsilon)
    · exact @finite_cover_two_tail (LiveSlot Lphi inp.pack r) _
        (Finite.of_injective Subtype.val Subtype.val_injective) _ _ hcapLocal
  have hq : ∀ alpha : LiveSlot L inp.pack r, 0 < q alpha := by
    intro alpha
    have h := hqdata0 alpha
    dsimp only at h
    exact h.1
  have hδ : ∀ alpha : LiveSlot L inp.pack r, 0 < δ alpha := by
    intro alpha
    have h := hqdata0 alpha
    dsimp only at h
    exact h.2.1
  have hqWidePhi : ∀ alpha : LiveSlot L inp.pack r,
      6 * (q alpha : Real) < inp.normalRadius.phaseRadius
        (Lphi.rInf (alpha.1 : Nat) + 1) := by
    simpa only [Lphi, NetLimitData.subseq] using hqWide0
  let ScaleAt : Nat → Prop := fun n =>
    ∀ gamma : LiveSlot L inp.pack r,
      let Rgamma := Lphi.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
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
          (I := I) (X.obj (Lphi.φ n)).metric x
  let Q : Nat → Prop := fun n =>
    HasSupportedCenterMapConstruction (I := I) inp P L r hr phi hphi n
        hcomplete hconn U aInf q δ ∧
      ScaleAt n
  have hQ : ∀ᶠ n in Filter.atTop, Q n := by
    filter_upwards [hcapTail, hscaleTail] with n hcapN hscaleN
    exact ⟨hcapN, hscaleN⟩
  obtain ⟨psi, hpsi, gInf, deltaInf, e, eInf,
      _hcenter0, hQAll, hmetric0, hbranchAll, hpair0⟩ :=
    inp.exists_diagonal_subsequence_of_eventually P Lphi r hcomplete hconn aMin q δ hq hδ
      hqWidePhi hqAcc0 herr0 hinvErr0 hbranchTail Q hQ
  let theta := phi ∘ psi
  have htheta : StrictMono theta := hphi.comp hpsi
  let Ltheta := L.subseq htheta
  have hconvTheta :
      HasSupportedCenterMapConvergence (I := I) inp P L r hr theta htheta U C0 C1
        aInf Jinf Jbarinf := by
    simpa only [theta] using
      HasSupportedCenterMapConvergence.subseq inp P L r hr hphi U C0 C1 aInf Jinf Jbarinf
        hconv hpsi
  have hmetric : ∀ alpha : LiveSlot L inp.pack r,
      let Ralpha := L.rInf (alpha.1 : Nat) + 1
      let Ualpha := Metric.ball (0 : E)
        (inp.normalRadius.phaseRadius Ralpha)
      ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) Ualpha ∧
      MapCInfConvergenceOnCompacts Ualpha
        (fun n => normalCoordMetric (I := I)
          (X.obj (Ltheta.φ n))
          (seqCenterD inp.decay P Ltheta n (alpha.1 : Nat)))
        (gInf alpha) ∧
      ∀ z ∈ Ualpha, ∀ v : E,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
          gInf alpha z v v ≤ 2 * ‖v‖ ^ 2 := by
    intro alpha
    with_unfolding_all
      exact hmetric0 alpha
  have hbranchTheta : ∀ n,
      HasControlledLiveNormalBranches (I := I) P Ltheta inp.pack r n
        hcomplete hconn aMin q δ := by
    intro n
    with_unfolding_all
      exact hbranchAll n
  have hscaleAll : ∀ n (gamma : LiveSlot L inp.pack r),
      let Rgamma := Ltheta.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
      let x := seqCenterD inp.decay P Ltheta n (gamma.1 : Nat)
      letI : TopologicalSpace (X.obj (Ltheta.φ n)).M :=
        (X.obj (Ltheta.φ n)).topology
      letI : ChartedSpace H (X.obj (Ltheta.φ n)).M :=
        (X.obj (Ltheta.φ n)).charted
      letI : IsManifold I ∞ (X.obj (Ltheta.φ n)).M :=
        (X.obj (Ltheta.φ n)).smooth
      letI : T2Space (TangentBundle I (X.obj (Ltheta.φ n)).M) :=
        (X.obj (Ltheta.φ n)).t2TangentBundle
      Metric.ball (0 : E) rho ⊆
          normalQuarter (I := I) (X.obj (Ltheta.φ n)) x ∧
        rho ≤ inp.normalBounds.radius (Ltheta.φ n) x ∧
        rho / 2 ≤ metricCoerciveExpRadius
          (I := I) (X.obj (Ltheta.φ n)).metric x := by
    intro n gamma
    have hn := hQAll n
    dsimp only [Q] at hn
    with_unfolding_all
      exact hn.2 gamma
  let index : Nat → Nat := fun n => Ltheta.φ n
  let Xtheta : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
  let c : LiveSlot L inp.pack r → ∀ n : Nat, (Xtheta.obj n).M :=
    fun alpha n => seqCenterD inp.decay P Ltheta n (alpha.1 : Nat)
  have hpair : ∀ alpha,
      HasDiagPairConvergence (I := I) (hcomplete.subseq index)
          (PointedRiemannianSeq.connected_subseq hconn index)
          (c alpha) (q alpha) (q alpha / 2)
          (δ alpha) (deltaInf alpha) (e alpha) (eInf alpha) ∧
        ∀ n, NormalDiagFence (I := I) (Xtheta.obj n)
          (c alpha n) (q alpha) (e alpha n) := by
    intro alpha
    with_unfolding_all
      exact hpair0 alpha
  obtain ⟨_W, _PhiInf, _rootRho, _Phi3, _hroot, _hreadRoot, hjet⟩ :=
    hconvTheta.exists_stage_tail inp aMin haMin hphys h8'
      hradRatio' P L hstable hr theta htheta U C0 C1 aInf Jinf Jbarinf
      hcomplete hconn q δ hqdata0 hqAcc0 hC1q hbranchTheta hscaleAll
      deltaInf e eInf (fun alpha => (hpair alpha).1)
      (fun alpha n => (hpair alpha).2 n)
  obtain ⟨hgp, _hrad⟩ :=
    inp.exponential_scale_tails h8' hradRatio' P L r
  have hgpTheta : ExponentialRadiusScaleTail (I := I) inp.decay inp.D P
      (L.subseq htheta) inp.pack r :=
    hgp.subseq inp.decay inp.D P L inp.pack r htheta
  have hbase : HasStageBaseTail (I := I) inp P L hr theta htheta := by
    dsimp only [HasStageBaseTail]
    filter_upwards [hgpTheta] with k hk
    intro l
    exact stageCompare_base inp P (L.subseq htheta) r hr k l
  have hmetric' : ∀ alpha : LiveSlot L inp.pack r,
      let Ralpha := L.rInf (alpha.1 : Nat) + 1
      let Ualpha := Metric.ball (0 : E)
        (inp.normalRadius.phaseRadius Ralpha)
      C1 alpha ⊆ Ualpha ∧
      ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) Ualpha ∧
      MapCInfConvergenceOnCompacts Ualpha
        (fun n => normalCoordMetric (I := I)
          (X.obj ((L.subseq htheta).φ n))
          (seqCenterD inp.decay P (L.subseq htheta) n
            (alpha.1 : Nat)))
        (gInf alpha) ∧
      ∀ z ∈ Ualpha, ∀ v : E,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
          gInf alpha z v v ≤ 2 * ‖v‖ ^ 2 := by
    intro alpha
    rcases hmetric alpha with ⟨hgInf, hconvMetric, hequiv⟩
    refine ⟨?_, hgInf, hconvMetric, hequiv⟩
    have hqPos : 0 < (q alpha : Real) := by
      exact_mod_cast (hqdata0 alpha).1
    have hhalfSix : (q alpha : Real) / 2 < 6 * (q alpha : Real) := by
      linarith
    have hhalfPhase : (q alpha : Real) / 2 <
        inp.normalRadius.phaseRadius (L.rInf (alpha.1 : Nat) + 1) :=
      hhalfSix.trans (hqWide0 alpha)
    exact (hC1q alpha).trans (Metric.ball_subset_ball hhalfPhase.le)
  refine ⟨theta, htheta, U, C0, C1, aInf, Jinf, Jbarinf, gInf, ?_⟩
  dsimp only [HasStageJetConvergence]
  exact ⟨hconvTheta, hmetric', hjet, hbase⟩

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageConstruction/Seed.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageConstruction/Diagonal.lean ======
section



open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Set Bundle Manifold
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

private structure NestedSubseq where
  sigma : Nat → Nat → Nat
  tau : Nat → Nat → Nat
  sigma_strict : ∀ m, StrictMono (sigma m)
  tau_strict : ∀ m, StrictMono (tau m)
  sigma_zero : sigma 0 = id
  sigma_succ : ∀ m, sigma (m + 1) = sigma m ∘ tau m

namespace NestedSubseq

private def diag (T : NestedSubseq) (m : Nat) : Nat := T.sigma (m + 1) m

private def tailComp (T : NestedSubseq) (q : Nat) : Nat → (Nat → Nat)
  | 0 => id
  | n + 1 => T.tailComp q n ∘ T.tau (q + 1 + n)

private def tailFactor (T : NestedSubseq) (q n : Nat) : Nat :=
  T.tailComp q n (q + n)

private theorem tailComp_strict (T : NestedSubseq) (q : Nat) :
    ∀ n, StrictMono (T.tailComp q n) := by
  intro n
  induction n with
  | zero => exact strictMono_id
  | succ n ih =>
      exact ih.comp (T.tau_strict (q + 1 + n))

private theorem sigma_factor (T : NestedSubseq) (q n : Nat) :
    T.sigma (q + n + 1) = T.sigma (q + 1) ∘ T.tailComp q n := by
  induction n with
  | zero =>
      simp only [Nat.add_zero, tailComp, Function.comp_id]
  | succ n ih =>
      rw [show q + (n + 1) + 1 = (q + n + 1) + 1 by omega]
      rw [T.sigma_succ (q + n + 1), ih]
      ext x
      simp only [tailComp, Function.comp_apply]
      rw [show q + n + 1 = q + 1 + n by omega]

private theorem tailFactor_strict (T : NestedSubseq) (q : Nat) :
    StrictMono (T.tailFactor q) := by
  apply strictMono_nat_of_lt_succ
  intro n
  dsimp only [tailFactor]
  rw [tailComp]
  simp only [Function.comp_apply]
  apply T.tailComp_strict q n
  have hlt : q + n < q + (n + 1) := by omega
  have hle := (T.tau_strict (q + 1 + n)).id_le (q + (n + 1))
  exact hlt.trans_le hle

private theorem diag_strict (T : NestedSubseq) : StrictMono T.diag := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [diag, diag, T.sigma_succ (n + 1)]
  simp only [Function.comp_apply]
  apply T.sigma_strict (n + 1)
  have hle := (T.tau_strict (n + 1)).id_le (n + 1)
  exact (Nat.lt_succ_self n).trans_le hle

private theorem diag_step_factor (T : NestedSubseq) (q n : Nat) :
    T.diag (q + n) =
      T.sigma q (T.tau q (T.tailFactor q n)) := by
  have hfactor := congrFun (T.sigma_factor q n) (q + n)
  rw [T.sigma_succ q] at hfactor
  simpa only [diag, tailFactor, Function.comp_apply] using hfactor

end NestedSubseq

structure StageConvergenceSelection
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P)
    (r : Real) (hr : 0 ≤ r) where
  phi : Nat → Nat
  phi_strict : StrictMono phi
  U : LiveSlot L inp.pack r → Set E
  C0 : LiveSlot L inp.pack r → Set E
  C1 : LiveSlot L inp.pack r → Set E
  aInf : (alpha : LiveSlot L inp.pack r) →
    Fin (inp.pack.A r) → E → Real
  Jinf : (alpha : LiveSlot L inp.pack r) →
    InterSlot L inp.pack r alpha → E → E
  Jbarinf : (alpha : LiveSlot L inp.pack r) →
    InterSlot L inp.pack r alpha → E → E
  gInf : LiveSlot L inp.pack r →
    E → (E →L[Real] E →L[Real] Real)
  convergence : HasStageJetConvergence inp P L hr phi phi_strict U C0 C1
    aInf Jinf Jbarinf gInf

private theorem HasStageRefine.payload_nonempty
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P)
    (r : Real) (hr : 0 ≤ r)
    (h : HasStageRefine inp P L r hr) :
    Nonempty (StageConvergenceSelection inp P L r hr) := by
  rcases h with ⟨phi, hphi, U, C0, C1, aInf, Jinf, Jbarinf, gInf, hdata⟩
  exact ⟨⟨phi, hphi, U, C0, C1, aInf, Jinf, Jbarinf, gInf, hdata⟩⟩

structure StageConvergenceSelectionOn
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P)
    (chart : NormalChartFamily (I := I) X)
    (r : Real) (hr : 0 ≤ r) where
  phi : Nat → Nat
  phi_strict : StrictMono phi
  V : LiveSlot L inp.pack r → Set E
  U : LiveSlot L inp.pack r → Set E
  C0 : LiveSlot L inp.pack r → Set E
  C1 : LiveSlot L inp.pack r → Set E
  aInf : (alpha : LiveSlot L inp.pack r) →
    Fin (inp.pack.A r) → E → Real
  Jinf : (alpha : LiveSlot L inp.pack r) →
    InterSlot L inp.pack r alpha → E → E
  Jbarinf : (alpha : LiveSlot L inp.pack r) →
    InterSlot L inp.pack r alpha → E → E
  gInf : LiveSlot L inp.pack r →
    E → (E →L[Real] E →L[Real] Real)
  convergence : HasStageJetConvergenceOn inp P L hr phi phi_strict chart
    V U C0 C1 aInf Jinf Jbarinf gInf

private theorem HasStageRefineOn.payload_nonempty
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P)
    (chart : NormalChartFamily (I := I) X)
    (r : Real) (hr : 0 ≤ r)
    (h : HasStageRefineOn inp P L chart r hr) :
    Nonempty (StageConvergenceSelectionOn inp P L chart r hr) := by
  rcases h with
    ⟨phi, hphi, V, U, C0, C1, aInf, Jinf, Jbarinf, gInf, hdata⟩
  exact
    ⟨⟨phi, hphi, V, U, C0, C1, aInf, Jinf, Jbarinf, gInf, hdata⟩⟩

structure StageSubsequence where
  sigma : Nat → Nat
  sigma_strict : StrictMono sigma

private noncomputable def choosePayload
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0)
    (S : StageSubsequence) (m : Nat) :
    StageConvergenceSelection inp P (L0.subseq S.sigma_strict) (m : Real)
      (Nat.cast_nonneg m) :=
  Classical.choice <| HasStageRefine.payload_nonempty inp P
    (L0.subseq S.sigma_strict) (m : Real) (Nat.cast_nonneg m) <|
      hseed.refine inp P L0 (L0.subseq S.sigma_strict)
        (NetLimitData.stable_subseq inp.decay P L0 S.sigma_strict hseed.1)
        (m : Real) (Nat.cast_nonneg m)

private noncomputable def nextState
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0)
    (S : StageSubsequence) (m : Nat) : StageSubsequence :=
  let d := choosePayload inp P L0 hseed S m
  ⟨S.sigma ∘ d.phi, S.sigma_strict.comp d.phi_strict⟩

noncomputable def stageSubsequence
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0) : Nat → StageSubsequence
  | 0 => ⟨id, strictMono_id⟩
  | m + 1 => nextState inp P L0 hseed
      (stageSubsequence inp P L0 hseed m) m

noncomputable def radiusConvergenceSelection
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0) (m : Nat) :=
  choosePayload inp P L0 hseed
    (stageSubsequence inp P L0 hseed m) m

private noncomputable def stageNested
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0) : NestedSubseq where
  sigma m := (stageSubsequence inp P L0 hseed m).sigma
  tau m := (radiusConvergenceSelection inp P L0 hseed m).phi
  sigma_strict m := (stageSubsequence inp P L0 hseed m).sigma_strict
  tau_strict m := (radiusConvergenceSelection inp P L0 hseed m).phi_strict
  sigma_zero := rfl
  sigma_succ m := by
    rw [stageSubsequence]
    rfl

def HasRadiusTail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0)
    (psi : Nat → Nat) (q : Nat) : Prop :=
  let S := stageSubsequence inp P L0 hseed q
  let d := radiusConvergenceSelection inp P L0 hseed q
  ∃ (rho : Nat → Nat) (hrho : StrictMono rho),
    (∀ n,
      (((L0.subseq S.sigma_strict).subseq
        (d.phi_strict.comp hrho)).φ n) = psi (q + n)) ∧
    HasStageJetConvergence inp P (L0.subseq S.sigma_strict)
      (Nat.cast_nonneg q) (d.phi ∘ rho) (d.phi_strict.comp hrho)
      d.U d.C0 d.C1 d.aInf d.Jinf d.Jbarinf d.gInf

theorem HasStageSeed.exists_radius_diag
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (hseed : HasStageSeed inp P L0) :
    ∃ (psi : Nat → Nat) (_hpsi : StrictMono psi),
      ∀ q : Nat, HasRadiusTail inp P L0 hseed psi q := by
  let T := stageNested inp P L0 hseed
  let psi := L0.φ ∘ T.diag
  have hpsi : StrictMono psi := L0.φ_mono.comp T.diag_strict
  refine ⟨psi, hpsi, ?_⟩
  intro q
  let S := stageSubsequence inp P L0 hseed q
  let d := radiusConvergenceSelection inp P L0 hseed q
  let rho := T.tailFactor q
  have hrho : StrictMono rho := T.tailFactor_strict q
  change ∃ (rho : Nat → Nat) (hrho : StrictMono rho),
    (∀ n,
      (((L0.subseq S.sigma_strict).subseq
        (d.phi_strict.comp hrho)).φ n) = psi (q + n)) ∧
    HasStageJetConvergence inp P (L0.subseq S.sigma_strict)
      (Nat.cast_nonneg q) (d.phi ∘ rho) (d.phi_strict.comp hrho)
      d.U d.C0 d.C1 d.aInf d.Jinf d.Jbarinf d.gInf
  refine ⟨rho, hrho, ?_, ?_⟩
  · intro n
    have hfactor := congrArg L0.φ (T.diag_step_factor q n)
    simpa only [NetLimitData.subseq_phi, Function.comp_apply, psi, T, S, d,
      rho, stageNested] using hfactor.symm
  · exact d.convergence.subseq inp P (L0.subseq S.sigma_strict)
      (Nat.cast_nonneg q) d.phi_strict d.U d.C0 d.C1 d.aInf
      d.Jinf d.Jbarinf d.gInf hrho

private noncomputable def choosePayloadOn
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (chart : NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart)
    (S : StageSubsequence) (m : Nat) :
    StageConvergenceSelectionOn inp P (L0.subseq S.sigma_strict) chart
      (m : Real) (Nat.cast_nonneg m) :=
  Classical.choice <| HasStageRefineOn.payload_nonempty inp P
    (L0.subseq S.sigma_strict) chart (m : Real)
    (Nat.cast_nonneg m) <|
      hseed.refine inp P L0 chart (L0.subseq S.sigma_strict)
        (NetLimitData.stable_subseq inp.decay P L0 S.sigma_strict hseed.1)
        (m : Real) (Nat.cast_nonneg m)

private noncomputable def nextStateOn
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (chart : NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart)
    (S : StageSubsequence) (m : Nat) : StageSubsequence :=
  let d := choosePayloadOn inp P L0 chart hseed S m
  ⟨S.sigma ∘ d.phi, S.sigma_strict.comp d.phi_strict⟩

noncomputable def stageSubsequenceOn
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (chart : NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart) : Nat → StageSubsequence
  | 0 => ⟨id, strictMono_id⟩
  | m + 1 => nextStateOn inp P L0 chart hseed
      (stageSubsequenceOn inp P L0 chart hseed m) m

noncomputable def radiusConvergenceSelectionOn
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (chart : NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart) (m : Nat) :=
  choosePayloadOn inp P L0 chart hseed
    (stageSubsequenceOn inp P L0 chart hseed m) m

private noncomputable def stageNestedOn
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (chart : NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart) : NestedSubseq where
  sigma m := (stageSubsequenceOn inp P L0 chart hseed m).sigma
  tau m := (radiusConvergenceSelectionOn inp P L0 chart hseed m).phi
  sigma_strict m :=
    (stageSubsequenceOn inp P L0 chart hseed m).sigma_strict
  tau_strict m :=
    (radiusConvergenceSelectionOn inp P L0 chart hseed m).phi_strict
  sigma_zero := rfl
  sigma_succ m := by
    rw [stageSubsequenceOn]
    rfl

def HasRadiusTailOn
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (chart : NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart)
    (psi : Nat → Nat) (q : Nat) : Prop :=
  let S := stageSubsequenceOn inp P L0 chart hseed q
  let d := radiusConvergenceSelectionOn inp P L0 chart hseed q
  ∃ (rho : Nat → Nat) (hrho : StrictMono rho),
    (∀ n,
      (((L0.subseq S.sigma_strict).subseq
        (d.phi_strict.comp hrho)).φ n) = psi (q + n)) ∧
    HasStageJetConvergenceOn inp P (L0.subseq S.sigma_strict)
      (Nat.cast_nonneg q) (d.phi ∘ rho) (d.phi_strict.comp hrho)
      chart d.V d.U d.C0 d.C1 d.aInf d.Jinf d.Jbarinf d.gInf

theorem HasStageSeedOn.exists_radius_diag
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (chart : NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart) :
    ∃ (psi : Nat → Nat) (_hpsi : StrictMono psi),
      ∀ q : Nat, HasRadiusTailOn inp P L0 chart hseed psi q := by
  let T := stageNestedOn inp P L0 chart hseed
  let psi := L0.φ ∘ T.diag
  have hpsi : StrictMono psi := L0.φ_mono.comp T.diag_strict
  refine ⟨psi, hpsi, ?_⟩
  intro q
  let S := stageSubsequenceOn inp P L0 chart hseed q
  let d := radiusConvergenceSelectionOn inp P L0 chart hseed q
  let rho := T.tailFactor q
  have hrho : StrictMono rho := T.tailFactor_strict q
  change ∃ (rho : Nat → Nat) (hrho : StrictMono rho),
    (∀ n,
      (((L0.subseq S.sigma_strict).subseq
        (d.phi_strict.comp hrho)).φ n) = psi (q + n)) ∧
    HasStageJetConvergenceOn inp P (L0.subseq S.sigma_strict)
      (Nat.cast_nonneg q) (d.phi ∘ rho) (d.phi_strict.comp hrho)
      chart d.V d.U d.C0 d.C1 d.aInf d.Jinf d.Jbarinf d.gInf
  refine ⟨rho, hrho, ?_, ?_⟩
  · intro n
    have hfactor := congrArg L0.φ (T.diag_step_factor q n)
    simpa only [NetLimitData.subseq_phi, Function.comp_apply, psi, T, S, d,
      rho, stageNestedOn] using hfactor.symm
  · exact d.convergence.subseq inp P (L0.subseq S.sigma_strict)
      (Nat.cast_nonneg q) d.phi_strict chart d.V d.U d.C0 d.C1
      d.aInf d.Jinf d.Jbarinf d.gInf hrho

theorem MetricCompactBase.exists_stage_diag
    (b : MetricCompactBase (I := I) X)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M) :
    ∃ (inp : MetricCompactnessAssumptions (I := I) X)
        (L0 : NetLimitData inp.decay inp.D
          (properMetricsOfCompleteConnected (I := I) hcomplete hconn))
        (hseed : HasStageSeed inp (properMetricsOfCompleteConnected (I := I) hcomplete hconn) L0)
        (psi : Nat → Nat) (_hpsi : StrictMono psi),
      ∀ q : Nat, HasRadiusTail inp (properMetricsOfCompleteConnected (I := I) hcomplete hconn)
        L0 hseed psi q := by
  obtain ⟨inp, L0, hseed⟩ := b.exists_stage_seed hcomplete hconn
  obtain ⟨psi, hpsi, htail⟩ :=
    hseed.exists_radius_diag inp (properMetricsOfCompleteConnected (I := I) hcomplete hconn)
      L0
  exact ⟨inp, L0, hseed, psi, hpsi, htail⟩

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageConstruction/Diagonal.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalCoordinates/Convergence.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry
namespace CheegerGromovCompactness

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace BoundedGeometryNormalChartData

theorem limit_accel_bounds
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (R : Real)
    (c : ∀ n : Nat, (X.obj n).M)
    (hc : ∀ n, hd.dist n (c n) (X.obj n).basepoint ≤ R)
    {gInf : E → E →L[Real] E →L[Real] Real}
    (hgInf_cd : ContDiffOn Real ∞ gInf
      (Metric.ball 0 (d.phaseRadius R)))
    (hgInf_lo : ∀ z ∈ Metric.ball (0 : E) (d.phaseRadius R), ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf z v v)
    (hg_convergence : MapCInfConvergenceOnCompacts
      (Metric.ball 0 (d.phaseRadius R))
      (fun n ↦ d.chartMetric n (c n)) gInf)
    (V : NNReal) :
    let aInf : E × E → E := fun z ↦ (MetricKoszul.metricSpray gInf z).2
    LipschitzOnWith (d.phaseK V) aInf
        (normalPhaseBox (d.phaseRadius R) V) ∧
      ∀ z ∈ normalPhaseBox (d.phaseRadius R) V,
        ‖aInf z‖ ≤ 3 * d.metricC 1 * (V : Real) ^ 2 := by
  let U : Set E := Metric.ball 0 (d.phaseRadius R)
  let g : Nat → E → E →L[Real] E →L[Real] Real :=
    fun n ↦ d.chartMetric n (c n)
  let a : Nat → E × E → E :=
    fun n ↦ by
      letI : TopologicalSpace (X.obj n).M := (X.obj n).topology
      letI : ChartedSpace H (X.obj n).M := (X.obj n).charted
      letI : IsManifold I ∞ (X.obj n).M := (X.obj n).smooth
      letI : SigmaCompactSpace (X.obj n).M := (X.obj n).sigmaCompact
      letI : T2Space (X.obj n).M := (X.obj n).t2
      letI : T2Space (TangentBundle I (X.obj n).M) :=
        (X.obj n).t2TangentBundle
      exact (d.chart n (c n)).accel (X.obj n).metric
  let aInf : E × E → E := fun z ↦ (MetricKoszul.metricSpray gInf z).2
  have hg_cd : ∀ n, ContDiffOn Real ∞ (g n) U := by
    intro n
    let : TopologicalSpace (X.obj n).M := (X.obj n).topology
    let : ChartedSpace H (X.obj n).M := (X.obj n).charted
    let : IsManifold I ∞ (X.obj n).M := (X.obj n).smooth
    let : T2Space (TangentBundle I (X.obj n).M) :=
      (X.obj n).t2TangentBundle
    have hrad : U ⊆ Metric.ball (0 : E) (d.chart n (c n)).radius := by
      exact (d.phaseRadius_chart (hc n)).trans <|
        Metric.ball_subset_ball (by
          nlinarith [(d.chart n (c n)).radius_pos])
    simpa only [U, g, BoundedGeometryNormalChartData.chartMetric] using
      (d.chart n (c n)).metric_cont_diff_on (X.obj n).metric
        Metric.isOpen_ball ((d.chart n (c n)).smooth_to.mono hrad)
  have hg_co : ∀ n z, z ∈ U → IsCoercive (g n z) := by
    intro n z hz
    let : TopologicalSpace (X.obj n).M := (X.obj n).topology
    let : ChartedSpace H (X.obj n).M := (X.obj n).charted
    let : IsManifold I ∞ (X.obj n).M := (X.obj n).smooth
    let : T2Space (TangentBundle I (X.obj n).M) :=
      (X.obj n).t2TangentBundle
    exact (d.metricBounds n (c n)).equiv.coercive
      (X.obj n).metric (d.phaseRadius_metric (hc n) hz)
  have hgInf_co : ∀ z, z ∈ U → IsCoercive (gInf z) := by
    intro z hz
    refine ⟨1 / 2, by norm_num, ?_⟩
    intro v
    simpa only [pow_two, mul_assoc] using hgInf_lo z hz v
  have hspray : MapCInfConvergenceOnCompacts (U ×ˢ (Set.univ : Set E))
      (fun n ↦ MetricKoszul.metricSpray (g n))
      (MetricKoszul.metricSpray gInf) :=
    normalGeodesicSpray_convergence Metric.isOpen_ball hg_cd hgInf_cd hg_co
      hgInf_co (by simpa only [U, g] using hg_convergence)
  have hacc_tendsto : ∀ z ∈ normalPhaseBox (d.phaseRadius R) V,
      Tendsto (fun n ↦ a n z) atTop (nhds (aInf z)) := by
    intro z hz
    have hspray_z := tendsto_of_cInf hspray ⟨hz.1, Set.mem_univ z.2⟩
    have hsnd : Tendsto
        (fun n ↦ (MetricKoszul.metricSpray (g n) z).2) atTop
        (nhds (MetricKoszul.metricSpray gInf z).2) :=
      (continuous_snd.tendsto _).comp hspray_z
    have heq : (fun n ↦ (MetricKoszul.metricSpray (g n) z).2) =
        fun n ↦ a n z := by
      funext n
      let : TopologicalSpace (X.obj n).M := (X.obj n).topology
      let : ChartedSpace H (X.obj n).M := (X.obj n).charted
      let : IsManifold I ∞ (X.obj n).M := (X.obj n).smooth
      let : SigmaCompactSpace (X.obj n).M := (X.obj n).sigmaCompact
      let : T2Space (X.obj n).M := (X.obj n).t2
      let : T2Space (TangentBundle I (X.obj n).M) :=
        (X.obj n).t2TangentBundle
      have hmetric := d.phaseRadius_metric (hc n) hz.1
      have hquarter := d.phaseRadius_chart (hc n) hz.1
      have hco : IsCoercive (g n z.1) :=
        (d.metricBounds n (c n)).equiv.coercive
          (X.obj n).metric hmetric
      rw [MetricKoszul.metricSpray_eq (g n) z hco]
      simpa only [g, a, BoundedGeometryNormalChartData.chartMetric] using
        ((d.chart n (c n)).accel_eq (X.obj n).metric z hquarter
          ((d.metricBounds n (c n)).equiv.coercive
            (X.obj n).metric hmetric)).symm
    rw [heq] at hsnd
    simpa only [aInf] using hsnd
  refine ⟨?_, ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hdist : Tendsto (fun n ↦ dist (a n x) (a n y)) atTop
        (nhds (dist (aInf x) (aInf y))) :=
      (continuous_dist.tendsto (aInf x, aInf y)).comp
        ((hacc_tendsto x hx).prodMk_nhds (hacc_tendsto y hy))
    refine le_of_tendsto hdist (Filter.Eventually.of_forall fun n ↦ ?_)
    let : TopologicalSpace (X.obj n).M := (X.obj n).topology
    let : ChartedSpace H (X.obj n).M := (X.obj n).charted
    let : IsManifold I ∞ (X.obj n).M := (X.obj n).smooth
    let : SigmaCompactSpace (X.obj n).M := (X.obj n).sigmaCompact
    let : T2Space (X.obj n).M := (X.obj n).t2
    let : T2Space (TangentBundle I (X.obj n).M) :=
      (X.obj n).t2TangentBundle
    have hlip := chartAccel_lip (I := I) (X.obj n).metric
      (d.chart n (c n)) (d.metricBounds n (c n))
      (d.phaseRadius_metric (hc n)) (d.phaseRadius_chart (hc n)) V
    rw [lipschitzOnWith_iff_dist_le_mul] at hlip
    simpa only [a, d.chartPhaseK_eq] using hlip x hx y hy
  · intro z hz
    have hnorm : Tendsto (fun n ↦ ‖a n z‖) atTop (nhds ‖aInf z‖) :=
      (continuous_norm.tendsto (aInf z)).comp (hacc_tendsto z hz)
    exact le_of_tendsto hnorm (Filter.Eventually.of_forall fun n ↦ by
      let : TopologicalSpace (X.obj n).M := (X.obj n).topology
      let : ChartedSpace H (X.obj n).M := (X.obj n).charted
      let : IsManifold I ∞ (X.obj n).M := (X.obj n).smooth
      let : SigmaCompactSpace (X.obj n).M := (X.obj n).sigmaCompact
      let : T2Space (X.obj n).M := (X.obj n).t2
      let : T2Space (TangentBundle I (X.obj n).M) :=
        (X.obj n).t2TangentBundle
      simpa only [a, BoundedGeometryNormalChartData.metricBounds] using
        chartAccel_norm (I := I) (X.obj n).metric
          (d.chart n (c n)) (d.metricBounds n (c n))
          (d.phaseRadius_metric (hc n)) (d.phaseRadius_chart (hc n))
          V z hz)

theorem exists_limit_phase
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (R : Real)
    (c : ∀ n : Nat, (X.obj n).M)
    (hc : ∀ n, hd.dist n (c n) (X.obj n).basepoint ≤ R)
    {gInf : E → E →L[Real] E →L[Real] Real}
    (hgInf_cd : ContDiffOn Real ∞ gInf
      (Metric.ball 0 (d.phaseRadius R)))
    (hgInf_lo : ∀ z ∈ Metric.ball (0 : E) (d.phaseRadius R), ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf z v v)
    (hg_convergence : MapCInfConvergenceOnCompacts
      (Metric.ball 0 (d.phaseRadius R))
      (fun n ↦ d.chartMetric n (c n)) gInf)
    (q : NNReal) (hq : 0 < q)
    (hqPos : 4 * (q : Real) < d.phaseRadius R)
    (hqAcc : 3 * d.metricC 1 * (2 * (q : Real)) ^ 2 ≤ (q : Real)) :
    ∃ ΦInf : (E × E) → Real → E × E,
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ΦInf z 0 = z) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        IsIntegralCurveOn (ΦInf z)
          (fun _ ↦ MetricKoszul.metricSpray gInf) (Icc 0 1)) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        ∀ t ∈ Icc (0 : Real) 1,
          (ΦInf z t).1 ∈ Metric.ball 0 (d.phaseRadius R)) ∧
      ΦInf 0 1 = 0 ∧
      ApproximatesLinearOn (fun z ↦ (z.1, (ΦInf z 1).1))
        PhaseFlow.freeDiag (Metric.closedBall (0 : E × E) q)
        (PhaseFlow.phaseErr (d.phaseK (2 * q))) ∧
      ContDiffOn Real ∞ (fun z ↦ (z.1, (ΦInf z 1).1))
        (Metric.ball (0 : E × E) q) := by
  let U : Set E := Metric.ball 0 (d.phaseRadius R)
  let phaseU : Set (E × E) := U ×ˢ (Set.univ : Set E)
  let aInf : E × E → E := fun z ↦ (MetricKoszul.metricSpray gInf z).2
  let P : NNReal := 4 * q
  let V : NNReal := 2 * q
  let half : NNReal := 1 / 2
  let A : NNReal :=
    ⟨3 * d.metricC 1 * (V : Real) ^ 2,
      mul_nonneg (mul_nonneg (by norm_num) (d.metricC_nonneg 1))
        (sq_nonneg _)⟩
  have hP : 0 < P := by dsimp only [P]; positivity
  have hV : 0 < V := by dsimp only [V]; positivity
  obtain ⟨haLipFull, haNormFull⟩ :=
    d.limit_accel_bounds R c hc hgInf_cd hgInf_lo hg_convergence V
  have hbox : PhaseFlow.phaseBox (E := E) P V ⊆
      normalPhaseBox (d.phaseRadius R) V := by
    intro z hz
    refine ⟨?_, hz.2⟩
    rw [mem_ball_zero_iff]
    exact hz.1.trans_lt (by
      with_unfolding_all exact hqPos)
  have haLip : LipschitzOnWith (d.phaseK V) aInf
      (PhaseFlow.phaseBox (E := E) P V) := haLipFull.mono hbox
  have haNorm : ∀ z ∈ PhaseFlow.phaseBox (E := E) P V,
      ‖aInf z‖ ≤ (A : Real) := by
    intro z hz
    with_unfolding_all exact haNormFull z (hbox hz)
  have hVP : V ≤ half * P := by
    rw [← NNReal.coe_le_coe]
    change (2 : Real) * (q : Real) ≤ (1 / 2 : Real) * (4 * (q : Real))
    nlinarith
  have hAV : A ≤ half * V := by
    rw [← NNReal.coe_le_coe]
    change 3 * d.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (1 / 2 : Real) * (2 * (q : Real))
    nlinarith [hqAcc]
  have hhalf : (half : Real) ≤ 1 - (half : Real) := by norm_num [half]
  obtain ⟨ΦInf, hΦ⟩ := PhaseFlow.exists_fenced_sym (E := E)
    hP hV haLip haNorm hVP hAV hhalf
  have hqP : q ≤ half * P := by
    rw [← NNReal.coe_le_coe]
    change (q : Real) ≤ (1 / 2 : Real) * (4 * (q : Real))
    nlinarith [q.coe_nonneg]
  have hqV : q ≤ half * V := by
    rw [← NNReal.coe_le_coe]
    change (q : Real) ≤ (1 / 2 : Real) * (2 * (q : Real))
    nlinarith
  have hscale := PhaseFlow.scale_maps_ball (E := E) hP hV hqP hqV
  have hspec := fun z (hz : z ∈ Metric.closedBall (0 : E × E) q) ↦
    hΦ z (hscale hz)
  have hinit : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ΦInf z 0 = z := fun z hz ↦ (hspec z hz).1
  have hcont : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ContinuousOn (ΦInf z) (Icc (-1) 1) := fun z hz ↦ (hspec z hz).2.1
  have hwithin : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ∀ t ∈ Icc (-1 : Real) 1,
        HasDerivWithinAt (ΦInf z)
          (PhaseFlow.phaseField aInf (ΦInf z t)) (Icc (-1) 1) t :=
    fun z hz ↦ (hspec z hz).2.2.1
  have hderiv : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ∀ t ∈ Ioo (-1 : Real) 1,
        HasDerivAt (ΦInf z) (PhaseFlow.phaseField aInf (ΦInf z t)) t :=
    fun z hz ↦ (hspec z hz).2.2.2.1
  have hmem : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ∀ t ∈ Icc (-1 : Real) 1,
        ΦInf z t ∈ PhaseFlow.phaseBox P V :=
    fun z hz ↦ (hspec z hz).2.2.2.2
  have hsmall : Icc (0 : Real) 1 ⊆ Icc (-1) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hcurve : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      IsIntegralCurveOn (ΦInf z)
        (fun _ ↦ MetricKoszul.metricSpray gInf) (Icc 0 1) := by
    intro z hz t ht
    have hder := (hwithin z hz t (hsmall ht)).mono hsmall
    simpa only [aInf, PhaseFlow.phaseField,
      MetricKoszul.metricSpray] using hder
  have hstay : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ∀ t ∈ Icc (0 : Real) 1,
        (ΦInf z t).1 ∈ U := by
    intro z hz t ht
    have hpos := (hmem z hz t (hsmall ht)).1
    simpa only [U, mem_ball_zero_iff] using hpos.trans_lt (by
      with_unfolding_all exact hqPos)
  have hcont01 : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ContinuousOn (ΦInf z) (Icc 0 1) :=
    fun z hz ↦ (hcont z hz).mono hsmall
  have hderiv01 : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ∀ t ∈ Ico (0 : Real) 1,
        HasDerivWithinAt (ΦInf z)
          (PhaseFlow.phaseField aInf (ΦInf z t)) (Ici t) t := by
    intro z hz t ht
    exact (hderiv z hz t ⟨by linarith [ht.1], ht.2⟩).hasDerivWithinAt
  have happ := PhaseFlow.phase_diag_approx haLip hinit hcont01 hderiv01
    (fun z hz t ht ↦ hmem z hz t (hsmall ⟨ht.1, ht.2.le⟩))
  have hzeroMem : (0 : E × E) ∈ Metric.closedBall (0 : E × E) q := by
    simp only [Metric.mem_closedBall, dist_self, q.coe_nonneg]
  have hzeroCurve : IsIntegralCurveOn (fun _ : Real ↦ (0 : E × E))
      (fun _ ↦ MetricKoszul.metricSpray gInf) (Icc 0 1) := by
    intro t _ht
    convert hasDerivWithinAt_const (x := t) (s := Icc (0 : Real) 1)
      (c := (0 : E × E)) using 1 ; simp [MetricKoszul.metricSpray]
  have hspraySmooth : ContDiffOn Real ∞ (MetricKoszul.metricSpray gInf)
      phaseU := by
    apply MetricKoszul.metricSpray_contDiffOn Metric.isOpen_ball hgInf_cd
    intro z hz
    refine ⟨1 / 2, by norm_num, ?_⟩
    intro v
    simpa only [pow_two, mul_assoc] using hgInf_lo z hz v
  have hzeroStay : Set.MapsTo (fun _ : Real ↦ (0 : E × E))
      (Icc (0 : Real) 1) phaseU := by
    intro t _ht
    refine ⟨?_, Set.mem_univ _⟩
    change (0 : E) ∈ Metric.ball 0 (d.phaseRadius R)
    simpa only [Metric.mem_ball, dist_self] using d.phaseRadius_pos R
  have hzeroEq : Set.EqOn (ΦInf 0) (fun _ : Real ↦ (0 : E × E))
      (Icc (0 : Real) 1) :=
    Analysis.ODE.Flow.orbit_unique_Icc_on (Ω := phaseU)
      (Metric.isOpen_ball.prod isOpen_univ) hspraySmooth
      (hcurve 0 hzeroMem) hzeroCurve
      (fun t ht ↦ ⟨hstay 0 hzeroMem t ht, Set.mem_univ _⟩)
      hzeroStay (hinit 0 hzeroMem)
  have hzeroEnd : ΦInf 0 1 = 0 := hzeroEq (by norm_num)
  have hslice : ContDiffOn Real ∞ (fun z ↦ ΦInf z 1)
      (Metric.ball (0 : E × E) q) := by
    exact Analysis.ODE.Flow.flow_slice_right_on
      (P := E × E) (E := E × E) (A := Metric.ball (0 : E × E) q)
      (a := 0) (b := 1) (a₀ := id) (γ := ΦInf)
      (Metric.isOpen_ball.prod isOpen_univ) hspraySmooth Metric.isOpen_ball
      contDiff_id.contDiffOn
      (fun z hz ↦ ⟨hinit z (Metric.ball_subset_closedBall hz),
        hcurve z (Metric.ball_subset_closedBall hz)⟩)
      (fun z hz t ht ↦ ⟨hstay z (Metric.ball_subset_closedBall hz) t ht,
        Set.mem_univ _⟩) 1 (by norm_num)
  have hendSmooth : ContDiffOn Real ∞
      (fun z ↦ (z.1, (ΦInf z 1).1)) (Metric.ball (0 : E × E) q) :=
    (contDiff_fst.contDiffOn : ContDiffOn Real ∞
      (fun z : E × E ↦ z.1) _).prodMk hslice.fst
  exact ⟨ΦInf, hinit, hcurve, hstay, hzeroEnd, happ, hendSmooth⟩

theorem exists_limit_diag
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd) (R : Real)
    (c : ∀ n : Nat, (X.obj n).M)
    (hc : ∀ n, hd.dist n (c n) (X.obj n).basepoint ≤ R)
    {gInf : E → E →L[Real] E →L[Real] Real}
    (hgInf_cd : ContDiffOn Real ∞ gInf
      (Metric.ball 0 (d.phaseRadius R)))
    (hgInf_lo : ∀ z ∈ Metric.ball (0 : E) (d.phaseRadius R), ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf z v v)
    (hg_convergence : MapCInfConvergenceOnCompacts
      (Metric.ball 0 (d.phaseRadius R))
      (fun n ↦ d.chartMetric n (c n)) gInf)
    (q : NNReal) (hq : 0 < q)
    (hqPos : 4 * (q : Real) < d.phaseRadius R)
    (hqAcc : 3 * d.metricC 1 * (2 * (q : Real)) ^ 2 ≤ (q : Real))
    (herr : PhaseFlow.phaseErr (d.phaseK (2 * q)) <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹) :
    ∃ (ΦInf : (E × E) → Real → E × E)
        (eInf : OpenPartialHomeomorph (E × E) (E × E))
        (deltaInf : Real),
      0 < deltaInf ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ΦInf z 0 = z) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        IsIntegralCurveOn (ΦInf z)
          (fun _ ↦ MetricKoszul.metricSpray gInf) (Icc 0 1)) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        ∀ t ∈ Icc (0 : Real) 1,
          (ΦInf z t).1 ∈ Metric.ball 0 (d.phaseRadius R)) ∧
      eInf.source = Metric.ball (0 : E × E) q ∧
      eInf 0 = 0 ∧
      (eInf : E × E → E × E) =
        (fun z ↦ (z.1, (ΦInf z 1).1)) ∧
      Metric.closedBall (0 : E × E) deltaInf ⊆ eInf.target ∧
      ContDiffOn Real ∞ (eInf : E × E → E × E) eInf.source ∧
      ContDiffOn Real ∞ eInf.symm eInf.target ∧
      (∀ z ∈ Metric.ball (0 : E) q,
        (z, z) ∈ eInf.target ∧ eInf.symm (z, z) = (z, 0)) ∧
      ApproximatesLinearOn
        (eInf.symm : E × E → E × E)
        ((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))
        eInf.target
        (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊ *
          (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊⁻¹ -
            PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (d.phaseK (2 * q))) := by
  obtain ⟨ΦInf, hinit, hcurve, hstay, hzeroEnd, happ, hendSmooth⟩ :=
    d.exists_limit_phase R c hc hgInf_cd hgInf_lo hg_convergence q hq hqPos hqAcc
  let f : E × E → E × E := fun z ↦ (z.1, (ΦInf z 1).1)
  obtain ⟨eInf, deltaInf, hdeltaInf, hsource, hcoe, htarget,
      _hdeltaEq, hinvApprox⟩ :=
    PhaseFlow.exists_quant_inv_bi hq (by simpa only [f] using happ) herr
  have hfzero : f 0 = 0 := by
    dsimp only [f]
    rw [hzeroEnd]
    rfl
  have hcoe_f : (eInf : E × E → E × E) = f := by
    simpa only [f] using hcoe
  have hezero : eInf 0 = 0 := by
    rw [hcoe_f]
    exact hfzero
  have htarget' : Metric.closedBall (0 : E × E) deltaInf ⊆
      eInf.target := by
    have hcenter : ((0 : E × E).1, (ΦInf 0 1).1) = (0 : E × E) := by
      rw [hzeroEnd]
      rfl
    rw [hcenter] at htarget
    exact htarget
  have hforwardSmooth : ContDiffOn Real ∞
      (eInf : E × E → E × E) eInf.source := by
    rw [hsource, hcoe_f]
    simpa only [f] using hendSmooth
  have happClosed : ApproximatesLinearOn f
      PhaseFlow.freeDiag (Metric.closedBall (0 : E × E) q)
      (PhaseFlow.phaseErr (d.phaseK (2 * q))) := by
    simpa only [f] using happ
  have happOpen : ApproximatesLinearOn f
      PhaseFlow.freeDiag (Metric.ball (0 : E × E) q)
      (PhaseFlow.phaseErr (d.phaseK (2 * q))) :=
    happClosed.mono_set Metric.ball_subset_closedBall
  have hendSmooth_f : ContDiffOn Real ∞ f
      (Metric.ball (0 : E × E) q) := by
    simpa only [f] using hendSmooth
  have hinvSmooth : ContDiffOn Real ∞ eInf.symm eInf.target :=
    PhaseFlow.inv_smooth_of_approx (A := PhaseFlow.freeDiagCLE (E := E)) happOpen (Or.inr herr)
      Metric.isOpen_ball hendSmooth_f eInf hsource hcoe_f
  have hdiagInv : ∀ z ∈ Metric.ball (0 : E) q,
      (z, z) ∈ eInf.target ∧ eInf.symm (z, z) = (z, 0) := by
    intro z hz
    have hpClosed : (z, 0) ∈ Metric.closedBall (0 : E × E) q := by
      have hzClosed := Metric.ball_subset_closedBall hz
      rw [Metric.mem_closedBall] at hzClosed ⊢
      rw [Prod.dist_eq]
      change max (dist z (0 : E)) (dist (0 : E) 0) ≤ (q : Real)
      simpa only [dist_self, max_eq_left dist_nonneg] using hzClosed
    have hpOpen : (z, 0) ∈ Metric.ball (0 : E × E) q := by
      rw [Metric.mem_ball] at hz ⊢
      rw [Prod.dist_eq]
      change max (dist z (0 : E)) (dist (0 : E) 0) < (q : Real)
      simpa only [dist_self, max_eq_left dist_nonneg] using hz
    have hconstCurve : IsIntegralCurveOn (fun _ : Real ↦ (z, 0))
        (fun _ ↦ MetricKoszul.metricSpray gInf) (Icc 0 1) := by
      intro t _ht
      convert hasDerivWithinAt_const (x := t) (s := Icc (0 : Real) 1)
        (c := (z, (0 : E))) using 1 ; simp [MetricKoszul.metricSpray]
    let phaseU : Set (E × E) :=
      Metric.ball (0 : E) (d.phaseRadius R) ×ˢ Set.univ
    have hspraySmooth : ContDiffOn Real ∞ (MetricKoszul.metricSpray gInf)
        phaseU := by
      apply MetricKoszul.metricSpray_contDiffOn Metric.isOpen_ball hgInf_cd
      intro w hw
      refine ⟨1 / 2, by norm_num, ?_⟩
      intro v
      simpa only [pow_two, mul_assoc] using hgInf_lo w hw v
    have hzPhase : z ∈ Metric.ball (0 : E) (d.phaseRadius R) := by
      rw [Metric.mem_ball] at hz ⊢
      have hqReal : (q : Real) < d.phaseRadius R := by
        nlinarith [q.coe_nonneg]
      exact hz.trans hqReal
    have hconstStay : Set.MapsTo (fun _ : Real ↦ (z, 0))
        (Icc (0 : Real) 1) phaseU := by
      intro t _ht
      exact ⟨hzPhase, Set.mem_univ _⟩
    have horbit : Set.EqOn (ΦInf (z, 0)) (fun _ : Real ↦ (z, 0))
        (Icc (0 : Real) 1) :=
      Analysis.ODE.Flow.orbit_unique_Icc_on (Ω := phaseU)
        (Metric.isOpen_ball.prod isOpen_univ) hspraySmooth
        (hcurve (z, 0) hpClosed) hconstCurve
        (fun t ht ↦ ⟨hstay (z, 0) hpClosed t ht, Set.mem_univ _⟩)
        hconstStay (hinit (z, 0) hpClosed)
    have hend : ΦInf (z, 0) 1 = (z, 0) := horbit (by norm_num)
    have heval : eInf (z, 0) = (z, z) := by
      rw [hcoe_f]
      dsimp only [f]
      rw [hend]
    have hpSource : (z, 0) ∈ eInf.source := by
      simpa only [hsource] using hpOpen
    have htargetDiag := eInf.map_source hpSource
    rw [heval] at htargetDiag
    have hleft := eInf.left_inv hpSource
    rw [heval] at hleft
    exact ⟨htargetDiag, hleft⟩
  exact ⟨ΦInf, eInf, deltaInf, hdeltaInf, hinit, hcurve, hstay,
    hsource, hezero, hcoe, htarget', hforwardSmooth, hinvSmooth,
    hdiagInv, hinvApprox⟩

private theorem exists_stage_flow
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (R : Real) (n : Nat) (x : (X.obj n).M)
    (hx : hd.dist n x (X.obj n).basepoint ≤ R)
    (q : NNReal) (hq : 0 < q)
    (hqWide : 6 * (q : Real) < d.phaseRadius R)
    (hqAcc : 3 * d.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real))
    (herr : PhaseFlow.phaseErr (d.phaseK (2 * q)) <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹) :
    ∃ (Φ : (E × E) → Real → E × E)
        (e : OpenPartialHomeomorph (E × E) (E × E)) (delta : Real),
      0 < delta ∧
      delta = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ -
          PhaseFlow.phaseErr (d.phaseK (2 * q)) : NNReal) : Real) *
        ((q : Real) / 2) ∧
      IsNormalDiag (I := I) (X.obj n) (hcomplete.complete n) (hconn n)
        x q delta e (c := d.chart n x) ∧
      NormalDiagFence (I := I) (X.obj n) x q e
        (c := d.chart n x) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        IsIntegralCurveOn (Φ z)
          (fun _ ↦ MetricKoszul.metricSpray (d.chartMetric n x))
          (Icc 0 1)) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        ∀ t ∈ Icc (0 : Real) 1,
          (Φ z t).1 ∈ Metric.ball 0 (d.phaseRadius R)) ∧
      (e : E × E → E × E) = (fun z ↦ (z.1, (Φ z 1).1)) ∧
      ApproximatesLinearOn
        (e.symm : E × E → E × E)
        ((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))
        e.target
        (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊ *
          (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊⁻¹ -
            PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (d.phaseK (2 * q))) := by
  let : TopologicalSpace (X.obj n).M := (X.obj n).topology
  let : ChartedSpace H (X.obj n).M := (X.obj n).charted
  let : IsManifold I ∞ (X.obj n).M := (X.obj n).smooth
  let : IsManifold I 1 (X.obj n).M := IsManifold.of_le
    (I := I) (M := (X.obj n).M) (n := ∞) (by decide)
  let : SigmaCompactSpace (X.obj n).M := (X.obj n).sigmaCompact
  let : T2Space (X.obj n).M := (X.obj n).t2
  let : ConnectedSpace (X.obj n).M := hconn n
  let : T2Space (TangentBundle I (X.obj n).M) :=
    (X.obj n).t2TangentBundle
  let : TopologicalSpace.MetrizableSpace (X.obj n).M :=
    Manifold.metrizableSpace I (X.obj n).M
  let : T3Space (X.obj n).M := inferInstance
  let : RiemannianBundle
      (fun y : (X.obj n).M ↦ TangentSpace I y) :=
    (X.obj n).riemBundle (I := I)
  let : (y : (X.obj n).M) →
      InnerProductSpace Real (TangentSpace I y) :=
    (X.obj n).riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun y : (X.obj n).M ↦ TangentSpace I y) :=
    (X.obj n).riemBundle_cont (I := I)
  let : EMetricSpace (X.obj n).M := (X.obj n).emetricSpace (I := I)
  let : CompleteSpace (X.obj n).M :=
    MetricComplete.complete (I := I) (X.obj n) (hcomplete.complete n)
  let c := d.chart n x
  let b := d.metricBounds n x
  have hrMetric : Metric.ball (0 : E) (d.phaseRadius R) ⊆
      Metric.ball (0 : E) b.radius := by
    simpa only [b] using d.phaseRadius_metric hx
  have hrQuarter : Metric.ball (0 : E) (d.phaseRadius R) ⊆
      Metric.ball (0 : E) (c.radius / 4) := by
    simpa only [c] using d.phaseRadius_chart hx
  have hqAcc' :
      3 * b.C 1 * (2 * (q : Real)) ^ 2 ≤
        (2 / 3 : Real) * (q : Real) := by
    simpa only [b, BoundedGeometryNormalChartData.metricBounds] using hqAcc
  have herr' : PhaseFlow.phaseErr
      (chartPhaseK (X.obj n).metric b (2 * q)) <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ := by
    simpa only [b, d.chartPhaseK_eq] using herr
  obtain ⟨Φ, hΦ0, hΦcont, hΦwithin, _hΦat, hΦbox, hΦzero,
      happrox, hΦsmooth⟩ :=
    exists_chartBiflow (I := I) (X.obj n).metric c b
      hrMetric hrQuarter q hq hqWide hqAcc'
  obtain ⟨e, delta, hdelta, hsource, hcoe, htarget, hdeltaEq,
      hinvApprox⟩ :=
    PhaseFlow.exists_quant_inv_bi hq happrox herr'
  have happroxOpen : ApproximatesLinearOn
      (fun z ↦ (z.1, (Φ z 1).1))
      (PhaseFlow.freeDiagCLE (E := E) : (E × E) →L[Real] (E × E))
      (Metric.ball (0 : E × E) q)
      (PhaseFlow.phaseErr (chartPhaseK (X.obj n).metric b (2 * q))) := by
    simpa only [PhaseFlow.freeDiagCLE_coe] using
      happrox.mono_set Metric.ball_subset_closedBall
  have hinvSmooth : ContDiffOn Real ∞ e.symm e.target :=
    PhaseFlow.inv_smooth_of_approx happroxOpen (Or.inr herr')
      Metric.isOpen_ball hΦsmooth e hsource hcoe
  have heZero : e 0 = 0 := by
    rw [hcoe]
    simp only [Prod.fst_zero, hΦzero]
    rfl
  have heSmooth : ContDiffOn Real ∞ (e : E × E → E × E) e.source := by
    rw [hsource, hcoe]
    exact hΦsmooth
  have htargetE : Metric.closedBall (e 0) delta ⊆ e.target := by
    simpa only [hcoe] using htarget
  have htarget' : Metric.closedBall (0 : E × E) delta ⊆ e.target := by
    simpa only [heZero] using htargetE
  have hdiag : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      normalPair (I := I) (X.obj n) x (e z) (c := c) =
        diagExp (I := I) (X.obj n).metric
          (normal_enorm (I := I) (X.obj n))
          (normalTangent (I := I) (X.obj n) x z (c := c)) := by
    intro z hz
    have hzdiag := chart_end_eq_diag (I := I) (X.obj n)
      (hcomplete.complete n) (hconn n) x c
      hrQuarter (hΦcont z hz) (hΦwithin z hz) (hΦbox z hz)
    rw [hcoe]
    simpa only [hΦ0 z hz] using hzdiag
  have hIsDiag : IsNormalDiag (I := I) (X.obj n)
      (hcomplete.complete n) (hconn n) x q delta e (c := c) := by
    change e.source = Metric.ball (0 : E × E) q ∧
      e 0 = 0 ∧
      ContDiffOn Real ∞ (e : E × E → E × E) e.source ∧
      Metric.closedBall (0 : E × E) delta ⊆ e.target ∧
      ContDiffOn Real ∞ e.symm e.target ∧
      ∀ z ∈ Metric.closedBall (0 : E × E) q,
        normalPair (I := I) (X.obj n) x (e z) (c := c) =
          diagExp (I := I) (X.obj n).metric
            (normal_enorm (I := I) (X.obj n))
            (normalTangent (I := I) (X.obj n) x z (c := c))
    exact ⟨hsource, heZero, heSmooth, htarget', hinvSmooth, hdiag⟩
  have hrChart : Metric.ball (0 : E) (d.phaseRadius R) ⊆
      Metric.ball (0 : E) c.radius := by
    intro z hz
    exact Metric.ball_subset_ball (by nlinarith [c.radius_pos])
      (hrQuarter hz)
  have hfence : NormalDiagFence (I := I) (X.obj n) x q e
      (c := c) := by
    intro z hz
    have hzNorm : ‖z‖ ≤ (q : Real) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hqr : (q : Real) < d.phaseRadius R := by
      nlinarith [hqWide]
    have hzFirst : z.1 ∈ Metric.ball (0 : E) (d.phaseRadius R) := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (norm_fst_le z).trans_lt (hzNorm.trans_lt hqr)
    have htime : (1 : Real) ∈ Set.Icc (-1) 1 := by norm_num
    have hzEnd : (Φ z 1).1 ∈ Metric.ball (0 : E) (d.phaseRadius R) :=
      (hΦbox z hz 1 htime).1
    rw [hcoe]
    exact ⟨hrChart hzFirst, hrChart hzFirst, hrChart hzEnd⟩
  have hsmall : Icc (0 : Real) 1 ⊆ Icc (-1) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hcurve : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      IsIntegralCurveOn (Φ z)
        (fun _ ↦ MetricKoszul.metricSpray (d.chartMetric n x))
        (Icc 0 1) := by
    intro z hz t ht
    have hder := (hΦwithin z hz t (hsmall ht)).mono hsmall
    have hpos := (hΦbox z hz t (hsmall ht)).1
    have hmetric := hrMetric hpos
    have hquarter := hrQuarter hpos
    have hco : IsCoercive (d.chartMetric n x (Φ z t).1) := by
      exact b.equiv.coercive (X.obj n).metric hmetric
    have hfield :
        PhaseFlow.phaseField (c.accel (X.obj n).metric) (Φ z t) =
          MetricKoszul.metricSpray (d.chartMetric n x) (Φ z t) := by
      rw [MetricKoszul.metricSpray_eq _ _ hco]
      apply Prod.ext
      · rfl
      · simpa only [c, b, BoundedGeometryNormalChartData.chartMetric,
          PhaseFlow.phaseField] using
          (c.accel_eq (X.obj n).metric (Φ z t) hquarter
            (b.equiv.coercive (X.obj n).metric hmetric))
    rwa [hfield] at hder
  have hstay : ∀ z ∈ Metric.closedBall (0 : E × E) q,
      ∀ t ∈ Icc (0 : Real) 1,
        (Φ z t).1 ∈ Metric.ball 0 (d.phaseRadius R) := by
    intro z hz t ht
    exact (hΦbox z hz t (hsmall ht)).1
  exact ⟨Φ, e, delta, hdelta,
    by simpa only [b, d.chartPhaseK_eq] using hdeltaEq,
    by simpa only [c] using hIsDiag,
    by simpa only [c] using hfence, hΦ0, hcurve, hstay, hcoe,
    by simpa only [b, d.chartPhaseK_eq] using hinvApprox⟩

theorem exists_diagInv_convergence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (R : Real) (c : ∀ n : Nat, (X.obj n).M)
    (hc : ∀ n, hd.dist n (c n) (X.obj n).basepoint ≤ R)
    (qStage qInf : NNReal) (hqInf : 0 < qInf)
    (hqInf_lt : qInf < qStage) (delta deltaInf : Real)
    (hdelta : 0 < delta) (hdeltaInf : 0 < deltaInf)
    {gInf : E → E →L[Real] E →L[Real] Real}
    (hgInf_cd : ContDiffOn Real ∞ gInf
      (Metric.ball 0 (d.phaseRadius R)))
    (hgInf_lo : ∀ z ∈ Metric.ball (0 : E) (d.phaseRadius R), ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf z v v)
    (hg_convergence : MapCInfConvergenceOnCompacts
      (Metric.ball 0 (d.phaseRadius R))
      (fun n ↦ d.chartMetric n (c n)) gInf)
    {Φ : Nat → (E × E) → Real → E × E}
    {ΦInf : (E × E) → Real → E × E}
    {e : Nat → OpenPartialHomeomorph (E × E) (E × E)}
    {eInf : OpenPartialHomeomorph (E × E) (E × E)}
    (hΦ : ∀ n z, z ∈ Metric.closedBall (0 : E × E) qStage →
      Φ n z 0 = z ∧
      IsIntegralCurveOn (Φ n z)
        (fun _ ↦ MetricKoszul.metricSpray (d.chartMetric n (c n)))
        (Icc 0 1))
    (hΦInf : ∀ z, z ∈ Metric.closedBall (0 : E × E) qInf →
      ΦInf z 0 = z ∧
      IsIntegralCurveOn (ΦInf z)
        (fun _ ↦ MetricKoszul.metricSpray gInf) (Icc 0 1))
    (hstay : ∀ n z, z ∈ Metric.closedBall (0 : E × E) qStage →
      ∀ t ∈ Icc (0 : Real) 1,
        (Φ n z t).1 ∈ Metric.ball 0 (d.phaseRadius R))
    (hstayInf : ∀ z, z ∈ Metric.closedBall (0 : E × E) qInf →
      ∀ t ∈ Icc (0 : Real) 1,
        (ΦInf z t).1 ∈ Metric.ball 0 (d.phaseRadius R))
    (he : ∀ n, (e n : E × E → E × E) =
      fun z ↦ (z.1, (Φ n z 1).1))
    (heInf : (eInf : E × E → E × E) =
      fun z ↦ (z.1, (ΦInf z 1).1))
    (hdiag : ∀ n, IsNormalDiag (I := I) (X.obj n)
      (hcomplete.complete n) (hconn n) (c n) qStage delta (e n)
      (c := d.chart n (c n)))
    (hInf_source : eInf.source = Metric.ball (0 : E × E) qInf)
    (hInf_zero : eInf 0 = 0)
    (hInf_cd : ContDiffOn Real ∞ (eInf : E × E → E × E)
      eInf.source)
    (hInf_target : Metric.closedBall (0 : E × E) deltaInf ⊆
      eInf.target)
    (hInf_symm_cd : ContDiffOn Real ∞ eInf.symm eInf.target) :
    MapCInfConvergenceOnCompacts (Metric.ball (0 : E × E) qInf)
        (fun n ↦ (e n : E × E → E × E)) eInf ∧
      ∃ delta₀ : Real,
        0 < delta₀ ∧ delta₀ < min delta deltaInf ∧
        eInf.symm '' Metric.closedBall 0 delta₀ ⊆
          Metric.ball 0 qInf ∧
        Filter.Eventually
          (fun n : Nat ↦ Set.MapsTo (e n).symm
            (Metric.closedBall 0 delta₀)
            (Metric.ball 0 qInf)) Filter.atTop ∧
        MapCInfConvergenceOnCompacts (Metric.ball 0 delta₀)
          (fun n ↦ ((e n).symm : E × E → E × E)) eInf.symm := by
  let U : Set E := Metric.ball 0 (d.phaseRadius R)
  let Q : Set (E × E) := Metric.ball 0 qInf
  have hg_cd : ∀ n, ContDiffOn Real ∞ (d.chartMetric n (c n)) U := by
    intro n
    let : TopologicalSpace (X.obj n).M := (X.obj n).topology
    let : ChartedSpace H (X.obj n).M := (X.obj n).charted
    let : IsManifold I ∞ (X.obj n).M := (X.obj n).smooth
    let : T2Space (X.obj n).M := (X.obj n).t2
    let : T2Space (TangentBundle I (X.obj n).M) :=
      (X.obj n).t2TangentBundle
    have hrad : U ⊆ Metric.ball (0 : E) (d.chart n (c n)).radius := by
      exact (d.phaseRadius_chart (hc n)).trans <|
        Metric.ball_subset_ball (by
          nlinarith [(d.chart n (c n)).radius_pos])
    simpa only [U, BoundedGeometryNormalChartData.chartMetric] using
      (d.chart n (c n)).metric_cont_diff_on (X.obj n).metric
        Metric.isOpen_ball ((d.chart n (c n)).smooth_to.mono hrad)
  have hg_co : ∀ n z, z ∈ U →
      IsCoercive (d.chartMetric n (c n) z) := by
    intro n z hz
    let : TopologicalSpace (X.obj n).M := (X.obj n).topology
    let : ChartedSpace H (X.obj n).M := (X.obj n).charted
    let : IsManifold I ∞ (X.obj n).M := (X.obj n).smooth
    let : T2Space (X.obj n).M := (X.obj n).t2
    let : T2Space (TangentBundle I (X.obj n).M) :=
      (X.obj n).t2TangentBundle
    exact (d.metricBounds n (c n)).equiv.coercive
      (X.obj n).metric (d.phaseRadius_metric (hc n) hz)
  have hgInf_co : ∀ z, z ∈ U → IsCoercive (gInf z) := by
    intro z hz
    refine ⟨1 / 2, by norm_num, ?_⟩
    intro v
    simpa only [pow_two, mul_assoc] using hgInf_lo z hz v
  have hqInfReal : (0 : Real) < qInf := by exact_mod_cast hqInf
  have hqInfStage : (qInf : Real) < qStage := by exact_mod_cast hqInf_lt
  have hQStage : Q ⊆ Metric.closedBall (0 : E × E) qStage := by
    intro z hz
    change dist z 0 < (qInf : Real) at hz
    change dist z 0 ≤ (qStage : Real)
    linarith
  have hQInf : Q ⊆ Metric.closedBall (0 : E × E) qInf := by
    intro z hz
    exact Metric.ball_subset_closedBall hz
  have hforwardFormula := normalDiag_end_convergence
    (Metric.isOpen_ball : IsOpen U) (Metric.isOpen_ball : IsOpen Q)
    hg_cd hgInf_cd hg_co hgInf_co
    (by simpa only [U] using hg_convergence)
    (fun n z hz ↦ hΦ n z (hQStage hz))
    (fun z hz ↦ hΦInf z (hQInf hz))
    (fun n z hz ↦ hstay n z (hQStage hz))
    (fun z hz ↦ hstayInf z (hQInf hz))
  have hforward : MapCInfConvergenceOnCompacts Q
      (fun n ↦ (e n : E × E → E × E)) eInf :=
    hforwardFormula.congr Metric.isOpen_ball
      (fun n z _hz ↦ congrFun (he n) z)
      (fun z _hz ↦ congrFun heInf z)
  have hclosureQ : closure Q ⊆ Metric.ball (0 : E × E) qStage := by
    change closure (Metric.ball (0 : E × E) qInf) ⊆
      Metric.ball 0 qStage
    rw [closure_ball 0 hqInfReal.ne']
    intro z hz
    rw [Metric.mem_closedBall, Metric.mem_ball] at *
    linarith
  have hsource : ∀ᶠ n in Filter.atTop, closure Q ⊆ (e n).source :=
    Filter.Eventually.of_forall fun n ↦ by
      rw [(hdiag n).1]
      exact hclosureQ
  have hstage_cd : ∀ n,
      ContDiffOn Real ∞ (e n : E × E → E × E) Q := by
    intro n
    exact (hdiag n).2.2.1.mono fun z hz ↦ by
      rw [(hdiag n).1]
      exact hclosureQ (subset_closure hz)
  have htarget : ∀ n,
      Metric.closedBall (0 : E × E) (min delta deltaInf) ⊆
        (e n).target := by
    intro n
    exact (Metric.closedBall_subset_closedBall
      (min_le_left delta deltaInf)).trans (hdiag n).2.2.2.1
  have htargetInf : Metric.closedBall (0 : E × E)
      (min delta deltaInf) ⊆ eInf.target :=
    (Metric.closedBall_subset_closedBall
      (min_le_right delta deltaInf)).trans hInf_target
  have hInf_cd' : ContDiffOn Real ∞
      (eInf : E × E → E × E) (interior eInf.source) :=
    hInf_cd.mono interior_subset
  have hInf_symm_cd' : ContDiffOn Real ∞ eInf.symm
      (Metric.ball (0 : E × E) (min delta deltaInf)) :=
    hInf_symm_cd.mono <|
      Metric.ball_subset_closedBall.trans <|
        (Metric.closedBall_subset_closedBall
          (min_le_right delta deltaInf)).trans hInf_target
  have hzero_source : (0 : E × E) ∈ eInf.source := by
    rw [hInf_source]
    simpa only [Metric.mem_ball, dist_self] using hqInfReal
  have hbase_eq : eInf.symm 0 = 0 := by
    have hleft := eInf.left_inv hzero_source
    simpa only [hInf_zero] using hleft
  have hbase : eInf.symm 0 ∈ Q := by
    change dist (eInf.symm 0) 0 < (qInf : Real)
    rw [hbase_eq]
    simpa only [dist_self] using hqInfReal
  refine ⟨hforward, ?_⟩
  exact Analysis.OpenPartialHomeomorph.exists_symm_convergenceOn_ball
    Metric.isOpen_ball hforward hsource hstage_cd
    (lt_min hdelta hdeltaInf) htarget htargetInf
    hInf_cd' hInf_symm_cd' hbase

theorem exists_diagPair_at
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (R : Real) (c : ∀ n : Nat, (X.obj n).M)
    (hc : ∀ n, hd.dist n (c n) (X.obj n).basepoint ≤ R)
    (q : NNReal) (hq : 0 < q)
    (hqWide : 6 * (q : Real) < d.phaseRadius R)
    (hqAcc : 3 * d.metricC 1 * (2 * (q : Real)) ^ 2 ≤
      (2 / 3 : Real) * (q : Real))
    (herr : PhaseFlow.phaseErr (d.phaseK (2 * q)) <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹)
    (hinvErr :
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))‖₊ *
          (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊⁻¹ -
            PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
          PhaseFlow.phaseErr (d.phaseK (2 * q)) < 1 / 24)
    {gInf : E → E →L[Real] E →L[Real] Real}
    (hgInf_cd : ContDiffOn Real ∞ gInf
      (Metric.ball 0 (d.phaseRadius R)))
    (hgInf_lo : ∀ z ∈ Metric.ball (0 : E) (d.phaseRadius R), ∀ v : E,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf z v v)
    (hg_convergence : MapCInfConvergenceOnCompacts
      (Metric.ball 0 (d.phaseRadius R))
      (fun n ↦ d.chartMetric n (c n)) gInf) :
    ∃ (deltaStage deltaInf : Real)
        (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
        (eInf : OpenPartialHomeomorph (E × E) (E × E)),
      HasDiagPairConvergence (I := I) hcomplete hconn c q (q / 2)
        deltaStage deltaInf e eInf (chart := d.chart) ∧
      ∀ n, NormalDiagFence (I := I) (X.obj n) (c n) q (e n)
          (c := d.chart n (c n)) ∧
        ApproximatesLinearOn
          ((e n).symm : E × E → E × E)
          ((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))
          (e n).target
          (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊ *
            (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))‖₊⁻¹ -
              PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
            PhaseFlow.phaseErr (d.phaseK (2 * q))) := by
  classical
  let qInf : NNReal := q / 2
  have hqInf : 0 < qInf := by
    dsimp only [qInf]
    positivity
  have hqInfStage : qInf < q := by
    dsimp only [qInf]
    exact div_lt_self hq (by norm_num)
  have hqInfRadius : 4 * (qInf : Real) < d.phaseRadius R := by
    have hqReal : (0 : Real) < q := by exact_mod_cast hq
    dsimp only [qInf]
    push_cast
    nlinarith
  have hqInfAcc : 3 * d.metricC 1 * (2 * (qInf : Real)) ^ 2 ≤
      (qInf : Real) := by
    have hqReal : (0 : Real) ≤ q := by exact_mod_cast hq.le
    have hC : 0 ≤ d.metricC 1 := d.metricC_nonneg 1
    dsimp only [qInf]
    push_cast
    nlinarith [hqAcc]
  have hqInfTwo : 2 * qInf ≤ 2 * q :=
    mul_le_mul_of_nonneg_left hqInfStage.le (by norm_num)
  have hphaseK : d.phaseK (2 * qInf) ≤ d.phaseK (2 * q) := by
    let Y := X.obj 0
    let x₀ := Y.basepoint
    let : TopologicalSpace Y.M := Y.topology
    let : ChartedSpace H Y.M := Y.charted
    let : IsManifold I ∞ Y.M := Y.smooth
    let : SigmaCompactSpace Y.M := Y.sigmaCompact
    let : T2Space Y.M := Y.t2
    let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    simpa only [Y, x₀, d.chartPhaseK_eq] using
      chartPhaseK_mono (I := I) Y.metric (d.metricBounds 0 x₀) hqInfTwo
  have herrLe : PhaseFlow.phaseErr (d.phaseK (2 * qInf)) ≤
      PhaseFlow.phaseErr (d.phaseK (2 * q)) :=
    PhaseFlow.phaseErr_mono hphaseK
  have hqInfErr : PhaseFlow.phaseErr (d.phaseK (2 * qInf)) <
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E))‖₊⁻¹ :=
    herrLe.trans_lt herr
  have hstage : ∀ n,
      ∃ (Φ : (E × E) → Real → E × E)
          (e : OpenPartialHomeomorph (E × E) (E × E)) (delta : Real),
        0 < delta ∧
        delta = ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))‖₊⁻¹ -
            PhaseFlow.phaseErr (d.phaseK (2 * q)) : NNReal) : Real) *
          ((q : Real) / 2) ∧
        IsNormalDiag (I := I) (X.obj n) (hcomplete.complete n) (hconn n)
          (c n) q delta e (c := d.chart n (c n)) ∧
        NormalDiagFence (I := I) (X.obj n) (c n) q e
          (c := d.chart n (c n)) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          IsIntegralCurveOn (Φ z)
            (fun _ ↦ MetricKoszul.metricSpray (d.chartMetric n (c n)))
            (Icc 0 1)) ∧
        (∀ z ∈ Metric.closedBall (0 : E × E) q,
          ∀ t ∈ Icc (0 : Real) 1,
            (Φ z t).1 ∈ Metric.ball 0 (d.phaseRadius R)) ∧
        (e : E × E → E × E) = (fun z ↦ (z.1, (Φ z 1).1)) ∧
        ApproximatesLinearOn
          (e.symm : E × E → E × E)
          ((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))
          e.target
          (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊ *
            (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))‖₊⁻¹ -
              PhaseFlow.phaseErr (d.phaseK (2 * q)))⁻¹ *
            PhaseFlow.phaseErr (d.phaseK (2 * q))) := by
    intro n
    exact d.exists_stage_flow hcomplete hconn R n (c n) (hc n)
      q hq hqWide hqAcc herr
  choose Φ e delta hdelta hdeltaEq hdiag hfence hΦ0 hΦcurve hΦstay he
    hinvStage using hstage
  let deltaStage : Real :=
    ((‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊⁻¹ -
        PhaseFlow.phaseErr (d.phaseK (2 * q)) : NNReal) : Real) *
      ((q : Real) / 2)
  have hdeltaStage : 0 < deltaStage := by
    simpa only [deltaStage, hdeltaEq 0] using hdelta 0
  have hdiagStage : ∀ n, IsNormalDiag (I := I) (X.obj n)
      (hcomplete.complete n) (hconn n) (c n) q deltaStage (e n)
      (c := d.chart n (c n)) := by
    intro n
    simpa only [deltaStage, hdeltaEq n] using hdiag n
  obtain ⟨ΦInf, eInf, deltaInf, hdeltaInf, hΦInf0, hΦInfCurve,
      hΦInfStay, hInfSource, hInfZero, heInf, hInfTarget,
      hInfSmooth, hInfSymmSmooth, hInfDiag, hInfApprox⟩ :=
    d.exists_limit_diag R c hc hgInf_cd hgInf_lo hg_convergence qInf hqInf
      hqInfRadius hqInfAcc hqInfErr
  obtain ⟨hforward, delta₀, hdelta₀, hdelta₀lt, hInfMaps,
      hstageMaps, hinverse⟩ :=
    d.exists_diagInv_convergence hcomplete hconn R c hc q qInf hqInf
      hqInfStage deltaStage deltaInf hdeltaStage hdeltaInf
      hgInf_cd hgInf_lo hg_convergence
      (fun n z hz ↦ ⟨hΦ0 n z hz, hΦcurve n z hz⟩)
      (fun z hz ↦ ⟨hΦInf0 z hz, hΦInfCurve z hz⟩)
      hΦstay hΦInfStay he heInf hdiagStage hInfSource hInfZero
      hInfSmooth hInfTarget hInfSymmSmooth
  let N : NNReal :=
    ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
      (E × E) →L[Real] (E × E))‖₊
  let cInf : NNReal := PhaseFlow.phaseErr (d.phaseK (2 * qInf))
  let cStage : NNReal := PhaseFlow.phaseErr (d.phaseK (2 * q))
  let η : NNReal := N * (N⁻¹ - cInf)⁻¹ * cInf
  have hInvMono : N * (N⁻¹ - cInf)⁻¹ * cInf ≤
      N * (N⁻¹ - cStage)⁻¹ * cStage := by
    exact PhaseFlow.invErr_mono
      (by simpa only [cInf, cStage] using herrLe)
      (by simpa only [N, cStage] using herr)
  have hη : η < 1 := by
    calc
      η ≤ N * (N⁻¹ - cStage)⁻¹ * cStage := hInvMono
      _ < 1 / 24 := by
        simpa only [N, cStage] using hinvErr
      _ < 1 := by norm_num
  have hInfApproxη : ApproximatesLinearOn
      (eInf.symm : E × E → E × E)
      ((PhaseFlow.freeDiagCLE (E := E)).symm :
        (E × E) →L[Real] (E × E)) eInf.target η := by
    simpa only [η, N, cInf] using hInfApprox
  refine ⟨deltaStage, deltaInf, e, eInf, ?_, ?_⟩
  · simpa only [qInf] using
      (show HasDiagPairConvergence (I := I) hcomplete hconn c q qInf
        deltaStage deltaInf e eInf (chart := d.chart) from
        ⟨hq, hqInf, hqInfStage, hdeltaStage, hdeltaInf, hdiagStage,
          hInfSource, hInfZero, hInfTarget, hInfSmooth, hInfSymmSmooth,
          hInfDiag, ⟨η, hη, hInfApproxη⟩, hforward,
          delta₀, hdelta₀, hdelta₀lt, hInfMaps, hstageMaps, hinverse⟩)
  · intro n
    exact ⟨hfence n, hinvStage n⟩

end BoundedGeometryNormalChartData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalCoordinates/Convergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalChart/MetricLimits.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Topology
open scoped Manifold ContDiff Bundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]


omit [CompleteSpace E] in
theorem exists_chart_metric_limit_subsequence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (c : ∀ k : Nat, (X.obj k).M)
    {U : Set E} (hU : IsOpen U)
    (hsub : ∀ k,
      U ⊆ Metric.ball (0 : E)
        (d.ratio * hd.mu (hd.dist k (c k) (X.obj k).basepoint))) :
    ∃ (phi : Nat → Nat)
        (gInf : E → (E →L[Real] E →L[Real] Real)),
      StrictMono phi ∧
      ContDiffOn Real (⊤ : ℕ∞) gInf U ∧
      MapCInfConvergenceOnCompacts U
        (fun k => d.chartMetric (phi k) (c (phi k))) gInf ∧
      ∀ z ∈ U, ∀ v : E,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf z v v ∧
          gInf z v v ≤ 2 * ‖v‖ ^ 2 := by
  apply exists_smooth_bilinear_form_limit_subsequence_on hU (fun k => d.chartMetric k (c k))
  · intro k
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hrad :
        U ⊆ Metric.ball (0 : E) (d.chart k (c k)).radius := by
      simpa only [d.radius_eq k (c k)] using hsub k
    simpa only [BoundedGeometryNormalChartData.chartMetric] using
      (d.chart k (c k)).metric_cont_diff_on (X.obj k).metric hU
        ((d.chart k (c k)).smooth_to.mono hrad)
  · intro p K hK hKU
    refine ⟨d.metricC p, ?_⟩
    intro k z hz
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hrad :
        U ⊆ Metric.ball (0 : E) (d.chart k (c k)).radius := by
      simpa only [d.radius_eq k (c k)] using hsub k
    simpa only [BoundedGeometryNormalChartData.chartMetric] using
      d.metric_deriv k p (c k) z (hrad (hKU hz))
  · intro k z hz v
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hrad :
        U ⊆ Metric.ball (0 : E) (d.chart k (c k)).radius := by
      simpa only [d.radius_eq k (c k)] using hsub k
    simpa only [BoundedGeometryNormalChartData.chartMetric] using
      d.metric_equiv k (c k) z (hrad hz) v


omit [CompleteSpace E] in
theorem exists_finite_chart_metric_limit_subsequence
    {ι : Type*} [Fintype ι]
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (c : ι → ∀ k : Nat, (X.obj k).M)
    {U : Set E} (hU : IsOpen U)
    (hsub : ∀ k i,
      U ⊆ Metric.ball (0 : E)
        (d.ratio * hd.mu (hd.dist k (c i k) (X.obj k).basepoint))) :
    ∃ (phi : Nat → Nat)
        (gInf : E → (ι → (E →L[Real] E →L[Real] Real))),
      StrictMono phi ∧
      ContDiffOn Real (⊤ : ℕ∞) gInf U ∧
      MapCInfConvergenceOnCompacts U
        (fun k z i ↦ d.chartMetric (phi k) (c i (phi k)) z) gInf ∧
      ∀ z ∈ U, ∀ i v,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf z i v v ∧
          gInf z i v v ≤ 2 * ‖v‖ ^ 2 := by
  classical
  let gLocal : Nat → E → (ι → (E →L[Real] E →L[Real] Real)) :=
    fun k z i ↦ d.chartMetric k (c i k) z
  have hsmoothComp : ∀ k i,
      ContDiffOn Real (⊤ : ℕ∞) (fun z ↦ gLocal k z i) U := by
    intro k i
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hrad :
        U ⊆ Metric.ball (0 : E) (d.chart k (c i k)).radius := by
      simpa only [d.radius_eq k (c i k)] using hsub k i
    simpa only [gLocal, BoundedGeometryNormalChartData.chartMetric] using
      (d.chart k (c i k)).metric_cont_diff_on (X.obj k).metric hU
        ((d.chart k (c i k)).smooth_to.mono hrad)
  have hsmooth : ∀ k, ContDiffOn Real (⊤ : ℕ∞) (gLocal k) U :=
    fun k ↦ contDiffOn_pi.mpr (hsmoothComp k)
  have hbddComp : ∀ i, iteratedFDerivBoundsOnCompactsWithin U
      (fun k z ↦ gLocal k z i) := by
    intro i p K hK hKU
    refine ⟨d.metricC p, ?_⟩
    intro k z hz
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hrad :
        U ⊆ Metric.ball (0 : E) (d.chart k (c i k)).radius := by
      simpa only [d.radius_eq k (c i k)] using hsub k i
    simpa only [gLocal, BoundedGeometryNormalChartData.chartMetric] using
      d.metric_deriv k p (c i k) z (hrad (hKU hz))
  have hbdd : iteratedFDerivBoundsOnCompactsWithin U gLocal :=
    iteratedFDerivBoundsOnCompactsWithin.pi hU hsmoothComp hbddComp
  obtain ⟨phi, gInf, hphi, hginf, hconv⟩ :=
    exists_cInf_subseq_on hU gLocal hsmooth hbdd
  refine ⟨phi, gInf, hphi, hginf, hconv, ?_⟩
  intro z hz i v
  have htendAll : Tendsto (fun k ↦ gLocal (phi k) z) atTop
      (nhds (gInf z)) :=
    tendsto_of_cInf hconv hz
  have htend : Tendsto (fun k ↦ gLocal (phi k) z i) atTop
      (nhds (gInf z i)) :=
    (tendsto_pi_nhds.mp htendAll) i
  have heval : Continuous
      (fun A : E →L[Real] E →L[Real] Real ↦ A v v) := by
    fun_prop
  have htendv : Tendsto (fun k ↦ gLocal (phi k) z i v v) atTop
      (nhds (gInf z i v v)) :=
    (heval.tendsto _).comp htend
  have hequiv : ∀ n,
      (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gLocal (phi n) z i v v ∧
        gLocal (phi n) z i v v ≤ 2 * ‖v‖ ^ 2 := by
    intro n
    let : TopologicalSpace (X.obj (phi n)).M :=
      (X.obj (phi n)).topology
    let : ChartedSpace H (X.obj (phi n)).M :=
      (X.obj (phi n)).charted
    let : IsManifold I ∞ (X.obj (phi n)).M :=
      (X.obj (phi n)).smooth
    let : T2Space (TangentBundle I (X.obj (phi n)).M) :=
      (X.obj (phi n)).t2TangentBundle
    have hrad :
        U ⊆ Metric.ball (0 : E)
          (d.chart (phi n) (c i (phi n))).radius := by
      simpa only [d.radius_eq (phi n) (c i (phi n))] using hsub (phi n) i
    simpa only [gLocal, BoundedGeometryNormalChartData.chartMetric] using
      d.metric_equiv (phi n) (c i (phi n)) z (hrad hz) v
  exact ⟨
    ge_of_tendsto htendv
      (Filter.Eventually.of_forall fun n ↦ (hequiv n).1),
    le_of_tendsto htendv
      (Filter.Eventually.of_forall fun n ↦ (hequiv n).2)⟩

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalChart/MetricLimits.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageComparison/MetricLimits.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter
open scoped ContDiff Manifold Topology

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

namespace BoundedGeometryNormalChartData

theorem exists_stage_metric
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real) :
    ∃ (psi : Nat → Nat)
        (gInf : LiveSlot L inp.pack r →
          E → (E →L[Real] E →L[Real] Real)),
      StrictMono psi ∧
      (∀ n (alpha : LiveSlot L inp.pack r),
        inp.decay.dist (L.φ (psi n))
          (seqCenterD inp.decay P L (psi n) (alpha.1 : Nat))
          (X.obj (L.φ (psi n))).basepoint <
            L.rInf (alpha.1 : Nat) + 1) ∧
      ∀ alpha : LiveSlot L inp.pack r,
        let Ralpha := L.rInf (alpha.1 : Nat) + 1
        let V := Metric.ball (0 : E) (d.phaseRadius Ralpha)
        ContDiffOn Real (∞ : WithTop ℕ∞) (gInf alpha) V ∧
        MapCInfConvergenceOnCompacts V
          (fun n => d.chartMetric (L.φ (psi n))
            (seqCenterD inp.decay P L (psi n) (alpha.1 : Nat)))
          (gInf alpha) ∧
        ∀ z ∈ V, ∀ v : E,
          (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v ∧
            gInf alpha z v v ≤ 2 * ‖v‖ ^ 2 := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (liveCenters_rInf (I := I) inp.decay P inp.realizes L inp.pack r)
  let shift : Nat → Nat := fun n => n + N
  have hshift : StrictMono shift := by
    simpa only [shift, id_eq] using strictMono_id.add_const N
  let V : LiveSlot L inp.pack r → Set E := fun alpha =>
    Metric.ball 0 (d.phaseRadius (L.rInf (alpha.1 : Nat) + 1))
  let Φ : LiveSlot L inp.pack r → Nat → E →
      (E →L[Real] E →L[Real] Real) := fun alpha n =>
    d.chartMetric (L.φ (shift n))
      (seqCenterD inp.decay P L (shift n) (alpha.1 : Nat))
  let Q : LiveSlot L inp.pack r →
      (E → (E →L[Real] E →L[Real] Real)) → Prop := fun alpha g =>
    ContDiffOn Real (∞ : WithTop ℕ∞) g (V alpha) ∧
      ∀ z ∈ V alpha, ∀ v : E,
        (1 / 2 : Real) * ‖v‖ ^ 2 ≤ g z v v ∧
          g z v v ≤ 2 * ‖v‖ ^ 2
  have hstep : ∀ alpha (τ : Nat → Nat), StrictMono τ →
      ∃ (σ : Nat → Nat) (g : E → (E →L[Real] E →L[Real] Real)),
        StrictMono σ ∧
        MapCInfConvergenceOnCompacts (V alpha)
          (fun n => Φ alpha (τ (σ n))) g ∧ Q alpha g := by
    intro alpha τ hτ
    let index : Nat → Nat := fun n => L.φ (shift (τ n))
    let X' : PointedRiemannianSeq.{u, uE, uH} (I := I) := X.subseq index
    let d' : BoundedGeometryNormalChartData (I := I) X' (inp.decay.subseq index) :=
      d.subseq index
    let c : ∀ n : Nat, (X'.obj n).M := fun n =>
      seqCenterD inp.decay P L (shift (τ n)) (alpha.1 : Nat)
    have hcenter : ∀ n,
        inp.decay.dist (index n) (c n) (X'.obj n).basepoint <
          L.rInf (alpha.1 : Nat) + 1 := by
      intro n
      have hn : N ≤ shift (τ n) := by simp only [shift]; omega
      simpa only [index, X', c, PointedRiemannianSeq.subseq] using
        hN (shift (τ n)) hn alpha
    have hsub : ∀ n,
        V alpha ⊆ Metric.ball (0 : E)
          (d'.ratio * (inp.decay.subseq index).mu
            ((inp.decay.subseq index).dist n (c n)
              (X'.obj n).basepoint)) := by
      intro n
      have hphase := d.phaseRadius_metric (hcenter n).le
      change Metric.ball 0 (d.phaseRadius (L.rInf (alpha.1 : Nat) + 1)) ⊆
        Metric.ball 0
          (d'.ratio * (inp.decay.subseq index).mu
            ((inp.decay.subseq index).dist n (c n)
              (X'.obj n).basepoint))
      rw [← d'.radius_eq n (c n)]
      with_unfolding_all
        exact hphase
    obtain ⟨σ, g, hσ, hg, hconv, hequiv⟩ :=
      exists_chart_metric_limit_subsequence (I := I) d' c Metric.isOpen_ball hsub
    refine ⟨σ, g, hσ, ?_, ?_⟩
    · with_unfolding_all
        exact hconv
    · simpa only [Q] using ⟨hg, hequiv⟩
  obtain ⟨psi0, hpsi0, hall⟩ :=
    exists_cInf_finite V Φ Q hstep
  choose gInf hconv hQ using hall
  let psi : Nat → Nat := shift ∘ psi0
  refine ⟨psi, gInf, hshift.comp hpsi0, ?_, ?_⟩
  · intro n alpha
    have hn : N ≤ shift (psi0 n) := by simp only [shift]; omega
    simpa only [psi, Function.comp_apply] using
      hN (shift (psi0 n)) hn alpha
  intro alpha
  have hconvAlpha := hconv alpha
  have hQAlpha := hQ alpha
  dsimp only [Q] at hQAlpha
  refine ⟨?_, ?_, ?_⟩
  · simpa only [V] using hQAlpha.1
  · simpa only [V, Φ, psi, Function.comp_apply] using hconvAlpha
  · simpa only [V] using hQAlpha.2

theorem exists_stage_pair
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real}
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (V C1 : LiveSlot L inp.pack r → Set E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hV : ∀ alpha, V alpha =
      Metric.ball 0 (d.phaseRadius (L.rInf (alpha.1 : Nat) + 1)))
    (hcenter : ∀ n (alpha : LiveSlot L inp.pack r),
      inp.decay.dist ((L.subseq hphi).φ n)
        (seqCenterD inp.decay P (L.subseq hphi) n (alpha.1 : Nat))
        (X.obj ((L.subseq hphi).φ n)).basepoint ≤
          L.rInf (alpha.1 : Nat) + 1)
    (hmetric : HasStageMetricOn inp P L phi hphi d.chart V C1 gInf)
    (q : LiveSlot L inp.pack r → NNReal)
    (hqdata : ∀ alpha : LiveSlot L inp.pack r,
      let Ralpha := L.rInf (alpha.1 : Nat) + 1
      0 < q alpha ∧
      6 * (q alpha : Real) < d.phaseRadius Ralpha ∧
      3 * d.metricC 1 * (2 * (q alpha : Real)) ^ 2 ≤
        (2 / 3 : Real) * (q alpha : Real) ∧
      PhaseFlow.phaseErr (d.phaseK (2 * q alpha)) <
        ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))‖₊⁻¹ ∧
      ‖((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))‖₊ *
          (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊⁻¹ -
            PhaseFlow.phaseErr (d.phaseK (2 * q alpha)))⁻¹ *
          PhaseFlow.phaseErr (d.phaseK (2 * q alpha)) < 1 / 24) :
    let Lphi := L.subseq hphi
    let index : Nat → Nat := fun n => Lphi.φ n
    let Xphi : PointedRiemannianSeq.{u, uE, uH} (I := I) :=
      X.subseq index
    let dphi : BoundedGeometryNormalChartData (I := I) Xphi
        (inp.decay.subseq index) := d.subseq index
    let c : LiveSlot L inp.pack r → ∀ n : Nat, (Xphi.obj n).M :=
      fun alpha n =>
        seqCenterD inp.decay P Lphi n (alpha.1 : Nat)
    ∃ (deltaStage deltaInf : LiveSlot L inp.pack r → Real)
        (e : LiveSlot L inp.pack r →
          Nat → OpenPartialHomeomorph (E × E) (E × E))
        (eInf : LiveSlot L inp.pack r →
          OpenPartialHomeomorph (E × E) (E × E)),
      (∀ alpha, HasDiagPairConvergence (I := I) (hcomplete.subseq index)
        (PointedRiemannianSeq.connected_subseq hconn index)
        (c alpha) (q alpha) (q alpha / 2)
        (deltaStage alpha) (deltaInf alpha) (e alpha) (eInf alpha)
        (chart := dphi.chart)) ∧
      ∀ alpha n, NormalDiagFence (I := I) (Xphi.obj n)
        (c alpha n) (q alpha) (e alpha n)
          (c := dphi.chart n (c alpha n)) ∧
        ApproximatesLinearOn
          ((e alpha n).symm : E × E → E × E)
          ((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))
          (e alpha n).target
          (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊ *
            (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))‖₊⁻¹ -
              PhaseFlow.phaseErr (d.phaseK (2 * q alpha)))⁻¹ *
            PhaseFlow.phaseErr (d.phaseK (2 * q alpha))) := by
  classical
  let Lphi := L.subseq hphi
  let index : Nat → Nat := fun n => Lphi.φ n
  let Xphi : PointedRiemannianSeq.{u, uE, uH} (I := I) :=
    X.subseq index
  let dphi : BoundedGeometryNormalChartData (I := I) Xphi
      (inp.decay.subseq index) := d.subseq index
  let c : LiveSlot L inp.pack r → ∀ n : Nat, (Xphi.obj n).M :=
    fun alpha n =>
      seqCenterD inp.decay P Lphi n (alpha.1 : Nat)
  have hslot : ∀ alpha : LiveSlot L inp.pack r,
      ∃ (deltaStage deltaInf : Real)
          (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
          (eInf : OpenPartialHomeomorph (E × E) (E × E)),
        HasDiagPairConvergence (I := I) (hcomplete.subseq index)
          (PointedRiemannianSeq.connected_subseq hconn index)
          (c alpha) (q alpha) (q alpha / 2)
          deltaStage deltaInf e eInf (chart := dphi.chart) ∧
        ∀ n, NormalDiagFence (I := I) (Xphi.obj n)
          (c alpha n) (q alpha) (e n)
            (c := dphi.chart n (c alpha n)) ∧
          ApproximatesLinearOn
            ((e n).symm : E × E → E × E)
            ((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))
            (e n).target
            (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))‖₊ *
              (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                  (E × E) →L[Real] (E × E))‖₊⁻¹ -
                PhaseFlow.phaseErr (d.phaseK (2 * q alpha)))⁻¹ *
              PhaseFlow.phaseErr (d.phaseK (2 * q alpha))) := by
    intro alpha
    let Ralpha := L.rInf (alpha.1 : Nat) + 1
    have hc : ∀ n,
        (inp.decay.subseq index).dist n (c alpha n)
          (Xphi.obj n).basepoint ≤ Ralpha := by
      intro n
      simpa only [Ralpha, index, Xphi, c, Lphi,
        InjectivityRadiusDecay.subseq, PointedRiemannianSeq.subseq] using
        hcenter n alpha
    obtain ⟨_hC1, hgInf, hconv, hequiv⟩ := hmetric alpha
    rw [hV alpha] at hgInf hconv hequiv
    have hgInf' : ContDiffOn Real ∞ (gInf alpha)
        (Metric.ball 0 (dphi.phaseRadius Ralpha)) := by
      with_unfolding_all
        exact hgInf
    have hconv' : MapCInfConvergenceOnCompacts
        (Metric.ball 0 (dphi.phaseRadius Ralpha))
        (fun n ↦ dphi.chartMetric n (c alpha n)) (gInf alpha) := by
      with_unfolding_all
        exact hconv
    have hequiv' : ∀ z ∈ Metric.ball 0 (dphi.phaseRadius Ralpha),
        ∀ v : E,
          (1 / 2 : Real) * ‖v‖ ^ 2 ≤ gInf alpha z v v := by
      intro z hz v
      have hz' : z ∈ Metric.ball 0 (d.phaseRadius Ralpha) := by
        with_unfolding_all
          exact hz
      exact (hequiv z hz' v).1
    rcases hqdata alpha with
      ⟨hq, hqWide, hqAcc, herr, hinvErr⟩
    exact dphi.exists_diagPair_at (hcomplete.subseq index)
      (PointedRiemannianSeq.connected_subseq hconn index)
      Ralpha (c alpha) hc (q alpha) hq
      (by with_unfolding_all exact hqWide)
      (by with_unfolding_all exact hqAcc)
      (by with_unfolding_all exact herr)
      (by with_unfolding_all exact hinvErr)
      hgInf' hequiv' hconv'
  choose deltaStage deltaInf e eInf hpair hfence using hslot
  exact ⟨deltaStage, deltaInf, e, eInf, hpair, hfence⟩

end BoundedGeometryNormalChartData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageComparison/MetricLimits.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalChart/TransitionLimits.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Topology
open scoped Manifold ContDiff Bundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

namespace BoundedGeometryNormalChartData


theorem trans_bounds_on
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (x y : ∀ k : Nat, (X.obj k).M) (U V : Set E)
    (hU : IsOpen U) (hV : IsOpen V)
    (hVnorm : ∃ Z : Real, ∀ z ∈ V, ‖z‖ ≤ Z)
    (hVrad : ∀ k,
      V ⊆ Metric.ball (0 : E)
        (d.ratio * hd.mu (hd.dist k (y k) (X.obj k).basepoint)))
    (hovl : ∀ k, d.chartOverlapOn k (x k) (y k) U)
    (hmap : ∀ k, Set.MapsTo (d.chartTransition k (x k) (y k)) U V) :
    iteratedFDerivBoundsOnCompactsWithin U
      (fun k => d.chartTransition k (x k) (y k)) := by
  apply MetricIsometry.isom_bounds_on
    (CB := d.metricC) (CC := d.metricC)
    (fun k => d.chartMetric k (x k))
    (fun k => d.chartMetric k (y k))
    (fun k => d.chartTransition k (x k) (y k))
    U V hU hV hVnorm
  · intro k
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hovl' :
        (d.chart k (x k)).OverlapOn (d.chart k (y k)) U := by
      simpa only [BoundedGeometryNormalChartData.chartOverlapOn] using hovl k
    have hUrad :
        U ⊆ Metric.ball (0 : E) (d.chart k (x k)).radius :=
      fun z hz => (hovl' z hz).1
    simpa only [BoundedGeometryNormalChartData.chartMetric] using
      (d.chart k (x k)).metric_cont_diff_on (X.obj k).metric hU
        ((d.chart k (x k)).smooth_to.mono hUrad)
  · intro k
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hVrad' :
        V ⊆ Metric.ball (0 : E) (d.chart k (y k)).radius := by
      simpa only [d.radius_eq k (y k)] using hVrad k
    simpa only [BoundedGeometryNormalChartData.chartMetric] using
      (d.chart k (y k)).metric_cont_diff_on (X.obj k).metric hV
        ((d.chart k (y k)).smooth_to.mono hVrad')
  · intro k
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hovl' :
        (d.chart k (x k)).OverlapOn (d.chart k (y k)) U := by
      simpa only [BoundedGeometryNormalChartData.chartOverlapOn] using hovl k
    simpa only [BoundedGeometryNormalChartData.chartTransition] using
      (d.chart k (x k)).transition_smooth (d.chart k (y k)) hovl'
  · exact hmap
  · intro k z hz u v
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hovl' :
        (d.chart k (x k)).OverlapOn (d.chart k (y k)) U := by
      simpa only [BoundedGeometryNormalChartData.chartOverlapOn] using hovl k
    simpa only [BoundedGeometryNormalChartData.chartMetric, BoundedGeometryNormalChartData.chartTransition] using
      ((d.chart k (x k)).transition_isom (X.obj k).metric
        (d.chart k (y k)) hovl' hz u v).symm
  · intro k z _ a b
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    change (d.chart k (y k)).metric (X.obj k).metric z a b =
      (d.chart k (y k)).metric (X.obj k).metric z b a
    rw [(d.chart k (y k)).metric_apply (X.obj k).metric,
      (d.chart k (y k)).metric_apply (X.obj k).metric]
    exact (X.obj k).metric.symm _ _ _
  · intro k z hz q
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hovl' :
        (d.chart k (x k)).OverlapOn (d.chart k (y k)) U := by
      simpa only [BoundedGeometryNormalChartData.chartOverlapOn] using hovl k
    simpa only [BoundedGeometryNormalChartData.chartMetric] using
      d.metric_equiv k (x k) z (hovl' z hz).1 q
  · intro k z hz q
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hVrad' :
        V ⊆ Metric.ball (0 : E) (d.chart k (y k)).radius := by
      simpa only [d.radius_eq k (y k)] using hVrad k
    simpa only [BoundedGeometryNormalChartData.chartMetric] using
      d.metric_equiv k (y k) z (hVrad' hz) q
  · exact d.metricC_nonneg
  · exact d.metricC_nonneg
  · intro k p z hz
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hovl' :
        (d.chart k (x k)).OverlapOn (d.chart k (y k)) U := by
      simpa only [BoundedGeometryNormalChartData.chartOverlapOn] using hovl k
    simpa only [BoundedGeometryNormalChartData.chartMetric] using
      d.metric_deriv k p (x k) z (hovl' z hz).1
  · intro k p z hz
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hVrad' :
        V ⊆ Metric.ball (0 : E) (d.chart k (y k)).radius := by
      simpa only [d.radius_eq k (y k)] using hVrad k
    simpa only [BoundedGeometryNormalChartData.chartMetric] using
      d.metric_deriv k p (y k) z (hVrad' hz)


theorem exists_transition_limit_subsequence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (x y : ∀ k : Nat, (X.obj k).M)
    {U V Ua Va : Set E}
    (hU : IsOpen U) (hV : IsOpen V)
    (hUa : IsOpen Ua) (hVa : IsOpen Va)
    (hUanorm : ∃ Z : Real, ∀ z ∈ Ua, ‖z‖ ≤ Z)
    (hVanorm : ∃ Z : Real, ∀ z ∈ Va, ‖z‖ ≤ Z)
    (hUarad : ∀ k,
      Ua ⊆ Metric.ball (0 : E)
        (d.ratio * hd.mu (hd.dist k (x k) (X.obj k).basepoint)))
    (hVarad : ∀ k,
      Va ⊆ Metric.ball (0 : E)
        (d.ratio * hd.mu (hd.dist k (y k) (X.obj k).basepoint)))
    (hovlJ : ∀ k, d.chartOverlapOn k (x k) (y k) U)
    (hovlJbar : ∀ k, d.chartOverlapOn k (y k) (x k) V)
    (hmapJ : ∀ k, Set.MapsTo
      (d.chartTransition k (x k) (y k)) U Va)
    (hmapJbar : ∀ k, Set.MapsTo
      (d.chartTransition k (y k) (x k)) V Ua) :
    ∃ (phi : Nat → Nat) (Jinf : E → E) (Jbarinf : E → E),
      StrictMono phi ∧
      ContDiffOn Real (⊤ : ℕ∞) Jinf U ∧
      ContDiffOn Real (⊤ : ℕ∞) Jbarinf V ∧
      MapCInfConvergenceOnCompacts U
        (fun k => d.chartTransition (phi k)
          (x (phi k)) (y (phi k))) Jinf ∧
      MapCInfConvergenceOnCompacts V
        (fun k => d.chartTransition (phi k)
          (y (phi k)) (x (phi k))) Jbarinf ∧
      (∀ z ∈ U, Jinf z ∈ V → Jbarinf (Jinf z) = z) ∧
      (∀ z ∈ V, Jbarinf z ∈ U → Jinf (Jbarinf z) = z) := by
  have hJ : ∀ k, ContDiffOn Real (⊤ : ℕ∞)
      (d.chartTransition k (x k) (y k)) U := by
    intro k
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hovl' :
        (d.chart k (x k)).OverlapOn (d.chart k (y k)) U := by
      simpa only [BoundedGeometryNormalChartData.chartOverlapOn] using hovlJ k
    simpa only [BoundedGeometryNormalChartData.chartTransition] using
      (d.chart k (x k)).transition_smooth (d.chart k (y k)) hovl'
  have hJbar : ∀ k, ContDiffOn Real (⊤ : ℕ∞)
      (d.chartTransition k (y k) (x k)) V := by
    intro k
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hovl' :
        (d.chart k (y k)).OverlapOn (d.chart k (x k)) V := by
      simpa only [BoundedGeometryNormalChartData.chartOverlapOn] using hovlJbar k
    simpa only [BoundedGeometryNormalChartData.chartTransition] using
      (d.chart k (y k)).transition_smooth (d.chart k (x k)) hovl'
  apply exists_smooth_inverse_limit_subsequence_on hU hV
    (fun k => d.chartTransition k (x k) (y k))
    (fun k => d.chartTransition k (y k) (x k))
    hJ hJbar
  · exact d.trans_bounds_on x y U Va hU hVa hVanorm hVarad hovlJ hmapJ
  · exact d.trans_bounds_on y x V Ua hV hUa hUanorm hUarad hovlJbar hmapJbar
  · intro k z hz
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hovl' :
        (d.chart k (x k)).OverlapOn (d.chart k (y k)) U := by
      simpa only [BoundedGeometryNormalChartData.chartOverlapOn] using hovlJ k
    simpa only [BoundedGeometryNormalChartData.chartTransition] using
      (d.chart k (x k)).transition_cancel
        (d.chart k (y k)) hovl' hz
  · intro k z hz
    let : TopologicalSpace (X.obj k).M := (X.obj k).topology
    let : ChartedSpace H (X.obj k).M := (X.obj k).charted
    let : IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
    let : T2Space (TangentBundle I (X.obj k).M) :=
      (X.obj k).t2TangentBundle
    have hovl' :
        (d.chart k (y k)).OverlapOn (d.chart k (x k)) V := by
      simpa only [BoundedGeometryNormalChartData.chartOverlapOn] using hovlJbar k
    simpa only [BoundedGeometryNormalChartData.chartTransition] using
      (d.chart k (y k)).transition_cancel
        (d.chart k (x k)) hovl' hz

end BoundedGeometryNormalChartData
end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/BoundedGeometry/NormalChart/TransitionLimits.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Convergence/HigherRegularity.lean ======
section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter Set Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

namespace BoundedGeometryNormalChartData

def transitionPatch
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    (L : NetLimitData hd D P) {pb : hd.PackingBound D} {r : Real}
    (alpha : LiveSlot L pb r) : Set E :=
  Metric.ball 0 ((21 / 10 : Real) * L.lamInf (alpha.1 : Nat))

def innerTransitionCore
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    (L : NetLimitData hd D P) {pb : hd.PackingBound D} {r : Real}
    (alpha : LiveSlot L pb r) : Set E :=
  Metric.closedBall 0 ((83 / 40 : Real) * L.lamInf (alpha.1 : Nat))

def outerTransitionCore
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    (L : NetLimitData hd D P) {pb : hd.PackingBound D} {r : Real}
    (alpha : LiveSlot L pb r) : Set E :=
  Metric.closedBall 0 ((167 / 80 : Real) * L.lamInf (alpha.1 : Nat))

def transitionCoreBuffer
    {hd : InjectivityRadiusDecay (I := I) X} {D : Real}
    {P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k)}
    (L : NetLimitData hd D P) {pb : hd.PackingBound D} {r : Real}
    (alpha : LiveSlot L pb r) : Real :=
  L.lamInf (alpha.1 : Nat) / 80

omit [CompleteSpace E] in
theorem transition_patch_geometry
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real) :
    (∀ alpha : LiveSlot L inp.pack r, IsOpen (transitionPatch L alpha)) ∧
    (∀ alpha : LiveSlot L inp.pack r,
      transitionPatch L alpha ⊆
        Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat))) ∧
    (∀ alpha : LiveSlot L inp.pack r, IsCompact (innerTransitionCore L alpha)) ∧
    (∀ alpha : LiveSlot L inp.pack r, IsCompact (outerTransitionCore L alpha)) ∧
    (∀ alpha : LiveSlot L inp.pack r,
      innerTransitionCore L alpha ⊆ interior (outerTransitionCore L alpha)) ∧
    (∀ alpha : LiveSlot L inp.pack r,
      outerTransitionCore L alpha ⊆ transitionPatch L alpha) ∧
    (∀ alpha : LiveSlot L inp.pack r, Convex Real (innerTransitionCore L alpha)) ∧
    (∀ alpha : LiveSlot L inp.pack r, (0 : E) ∈ innerTransitionCore L alpha) ∧
    ∀ alpha : LiveSlot L inp.pack r, 0 < transitionCoreBuffer L alpha := by
  have hlam (alpha : LiveSlot L inp.pack r) :
      0 < L.lamInf (alpha.1 : Nat) :=
    inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))
  refine ⟨fun _ => Metric.isOpen_ball, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro alpha z hz
    change z ∈ Metric.ball 0
      ((21 / 10 : Real) * L.lamInf (alpha.1 : Nat)) at hz
    change dist z 0 <
      (21 / 10 : Real) * L.lamInf (alpha.1 : Nat) at hz
    change dist z 0 < 8 * L.lamInf (alpha.1 : Nat)
    nlinarith [hlam alpha]
  · intro alpha
    change IsCompact (Metric.closedBall 0
      ((83 / 40 : Real) * L.lamInf (alpha.1 : Nat)))
    exact isCompact_closedBall _ _
  · intro alpha
    change IsCompact (Metric.closedBall 0
      ((167 / 80 : Real) * L.lamInf (alpha.1 : Nat)))
    exact isCompact_closedBall _ _
  · intro alpha z hz
    change z ∈ Metric.closedBall 0
      ((83 / 40 : Real) * L.lamInf (alpha.1 : Nat)) at hz
    change dist z 0 ≤
      (83 / 40 : Real) * L.lamInf (alpha.1 : Nat) at hz
    change z ∈ interior (Metric.closedBall 0
      ((167 / 80 : Real) * L.lamInf (alpha.1 : Nat)))
    rw [interior_closedBall (0 : E)
      (ne_of_gt (mul_pos (by norm_num) (hlam alpha)) :
        (167 / 80 : Real) * L.lamInf (alpha.1 : Nat) ≠ 0)]
    change dist z 0 <
      (167 / 80 : Real) * L.lamInf (alpha.1 : Nat)
    exact hz.trans_lt
      (mul_lt_mul_of_pos_right (by norm_num) (hlam alpha))
  · intro alpha z hz
    change z ∈ Metric.closedBall 0
      ((167 / 80 : Real) * L.lamInf (alpha.1 : Nat)) at hz
    change dist z 0 ≤
      (167 / 80 : Real) * L.lamInf (alpha.1 : Nat) at hz
    change z ∈ Metric.ball 0
      ((21 / 10 : Real) * L.lamInf (alpha.1 : Nat))
    change dist z 0 <
      (21 / 10 : Real) * L.lamInf (alpha.1 : Nat)
    nlinarith [hlam alpha]
  · intro alpha
    exact convex_closedBall 0 _
  · intro alpha
    change (0 : E) ∈ Metric.closedBall 0
      ((83 / 40 : Real) * L.lamInf (alpha.1 : Nat))
    rw [Metric.mem_closedBall, dist_self]
    nlinarith [hlam alpha]
  · intro alpha
    change 0 < L.lamInf (alpha.1 : Nat) / 80
    nlinarith [hlam alpha]

omit [CompleteSpace E] in
theorem closedBall_subset_interior_innerTransitionCore
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) {r : Real}
    (alpha : LiveSlot L inp.pack r) {z : E}
    (hz : ‖z‖ < (41 / 20 : Real) * L.lamInf (alpha.1 : Nat)) :
    Metric.closedBall z (transitionCoreBuffer L alpha) ⊆
      interior (innerTransitionCore L alpha) := by
  have hlam : 0 < L.lamInf (alpha.1 : Nat) :=
    inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))
  intro w hw
  change w ∈ interior (Metric.closedBall 0
    ((83 / 40 : Real) * L.lamInf (alpha.1 : Nat)))
  rw [interior_closedBall (0 : E)
    (ne_of_gt (mul_pos (by norm_num) hlam) :
      (83 / 40 : Real) * L.lamInf (alpha.1 : Nat) ≠ 0)]
  change dist w 0 <
    (83 / 40 : Real) * L.lamInf (alpha.1 : Nat)
  rw [dist_zero_right]
  change dist w z ≤ L.lamInf (alpha.1 : Nat) / 80 at hw
  have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
    simpa [sub_eq_add_neg, add_comm] using norm_add_le (w - z) z
  rw [dist_eq_norm] at hw
  nlinarith

omit [CompleteSpace E] in
theorem pair_overlap_at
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
    (hfreq : ∀ᶠ n : Nat in Filter.atTop,
      BInter inp.decay inp.D P L.lamInf alpha gamma (L.φ n))
    (hinter :
      BInter inp.decay inp.D P L.lamInf alpha gamma (L.φ k)) :
    let j := L.φ k
    let cAlpha := seqCenterD inp.decay P L k alpha
    let cGamma := seqCenterD inp.decay P L k gamma
    d.chartOverlapOn j cAlpha cGamma
        (Metric.ball 0 (8 * L.lamInf alpha)) ∧
      Set.MapsTo (d.chartTransition j cAlpha cGamma)
        (Metric.ball 0 (8 * L.lamInf alpha))
        (Metric.ball 0 (72 * L.lamInf gamma)) ∧
      ∀ z ∈ Metric.ball 0 (8 * L.lamInf alpha),
        ‖d.chartTransition j cAlpha cGamma z‖ =
          inp.decay.dist j cGamma
            (d.chartMap j cAlpha z) := by
  let j := L.φ k
  let Y := X.obj j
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
    MetricComplete.complete (I := I) Y (hcomplete.complete j)
  let : ConnectedSpace Y.M := hconn j
  let : MetricSpace Y.M := (P j).ms
  let cAlpha := seqCenterD inp.decay P L k alpha
  let cGamma := seqCenterD inp.decay P L k gamma
  let chiAlpha := d.chart j cAlpha
  let chiGamma := d.chart j cGamma
  have hradAlpha :
      384 * L.lamInf alpha < chiAlpha.radius := by
    simpa only [chiAlpha, cAlpha, Y, j] using
      d.stage_radius_gt inp aMin hphys P L hratio hcenterAlpha
  have hradGamma :
      384 * L.lamInf gamma < chiGamma.radius := by
    simpa only [chiGamma, cGamma, Y, j] using
      d.stage_radius_gt inp aMin hphys P L hratio hcenterGamma
  have hlamAlpha : 0 < L.lamInf alpha :=
    inp.decay.lambda_pos inp.divisor_pos (L.rInf alpha)
  have hlamGamma : 0 < L.lamInf gamma :=
    inp.decay.lambda_pos inp.divisor_pos (L.rInf gamma)
  have hfreq' : ∀ᶠ n : Nat in Filter.atTop,
      BInter inp.decay inp.D P L.lamInf gamma alpha (L.φ n) :=
    hfreq.mono fun n hn =>
      BInter.symm inp.decay inp.D P L.lamInf hn
  have hpair :
      L.lamInf alpha < 3 * L.lamInf gamma :=
    d.pair_lam_lt_three inp aMin hphys P L hratio hfreq'.frequently
  have hcenterDist :
      (letI : MetricSpace Y.M := (P j).ms
       dist cGamma cAlpha) <
        5 * L.lamInf gamma + 5 * L.lamInf alpha := by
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
    obtain ⟨v, hvAlpha, hvGamma⟩ := Set.not_disjoint_iff.mp hmeet
    rw [Metric.mem_ball] at hvAlpha hvGamma
    have htri := dist_triangle cGamma v cAlpha
    rw [dist_comm v cGamma] at hvGamma
    linarith
  have hpoint : ∀ z ∈ Metric.ball (0 : E) (8 * L.lamInf alpha),
      z ∈ Metric.ball 0 chiAlpha.radius ∧
        chiAlpha.hom z ∈ chiGamma.hom ''
          Metric.ball 0 chiGamma.radius ∧
        chiAlpha.transition chiGamma z ∈
          Metric.ball 0 (72 * L.lamInf gamma) ∧
        ‖chiAlpha.transition chiGamma z‖ =
          inp.decay.dist j cGamma (chiAlpha.hom z) := by
    intro z hz
    let y := chiAlpha.hom z
    have hzNorm : ‖z‖ < 8 * L.lamInf alpha := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hzBall : z ∈ Metric.ball 0 chiAlpha.radius := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hzNorm.trans (by nlinarith)
    have hseg :
        segment Real 0 z ⊆ Metric.ball 0 chiAlpha.radius :=
      (convex_ball (0 : E) chiAlpha.radius).segment_subset
        (Metric.mem_ball_self chiAlpha.radius_pos) hzBall
    have hchart :
        (letI : MetricSpace Y.M := (P j).ms
         dist (chiAlpha.hom 0) (chiAlpha.hom z)) ≤
          Real.sqrt 2 * dist 0 z := by
      exact NormalBallChart.MetricEquivOn.hom_dist_le
        Y (P j) chiAlpha
          (by simpa only [chiAlpha, cAlpha, Y, j] using
            d.metric_equiv j cAlpha)
          chiAlpha.ball_subset hseg
    have hsqrt : Real.sqrt 2 ≤ 2 := by
      linarith [Real.sqrt_two_lt_three_halves]
    have halphaTarget :
        (letI : MetricSpace Y.M := (P j).ms
         dist cAlpha y) < 16 * L.lamInf alpha := by
      calc
        (letI : MetricSpace Y.M := (P j).ms
         dist cAlpha y) =
            dist (chiAlpha.hom 0) (chiAlpha.hom z) := by
              rw [chiAlpha.map_zero]
        _ ≤ Real.sqrt 2 * dist 0 z := hchart
        _ = Real.sqrt 2 * ‖z‖ := by rw [dist_zero_left]
        _ < Real.sqrt 2 * (8 * L.lamInf alpha) :=
          mul_lt_mul_of_pos_left hzNorm (Real.sqrt_pos.2 (by norm_num))
        _ ≤ 2 * (8 * L.lamInf alpha) :=
          mul_le_mul_of_nonneg_right hsqrt
            (mul_nonneg (by norm_num) hlamAlpha.le)
        _ = 16 * L.lamInf alpha := by ring
    have hproper :
        (letI : MetricSpace Y.M := (P j).ms
         dist cGamma y) < 68 * L.lamInf gamma := by
      have htri :
          (letI : MetricSpace Y.M := (P j).ms
           dist cGamma y) ≤ dist cGamma cAlpha + dist cAlpha y :=
        dist_triangle _ _ _
      nlinarith
    have hdist :
        inp.decay.dist j cGamma y < chiGamma.radius := by
      rw [← ProperMetricOn.dist_eq inp.decay inp.realizes P
        j cGamma y]
      exact hproper.trans (by nlinarith)
    have hdist72 :
        inp.decay.dist j cGamma y < 72 * L.lamInf gamma := by
      rw [← ProperMetricOn.dist_eq inp.decay inp.realizes P
        j cGamma y]
      exact hproper.trans (by nlinarith)
    have hed : riemannianEDist I cGamma y =
        ENNReal.ofReal (inp.decay.dist j cGamma y) := by
      have hrealize := inp.realizes.edist_eq j cGamma y
      change riemannianEDist I cGamma y = _ at hrealize
      exact hrealize
    have hedRad : riemannianEDist I cGamma y <
        ENNReal.ofReal chiGamma.radius := by
      rw [hed]
      exact (ENNReal.ofReal_lt_ofReal_iff chiGamma.radius_pos).2 hdist
    have hread := d.toNormalChartData.mem_image_and_norm_inv_eq_riemannian_distance
      j (hcomplete.complete j) (hconn j) cGamma y hedRad
    have hcoord :
        chiAlpha.transition chiGamma z =
          chiGamma.inv y := by
      rfl
    have hcoordBall :
        chiAlpha.transition chiGamma z ∈
          Metric.ball 0 (72 * L.lamInf gamma) := by
      rw [Metric.mem_ball, dist_zero_right, hcoord, hread.2, hed,
        ENNReal.toReal_ofReal (inp.realizes.dist_nonneg j cGamma y)]
      exact hdist72
    have hcoordNorm :
        ‖chiAlpha.transition chiGamma z‖ =
          inp.decay.dist j cGamma y := by
      rw [hcoord, hread.2, hed,
        ENNReal.toReal_ofReal (inp.realizes.dist_nonneg j cGamma y)]
    exact ⟨hzBall, hread.1, hcoordBall, hcoordNorm⟩
  change d.chartOverlapOn j cAlpha cGamma
      (Metric.ball 0 (8 * L.lamInf alpha)) ∧
    Set.MapsTo (d.chartTransition j cAlpha cGamma)
      (Metric.ball 0 (8 * L.lamInf alpha))
      (Metric.ball 0 (72 * L.lamInf gamma)) ∧
    ∀ z ∈ Metric.ball 0 (8 * L.lamInf alpha),
      ‖d.chartTransition j cAlpha cGamma z‖ =
        inp.decay.dist j cGamma (d.chartMap j cAlpha z)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact ⟨(hpoint z hz).1, (hpoint z hz).2.1⟩
  · intro z hz
    simpa only [BoundedGeometryNormalChartData.chartTransition] using (hpoint z hz).2.2.1
  · intro z hz
    simpa only [BoundedGeometryNormalChartData.chartTransition, BoundedGeometryNormalChartData.chartMap] using
      (hpoint z hz).2.2.2

omit [CompleteSpace E] in
theorem chart_transition_pair_eventually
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
    {r : Real}
    (hratio : 48 * aMin < d.ratio)
    (alpha gamma : LiveSlot L inp.pack r)
    (hinter : ∀ᶠ k : Nat in Filter.atTop,
      BInter inp.decay inp.D P L.lamInf
        (alpha.1 : Nat) (gamma.1 : Nat) (L.φ k)) :
    ∀ᶠ k : Nat in Filter.atTop,
      let j := L.φ k
      let cAlpha := seqCenterD inp.decay P L k (alpha.1 : Nat)
      let cGamma := seqCenterD inp.decay P L k (gamma.1 : Nat)
      d.chartOverlapOn j cAlpha cGamma
          (Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat))) ∧
        Set.MapsTo (d.chartTransition j cAlpha cGamma)
          (Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat)))
          (Metric.ball 0 (72 * L.lamInf (gamma.1 : Nat))) ∧
        ∀ z ∈ Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat)),
          ‖d.chartTransition j cAlpha cGamma z‖ =
            inp.decay.dist j cGamma
              (d.chartMap j cAlpha z) := by
  have hcenters :=
    liveCenters_rInf (I := I) inp.decay P inp.realizes L inp.pack r
  filter_upwards [hinter, hcenters] with k hinterK hcentersK
  exact d.pair_overlap_at inp aMin hphys P L hcomplete hconn hratio
    (hcentersK alpha) (hcentersK gamma) hinter hinterK

omit [CompleteSpace E] in
theorem transition_patch_eventually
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
    (r : Real)
    (hratio : 48 * aMin < d.ratio) :
    ∀ᶠ k : Nat in Filter.atTop,
      let j := L.φ k
      let Y := X.obj j
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : MetricSpace Y.M := (P j).ms
      (∀ alpha : LiveSlot L inp.pack r,
        transitionPatch L alpha ⊆ Metric.ball 0
            (d.chart j
              (seqCenterD inp.decay P L k (alpha.1 : Nat))).radius ∧
        Set.MapsTo
          (d.chart j
            (seqCenterD inp.decay P L k (alpha.1 : Nat))).hom
          (transitionPatch L alpha)
          (L.hatBall inp.decay inp.D P inp.pack r k alpha.1 ∩
            ⋃ gamma : Fin (inp.pack.A r),
              L.innerBall inp.decay inp.D P inp.pack r k gamma)) ∧
      L.hatSourceBall inp.decay P r k ⊆
        ⋃ alpha : LiveSlot L inp.pack r,
          (d.chart j
            (seqCenterD inp.decay P L k (alpha.1 : Nat))).hom ''
              interior (innerTransitionCore L alpha) ∧
      ∀ y ∈ L.hatSourceBall inp.decay P r k,
        ∃ (alpha : LiveSlot L inp.pack r) (z : E),
          (d.chart j
              (seqCenterD inp.decay P L k (alpha.1 : Nat))).hom z = y ∧
            Metric.closedBall z (transitionCoreBuffer L alpha) ⊆
              interior (innerTransitionCore L alpha) := by
  have hscaled :=
    L.scaled_cover inp.decay inp.divisor_pos P inp.realizes inp.pack r
      (41 / 20 : Real) (by norm_num)
  have hcenters :=
    liveCenters_rInf (I := I) inp.decay P inp.realizes L inp.pack r
  have halive : ∀ᶠ k : Nat in Filter.atTop,
      ∀ gamma ∈ Finset.range (inp.pack.A r),
        (seqCenter inp.decay inp.D P (L.φ k) gamma).isSome =
          L.alive gamma :=
    (Filter.eventually_all_finset _).mpr fun gamma _ =>
      L.alive_eventually gamma
  filter_upwards [hscaled, hcenters, halive]
    with k hscaledK hcentersK haliveK
  let j := L.φ k
  let Y := X.obj j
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
    MetricComplete.complete (I := I) Y (hcomplete.complete j)
  let : ConnectedSpace Y.M := hconn j
  let : MetricSpace Y.M := (P j).ms
  have hsqrt : Real.sqrt 2 < (10 / 7 : Real) := by
    have hs := Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2)
    have hn := Real.sqrt_nonneg 2
    nlinarith
  have hpatch :
      ∀ alpha : LiveSlot L inp.pack r,
        transitionPatch L alpha ⊆ Metric.ball 0
            (d.chart j
              (seqCenterD inp.decay P L k (alpha.1 : Nat))).radius ∧
        Set.MapsTo
          (d.chart j
            (seqCenterD inp.decay P L k (alpha.1 : Nat))).hom
          (transitionPatch L alpha)
          (L.hatBall inp.decay inp.D P inp.pack r k alpha.1 ∩
            ⋃ gamma : Fin (inp.pack.A r),
              L.innerBall inp.decay inp.D P inp.pack r k gamma) := by
    intro alpha
    let c := seqCenterD inp.decay P L k (alpha.1 : Nat)
    let chi := d.chart j c
    have hlam : 0 < L.lamInf (alpha.1 : Nat) :=
      inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))
    have hrad : 384 * L.lamInf (alpha.1 : Nat) < chi.radius := by
      simpa only [chi, c, Y, j] using
        d.stage_radius_gt inp aMin hphys P L hratio (hcentersK alpha)
    have hUrad : transitionPatch L alpha ⊆ Metric.ball 0 chi.radius := by
      intro z hz
      change dist z 0 <
        (21 / 10 : Real) * L.lamInf (alpha.1 : Nat) at hz
      change dist z 0 < chi.radius
      exact hz.trans (by nlinarith)
    refine ⟨hUrad, fun z hz => ?_⟩
    have hzBall := hUrad hz
    have hseg :
        segment Real 0 z ⊆ Metric.ball 0 chi.radius :=
      (convex_ball (0 : E) chi.radius).segment_subset
        (Metric.mem_ball_self chi.radius_pos) hzBall
    have hchart :
        (letI : MetricSpace Y.M := (P j).ms
         dist (chi.hom 0) (chi.hom z)) ≤
          Real.sqrt 2 * dist 0 z := by
      exact NormalBallChart.MetricEquivOn.hom_dist_le
        Y (P j) chi
          (by simpa only [chi, c, Y, j] using d.metric_equiv j c)
          chi.ball_subset hseg
    have hzNorm : ‖z‖ <
        (21 / 10 : Real) * L.lamInf (alpha.1 : Nat) := by
      simpa only [transitionPatch, Metric.mem_ball, dist_zero_right] using hz
    have himage :
        (letI : MetricSpace Y.M := (P j).ms
         dist c (chi.hom z)) < 3 * L.lamInf (alpha.1 : Nat) := by
      calc
        (letI : MetricSpace Y.M := (P j).ms
         dist c (chi.hom z)) =
            dist (chi.hom 0) (chi.hom z) := by rw [chi.map_zero]
        _ ≤ Real.sqrt 2 * dist 0 z := hchart
        _ = Real.sqrt 2 * ‖z‖ := by rw [dist_zero_left]
        _ < Real.sqrt 2 *
            ((21 / 10 : Real) * L.lamInf (alpha.1 : Nat)) :=
          mul_lt_mul_of_pos_left hzNorm (Real.sqrt_pos.2 (by norm_num))
        _ < (10 / 7 : Real) *
            ((21 / 10 : Real) * L.lamInf (alpha.1 : Nat)) :=
          mul_lt_mul_of_pos_right hsqrt
            (mul_pos (by norm_num) hlam)
        _ = 3 * L.lamInf (alpha.1 : Nat) := by ring
    have hsome :
        seqCenter inp.decay inp.D P (L.φ k) (alpha.1 : Nat) =
          some c := by
      apply seqCenterD_some inp.decay P L k (alpha.1 : Nat)
      rw [haliveK (alpha.1 : Nat)
        (by simpa only [Finset.mem_range] using alpha.1.2), alpha.2]
    have hinner :
        chi.hom z ∈
          L.innerBall inp.decay inp.D P inp.pack r k alpha.1 := by
      simpa only [NetLimitData.innerBall, hsome, Metric.mem_ball,
        dist_comm] using himage
    have hhat :
        chi.hom z ∈
          L.hatBall inp.decay inp.D P inp.pack r k alpha.1 := by
      simp only [NetLimitData.hatBall, hsome, Metric.mem_ball]
      change dist (chi.hom z) c < 4 * L.lamInf (alpha.1 : Nat)
      rw [dist_comm]
      exact himage.trans (by nlinarith)
    exact ⟨hhat, mem_iUnion.mpr ⟨alpha.1, hinner⟩⟩
  have hwitness :
      ∀ y ∈ L.hatSourceBall inp.decay P r k,
        ∃ (alpha : LiveSlot L inp.pack r) (z : E),
          (d.chart j
              (seqCenterD inp.decay P L k (alpha.1 : Nat))).hom z = y ∧
            Metric.closedBall z (transitionCoreBuffer L alpha) ⊆
              interior (innerTransitionCore L alpha) := by
    intro y hy
    have hyr :
        (letI : MetricSpace Y.M := (P j).ms
         dist y Y.basepoint ≤ r) := by
      simpa only [NetLimitData.hatSourceBall, Y, j,
        Metric.mem_closedBall] using hy
    obtain ⟨gamma, hgammaA, c, hc, hyc⟩ := hscaledK y hyr
    let gammaFin : Fin (inp.pack.A r) := ⟨gamma, hgammaA⟩
    have hgammaLive : L.alive gamma = true := by
      have hisSome :
          (seqCenter inp.decay inp.D P (L.φ k) gamma).isSome = true := by
        rw [hc]
        rfl
      rw [haliveK gamma (by simpa only [Finset.mem_range] using hgammaA)]
        at hisSome
      exact hisSome
    let alpha : LiveSlot L inp.pack r := ⟨gammaFin, hgammaLive⟩
    have hlam : 0 < L.lamInf gamma :=
      inp.decay.lambda_pos inp.divisor_pos (L.rInf gamma)
    have hcD : seqCenterD inp.decay P L k gamma = c := by
      unfold seqCenterD
      rw [hc]
      rfl
    let chi := d.chart j c
    have hrad : 384 * L.lamInf gamma < chi.radius := by
      have hcenter := hcentersK alpha
      have hrad' :=
        d.stage_radius_gt inp aMin hphys P L hratio hcenter
      rw [hcD] at hrad'
      simpa only [chi, j] using hrad'
    have hproper :
        inp.decay.dist j c y <
          (41 / 20 : Real) * L.lamInf gamma := by
      rw [← ProperMetricOn.dist_eq inp.decay inp.realizes P j c y]
      simpa only [dist_comm] using hyc
    have hsmall :
        (41 / 20 : Real) * L.lamInf gamma <
          384 * L.lamInf gamma :=
      mul_lt_mul_of_pos_right (by norm_num) hlam
    have hdist : inp.decay.dist j c y < chi.radius :=
      hproper.trans (hsmall.trans hrad)
    have hed : riemannianEDist I c y =
        ENNReal.ofReal (inp.decay.dist j c y) := by
      have hrealize := inp.realizes.edist_eq j c y
      change riemannianEDist I c y = _ at hrealize
      exact hrealize
    have hedRad : riemannianEDist I c y <
        ENNReal.ofReal chi.radius := by
      rw [hed]
      exact (ENNReal.ofReal_lt_ofReal_iff chi.radius_pos).2 hdist
    have hread := d.toNormalChartData.mem_image_and_norm_inv_eq_riemannian_distance
      j (hcomplete.complete j) (hconn j) c y hedRad
    have htarget : y ∈ chi.hom.target := by
      obtain ⟨w, hw, hwy⟩ := hread.1
      rw [← hwy]
      exact chi.hom.map_source (chi.ball_subset hw)
    let z := chi.inv y
    have hmap : chi.hom z = y := by
      exact chi.hom.right_inv htarget
    have hzNorm :
        ‖z‖ < (41 / 20 : Real) * L.lamInf gamma := by
      dsimp only [z]
      rw [hread.2, hed,
        ENNReal.toReal_ofReal (inp.realizes.dist_nonneg j c y)]
      exact hproper
    have hbuffer :
        Metric.closedBall z (transitionCoreBuffer L alpha) ⊆
          interior (innerTransitionCore L alpha) := by
      apply closedBall_subset_interior_innerTransitionCore inp P L alpha
      simpa only [alpha, gammaFin] using hzNorm
    refine ⟨alpha, z, ?_, hbuffer⟩
    change (d.chart j (seqCenterD inp.decay P L k gamma)).hom z = y
    rw [hcD]
    exact hmap
  refine ⟨hpatch, ?_, hwitness⟩
  intro y hy
  obtain ⟨alpha, z, hzy, hbuffer⟩ := hwitness y hy
  have heta : 0 ≤ transitionCoreBuffer L alpha :=
    (transition_patch_geometry inp P L r).2.2.2.2.2.2.2.2 alpha |>.le
  have hzCore : z ∈ interior (innerTransitionCore L alpha) :=
    hbuffer (Metric.mem_closedBall_self heta)
  exact mem_iUnion.mpr ⟨alpha, ⟨z, hzCore, hzy⟩⟩

omit [CompleteSpace E] in
theorem transition_target_ball_eventually
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P)
    {r : Real}
    (hratio : 48 * aMin < d.ratio)
    (alpha : LiveSlot L inp.pack r) :
    ∀ᶠ k : Nat in Filter.atTop,
      Metric.ball (0 : E) (72 * L.lamInf (alpha.1 : Nat)) ⊆
        Metric.ball (0 : E)
          (d.ratio * inp.decay.mu
            (inp.decay.dist (L.φ k)
              (seqCenterD inp.decay P L k (alpha.1 : Nat))
              (X.obj (L.φ k)).basepoint)) := by
  have hcenters :=
    liveCenters_rInf (I := I) inp.decay P inp.realizes L inp.pack r
  filter_upwards [hcenters] with k hcentersK
  have hstage :
      384 * L.lamInf (alpha.1 : Nat) <
        d.ratio * inp.decay.mu
          (inp.decay.dist (L.φ k)
            (seqCenterD inp.decay P L k (alpha.1 : Nat))
            (X.obj (L.φ k)).basepoint) := by
    let : TopologicalSpace (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).topology
    let : ChartedSpace H (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).charted
    let : IsManifold I ∞ (X.obj (L.φ k)).M :=
      (X.obj (L.φ k)).smooth
    let : T2Space (TangentBundle I (X.obj (L.φ k)).M) :=
      (X.obj (L.φ k)).t2TangentBundle
    simpa only [d.radius_eq] using
      d.stage_radius_gt inp aMin hphys P L hratio (hcentersK alpha)
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  exact hz.trans <| (mul_lt_mul_of_pos_right (by norm_num)
    (inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat)))).trans hstage

private theorem trans_fin
    {ι : Type*} (s : Finset ι)
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (x y : ι → ∀ k : Nat, (X.obj k).M)
    (U V Ua Va : ι → Set E)
    (hU : ∀ i, i ∈ s → IsOpen (U i))
    (hV : ∀ i, i ∈ s → IsOpen (V i))
    (hUa : ∀ i, i ∈ s → IsOpen (Ua i))
    (hVa : ∀ i, i ∈ s → IsOpen (Va i))
    (hUanorm : ∀ i, i ∈ s → ∃ Z : Real, ∀ z ∈ Ua i, ‖z‖ ≤ Z)
    (hVanorm : ∀ i, i ∈ s → ∃ Z : Real, ∀ z ∈ Va i, ‖z‖ ≤ Z)
    (hUarad : ∀ i, i ∈ s → ∀ k,
      Ua i ⊆ Metric.ball (0 : E)
        (d.ratio * hd.mu (hd.dist k (x i k) (X.obj k).basepoint)))
    (hVarad : ∀ i, i ∈ s → ∀ k,
      Va i ⊆ Metric.ball (0 : E)
        (d.ratio * hd.mu (hd.dist k (y i k) (X.obj k).basepoint)))
    (hovlJ : ∀ i, i ∈ s → ∀ k, d.chartOverlapOn k (x i k) (y i k) (U i))
    (hovlJbar : ∀ i, i ∈ s → ∀ k, d.chartOverlapOn k (y i k) (x i k) (V i))
    (hmapJ : ∀ i, i ∈ s → ∀ k, Set.MapsTo
      (d.chartTransition k (x i k) (y i k)) (U i) (Va i))
    (hmapJbar : ∀ i, i ∈ s → ∀ k, Set.MapsTo
      (d.chartTransition k (y i k) (x i k)) (V i) (Ua i)) :
    ∃ phi : Nat → Nat, StrictMono phi ∧
      ∀ i, i ∈ s → ∃ Jinf : E → E, ∃ Jbarinf : E → E,
        ContDiffOn Real (⊤ : ℕ∞) Jinf (U i) ∧
        ContDiffOn Real (⊤ : ℕ∞) Jbarinf (V i) ∧
        MapCInfConvergenceOnCompacts (U i)
          (fun k => d.chartTransition (phi k)
            (x i (phi k)) (y i (phi k))) Jinf ∧
        MapCInfConvergenceOnCompacts (V i)
          (fun k => d.chartTransition (phi k)
            (y i (phi k)) (x i (phi k))) Jbarinf ∧
        (∀ z ∈ U i, Jinf z ∈ V i → Jbarinf (Jinf z) = z) ∧
        (∀ z ∈ V i, Jbarinf z ∈ U i → Jinf (Jbarinf z) = z) := by
  classical
  revert hU hV hUa hVa hUanorm hVanorm hUarad hVarad
    hovlJ hovlJbar hmapJ hmapJbar
  induction s using Finset.induction with
  | empty =>
      intro hU hV hUa hVa hUanorm hVanorm hUarad hVarad
        hovlJ hovlJbar hmapJ hmapJbar
      exact ⟨id, strictMono_id, fun i hi => by simp at hi⟩
  | @insert a s ha ih =>
      intro hU hV hUa hVa hUanorm hVanorm hUarad hVarad
        hovlJ hovlJbar hmapJ hmapJbar
      obtain ⟨phi0, hphi0, hprev⟩ :=
        ih
          (fun i hi => hU i (Finset.mem_insert_of_mem hi))
          (fun i hi => hV i (Finset.mem_insert_of_mem hi))
          (fun i hi => hUa i (Finset.mem_insert_of_mem hi))
          (fun i hi => hVa i (Finset.mem_insert_of_mem hi))
          (fun i hi => hUanorm i (Finset.mem_insert_of_mem hi))
          (fun i hi => hVanorm i (Finset.mem_insert_of_mem hi))
          (fun i hi => hUarad i (Finset.mem_insert_of_mem hi))
          (fun i hi => hVarad i (Finset.mem_insert_of_mem hi))
          (fun i hi => hovlJ i (Finset.mem_insert_of_mem hi))
          (fun i hi => hovlJbar i (Finset.mem_insert_of_mem hi))
          (fun i hi => hmapJ i (Finset.mem_insert_of_mem hi))
          (fun i hi => hmapJbar i (Finset.mem_insert_of_mem hi))
      let d0 := d.subseq phi0
      obtain ⟨phi1, Jinf, Jbarinf, hphi1, hJinf, hJbarinf,
          hJ, hJbar, hleft, hright⟩ :=
        d0.exists_transition_limit_subsequence
          (fun k => x a (phi0 k)) (fun k => y a (phi0 k))
          (hU a (Finset.mem_insert_self a s))
          (hV a (Finset.mem_insert_self a s))
          (hUa a (Finset.mem_insert_self a s))
          (hVa a (Finset.mem_insert_self a s))
          (hUanorm a (Finset.mem_insert_self a s))
          (hVanorm a (Finset.mem_insert_self a s))
          (fun k => by
            with_unfolding_all
              exact hUarad a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => by
            with_unfolding_all
              exact hVarad a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => by
            with_unfolding_all
              exact hovlJ a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => by
            with_unfolding_all
              exact hovlJbar a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => by
            with_unfolding_all
              exact hmapJ a (Finset.mem_insert_self a s) (phi0 k))
          (fun k => by
            with_unfolding_all
              exact hmapJbar a (Finset.mem_insert_self a s) (phi0 k))
      refine ⟨phi0 ∘ phi1, hphi0.comp hphi1, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · refine ⟨Jinf, Jbarinf, hJinf, hJbarinf, ?_, ?_, hleft, hright⟩
        · with_unfolding_all
            exact hJ
        · with_unfolding_all
            exact hJbar
      · obtain ⟨Jprev, Jbarprev, hJprev, hJbarprev, hconv, hconvbar,
            hleftprev, hrightprev⟩ := hprev i his
        refine ⟨Jprev, Jbarprev, hJprev, hJbarprev, ?_, ?_,
          hleftprev, hrightprev⟩
        · simpa only [Function.comp_apply] using hconv.comp_subseq hphi1
        · simpa only [Function.comp_apply] using hconvbar.comp_subseq hphi1

omit [CompleteSpace E] in
theorem seqAtomOn_eq_gluingBump_chartTransition_norm_sq
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (r : Real) (k : Nat)
    (alpha gamma : Fin (inp.pack.A r))
    (hc : seqCenter inp.decay inp.D P (L.φ k) (gamma : Nat) =
      some (seqCenterD inp.decay P L k (gamma : Nat)))
    {z : E}
    (hnorm :
      ‖d.chartTransition (L.φ k)
        (seqCenterD inp.decay P L k (alpha : Nat))
        (seqCenterD inp.decay P L k (gamma : Nat)) z‖ =
      inp.decay.dist (L.φ k)
        (seqCenterD inp.decay P L k (gamma : Nat))
        (d.chartMap (L.φ k)
          (seqCenterD inp.decay P L k (alpha : Nat)) z)) :
    seqAtomOn (I := I) d.chart inp.decay inp.divisor_pos P L inp.pack r
        (fun n => seqCenterD inp.decay P L n (alpha : Nat)) gamma k z =
      gluingBump (L.lamInf (gamma : Nat))
          (inp.decay.lambda_pos inp.divisor_pos (L.rInf (gamma : Nat)))
        (‖d.chartTransition (L.φ k)
          (seqCenterD inp.decay P L k (alpha : Nat))
          (seqCenterD inp.decay P L k (gamma : Nat)) z‖ ^ 2) := by
  let j := L.φ k
  let Y := X.obj j
  let cAlpha := seqCenterD inp.decay P L k (alpha : Nat)
  let cGamma := seqCenterD inp.decay P L k (gamma : Nat)
  let lam := L.lamInf (gamma : Nat)
  let hlam := inp.decay.lambda_pos inp.divisor_pos (L.rInf (gamma : Nat))
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := (P j).ms
  have hdist :
      dist cGamma (d.chartMap j cAlpha z) =
        ‖d.chartTransition j cAlpha cGamma z‖ := by
    exact (ProperMetricOn.dist_eq inp.decay inp.realizes P
      j cGamma (d.chartMap j cAlpha z)).trans hnorm.symm
  unfold seqAtomOn
  rw [seqAtom_some inp.decay inp.divisor_pos P L inp.pack r k gamma hc]
  change gluingBump lam hlam
      (dist cGamma (d.chartMap j cAlpha z) ^ 2) =
    gluingBump lam hlam
      (‖d.chartTransition j cAlpha cGamma z‖ ^ 2)
  rw [hdist]

omit [NeZero (Module.finrank Real E)] [CompleteSpace E] in
private theorem normBump_convergence
    {U : Set E} (hU : IsOpen U)
    {J : Nat → E → E} {Jinf : E → E}
    (hJ : MapCInfConvergenceOnCompacts U J Jinf)
    (hJc : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (J k) U)
    (hJinf : ContDiffOn Real (∞ : WithTop ℕ∞) Jinf U)
    (lam : Real) (hlam : 0 < lam) :
    MapCInfConvergenceOnCompacts U
      (fun k z => gluingBump lam hlam (‖J k z‖ ^ 2))
      (fun z => gluingBump lam hlam (‖Jinf z‖ ^ 2)) := by
  let B : E →L[Real] E →L[Real] Real := innerSL Real
  have hB : MapCInfConvergenceOnCompacts U
      (fun _ : Nat => fun _ : E => B) (fun _ : E => B) :=
    mapCInfConvergence_const (fun _ : E => B)
  have hconv := quadBump_convergence hU hB hJ
    (fun _ => contDiffOn_const) contDiffOn_const hJc hJinf
    (gluingBump lam hlam) (gluingBump lam hlam).contDiff
  have hquad (v : E) : B v v = ‖v‖ ^ 2 := by
    dsimp only [B]
    change Inner.inner Real v v = ‖v‖ ^ 2
    exact real_inner_self_eq_norm_sq v
  simpa only [quadRead, hquad] using hconv

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
    [CompleteSpace E] in
private theorem normBump_smooth
    {U : Set E} {J : E → E}
    (hJ : ContDiffOn Real (∞ : WithTop ℕ∞) J U)
    (lam : Real) (hlam : 0 < lam) :
    ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun z => gluingBump lam hlam (‖J z‖ ^ 2)) U := by
  let B : E →L[Real] E →L[Real] Real := innerSL Real
  have hquad : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun z => B (J z) (J z)) U :=
    ((contDiffOn_const : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun _ : E => B) U).clm_apply hJ).clm_apply hJ
  have hnorm : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun z => ‖J z‖ ^ 2) U := by
    refine ContDiffOn.congr hquad fun z _ => ?_
    change ‖J z‖ ^ 2 = Inner.inner Real (J z) (J z)
    exact (real_inner_self_eq_norm_sq _).symm
  exact (gluingBump lam hlam).contDiff.comp_contDiffOn hnorm

omit [CompleteSpace E] in
theorem atomOn_live_convergence
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L : NetLimitData inp.decay inp.D P) (r : Real)
    (alpha gamma : LiveSlot L inp.pack r)
    {U : Set E} (hU : IsOpen U)
    {Jinf : E → E}
    (hJ : MapCInfConvergenceOnCompacts U
      (fun k => d.chartTransition (L.φ k)
        (seqCenterD inp.decay P L k (alpha.1 : Nat))
        (seqCenterD inp.decay P L k (gamma.1 : Nat))) Jinf)
    (hJc : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞)
      (d.chartTransition (L.φ k)
        (seqCenterD inp.decay P L k (alpha.1 : Nat))
        (seqCenterD inp.decay P L k (gamma.1 : Nat))) U)
    (hJinf : ContDiffOn Real (∞ : WithTop ℕ∞) Jinf U)
    (hread : ∀ᶠ k : Nat in Filter.atTop,
      ∀ z ∈ U,
        ‖d.chartTransition (L.φ k)
          (seqCenterD inp.decay P L k (alpha.1 : Nat))
          (seqCenterD inp.decay P L k (gamma.1 : Nat)) z‖ =
        inp.decay.dist (L.φ k)
          (seqCenterD inp.decay P L k (gamma.1 : Nat))
          (d.chartMap (L.φ k)
            (seqCenterD inp.decay P L k (alpha.1 : Nat)) z)) :
    MapCInfConvergenceOnCompacts U
      (fun k => seqAtomOn (I := I) d.chart inp.decay inp.divisor_pos P L
        inp.pack r
        (fun n => seqCenterD inp.decay P L n (alpha.1 : Nat))
        gamma.1 k)
      (fun z => gluingBump (L.lamInf (gamma.1 : Nat))
        (inp.decay.lambda_pos inp.divisor_pos (L.rInf (gamma.1 : Nat)))
        (‖Jinf z‖ ^ 2)) := by
  have hbump := normBump_convergence hU hJ hJc hJinf
    (L.lamInf (gamma.1 : Nat))
    (inp.decay.lambda_pos inp.divisor_pos (L.rInf (gamma.1 : Nat)))
  refine hbump.congr_eventually hU ?_ fun _ _ => rfl
  filter_upwards [hread,
    seqCenterD_live inp.decay P L (gamma.1 : Nat) gamma.2] with k hreadK hc
  intro z hz
  exact seqAtomOn_eq_gluingBump_chartTransition_norm_sq inp d P L r k alpha.1 gamma.1 hc
    (hreadK z hz)

omit [CompleteSpace E] in
theorem atomOn_dead_convergence
    (chart : NormalChartFamily (I := I) X)
    (hd : InjectivityRadiusDecay (I := I) X) {D : Real} (hD : 0 < D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData hd D P) (pb : hd.PackingBound D) (r : Real)
    (beta : ∀ k : Nat, (X.obj (L.φ k)).M) (gamma : Fin (pb.A r))
    {U : Set E} (hU : IsOpen U) (hgamma : L.alive (gamma : Nat) = false) :
    MapCInfConvergenceOnCompacts U
      (fun k => seqAtomOn (I := I) chart hd hD P L pb r beta gamma k)
      (fun _ => 0) := by
  have hzero : MapCInfConvergenceOnCompacts U
      (fun _ : Nat => fun _ : E => (0 : Real)) (fun _ => 0) :=
    mapCInfConvergence_const (fun _ : E => (0 : Real))
  refine hzero.congr_eventually hU ?_ fun _ _ => rfl
  filter_upwards [seqCenter_dead hd P L (gamma : Nat) hgamma] with k hk
  intro z _hz
  simp [seqAtomOn, seqAtom_none hd hD P L pb r k gamma hk]

omit [CompleteSpace E] in
theorem atomOn_disjoint_convergence
    (chart : NormalChartFamily (I := I) X)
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
        (chart (L.φ k) (beta k)).hom U
        (L.hatBall hd D P pb r k alpha))
    (hdisjoint : ∀ᶠ k in Filter.atTop,
      ¬ BInter hd D P L.lamInf (alpha : Nat) (gamma : Nat) (L.φ k)) :
    MapCInfConvergenceOnCompacts U
      (fun k => seqAtomOn (I := I) chart hd hD P L pb r beta gamma k)
      (fun _ => 0) := by
  have hzero : MapCInfConvergenceOnCompacts U
      (fun _ : Nat => fun _ : E => (0 : Real)) (fun _ => 0) :=
    mapCInfConvergence_const (fun _ : E => (0 : Real))
  refine hzero.congr_eventually hU ?_ fun _ _ => rfl
  filter_upwards [hsource, hdisjoint] with k hsourceK hdisjointK
  intro z hz
  by_contra hne
  apply hdisjointK
  exact L.binter_of_mem_hat hd hD P pb r k (hsourceK hz)
    (seqAtom_mem_hat hd hD P L pb r k gamma (by
      simpa only [seqAtomOn] using hne))

theorem exists_supported_center_map_convergence
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (r : Real) (hr : 0 ≤ r)
    (hratio : 48 * aMin < d.ratio) :
    ∃ (phi : Nat → Nat) (hphi : StrictMono phi)
        (U C0 C1 : LiveSlot L inp.pack r → Set E)
        (aInf : (alpha : LiveSlot L inp.pack r) →
          Fin (inp.pack.A r) → E → Real)
        (Jinf : (alpha : LiveSlot L inp.pack r) →
          InterSlot L inp.pack r alpha → E → E)
        (Jbarinf : (alpha : LiveSlot L inp.pack r) →
          InterSlot L inp.pack r alpha → E → E),
      HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
        U C0 C1 aInf Jinf Jbarinf := by
  classical
  let PairSlot := Σ alpha : LiveSlot L inp.pack r,
    InterSlot L inp.pack r alpha
  let (alpha : LiveSlot L inp.pack r) :
      Finite (InterSlot L inp.pack r alpha) :=
    Finite.of_injective
      (fun target : InterSlot L inp.pack r alpha => target.1.1)
      (by
        intro a b hab
        apply Subtype.ext
        apply Subtype.ext
        exact hab)
  let : Finite PairSlot := inferInstance
  let : Fintype PairSlot := Fintype.ofFinite PairSlot
  have hpair (pair : PairSlot) :
      ∀ᶠ k : Nat in Filter.atTop,
        (d.chartOverlapOn (L.φ k)
            (seqCenterD inp.decay P L k (pair.1.1 : Nat))
            (seqCenterD inp.decay P L k (pair.2.1.1 : Nat))
            (Metric.ball 0 (8 * L.lamInf (pair.1.1 : Nat))) ∧
          Set.MapsTo
            (d.chartTransition (L.φ k)
              (seqCenterD inp.decay P L k (pair.1.1 : Nat))
              (seqCenterD inp.decay P L k (pair.2.1.1 : Nat)))
            (Metric.ball 0 (8 * L.lamInf (pair.1.1 : Nat)))
            (Metric.ball 0 (72 * L.lamInf (pair.2.1.1 : Nat))) ∧
          ∀ z ∈ Metric.ball 0 (8 * L.lamInf (pair.1.1 : Nat)),
            ‖d.chartTransition (L.φ k)
              (seqCenterD inp.decay P L k (pair.1.1 : Nat))
              (seqCenterD inp.decay P L k (pair.2.1.1 : Nat)) z‖ =
                inp.decay.dist (L.φ k)
                  (seqCenterD inp.decay P L k (pair.2.1.1 : Nat))
                  (d.chartMap (L.φ k)
                    (seqCenterD inp.decay P L k (pair.1.1 : Nat)) z)) ∧
        (d.chartOverlapOn (L.φ k)
            (seqCenterD inp.decay P L k (pair.2.1.1 : Nat))
            (seqCenterD inp.decay P L k (pair.1.1 : Nat))
            (Metric.ball 0 (8 * L.lamInf (pair.2.1.1 : Nat))) ∧
          Set.MapsTo
            (d.chartTransition (L.φ k)
              (seqCenterD inp.decay P L k (pair.2.1.1 : Nat))
              (seqCenterD inp.decay P L k (pair.1.1 : Nat)))
            (Metric.ball 0 (8 * L.lamInf (pair.2.1.1 : Nat)))
            (Metric.ball 0 (72 * L.lamInf (pair.1.1 : Nat))) ∧
          ∀ z ∈ Metric.ball 0 (8 * L.lamInf (pair.2.1.1 : Nat)),
            ‖d.chartTransition (L.φ k)
              (seqCenterD inp.decay P L k (pair.2.1.1 : Nat))
              (seqCenterD inp.decay P L k (pair.1.1 : Nat)) z‖ =
                inp.decay.dist (L.φ k)
                  (seqCenterD inp.decay P L k (pair.1.1 : Nat))
                  (d.chartMap (L.φ k)
                    (seqCenterD inp.decay P L k (pair.2.1.1 : Nat)) z)) ∧
        Metric.ball (0 : E) (72 * L.lamInf (pair.1.1 : Nat)) ⊆
          Metric.ball 0
            (d.ratio * inp.decay.mu
              (inp.decay.dist (L.φ k)
                (seqCenterD inp.decay P L k (pair.1.1 : Nat))
                (X.obj (L.φ k)).basepoint)) ∧
        Metric.ball (0 : E) (72 * L.lamInf (pair.2.1.1 : Nat)) ⊆
          Metric.ball 0
            (d.ratio * inp.decay.mu
              (inp.decay.dist (L.φ k)
                (seqCenterD inp.decay P L k (pair.2.1.1 : Nat))
                (X.obj (L.φ k)).basepoint)) := by
    have hf := d.chart_transition_pair_eventually inp aMin hphys P L hcomplete hconn
      hratio pair.1 pair.2.1 pair.2.2
    have hinterRev : ∀ᶠ k : Nat in Filter.atTop,
        BInter inp.decay inp.D P L.lamInf
          (pair.2.1.1 : Nat) (pair.1.1 : Nat) (L.φ k) :=
      pair.2.2.mono fun _ hk =>
        BInter.symm inp.decay inp.D P L.lamInf hk
    have hb := d.chart_transition_pair_eventually inp aMin hphys P L hcomplete hconn
      hratio pair.2.1 pair.1 hinterRev
    have hra := d.transition_target_ball_eventually inp aMin hphys P L hratio pair.1
    have hrb := d.transition_target_ball_eventually inp aMin hphys P L hratio pair.2.1
    filter_upwards [hf, hb, hra, hrb] with k hfK hbK hraK hrbK
    exact ⟨hfK, hbK, hraK, hrbK⟩
  have hcenter (gamma : Fin (inp.pack.A r)) :
      ∀ᶠ k : Nat in Filter.atTop,
        (L.alive (gamma : Nat) = false →
          seqCenter inp.decay inp.D P (L.φ k) (gamma : Nat) = none) ∧
        (L.alive (gamma : Nat) = true →
          seqCenter inp.decay inp.D P (L.φ k) (gamma : Nat) =
            some (seqCenterD inp.decay P L k (gamma : Nat))) := by
    cases hgamma : L.alive (gamma : Nat) with
    | false =>
        filter_upwards [
          seqCenter_dead inp.decay P L (gamma : Nat) hgamma] with k hk
        constructor
        · intro _
          exact hk
        · intro htrue
          cases htrue
    | true =>
        filter_upwards [
          seqCenterD_live inp.decay P L (gamma : Nat) hgamma] with k hk
        constructor
        · intro hfalse
          cases hfalse
        · intro _
          exact hk
  have hsep (alpha : LiveSlot L inp.pack r)
      (gamma : Fin (inp.pack.A r)) :
      ∀ᶠ k : Nat in Filter.atTop,
        (∀ᶠ n : Nat in Filter.atTop,
            ¬ BInter inp.decay inp.D P L.lamInf
              (alpha.1 : Nat) (gamma : Nat) (L.φ n)) →
          ¬ BInter inp.decay inp.D P L.lamInf
            (alpha.1 : Nat) (gamma : Nat) (L.φ k) := by
    by_cases hdisjoint : ∀ᶠ n : Nat in Filter.atTop,
        ¬ BInter inp.decay inp.D P L.lamInf
          (alpha.1 : Nat) (gamma : Nat) (L.φ n)
    · exact hdisjoint.mono fun _ hk _ => hk
    · exact Filter.Eventually.of_forall fun _ htail => (hdisjoint htail).elim
  have hall : ∀ᶠ k : Nat in Filter.atTop,
      (let j := L.φ k
       let Y := X.obj j
       letI : TopologicalSpace Y.M := Y.topology
       letI : ChartedSpace H Y.M := Y.charted
       letI : IsManifold I ∞ Y.M := Y.smooth
       letI : T2Space Y.M := Y.t2
       letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
       letI : MetricSpace Y.M := (P j).ms
       (∀ alpha : LiveSlot L inp.pack r,
          transitionPatch L alpha ⊆ Metric.ball 0
              (d.chart j
                (seqCenterD inp.decay P L k (alpha.1 : Nat))).radius ∧
          Set.MapsTo
            (d.chart j
              (seqCenterD inp.decay P L k (alpha.1 : Nat))).hom
            (transitionPatch L alpha)
            (L.hatBall inp.decay inp.D P inp.pack r k alpha.1 ∩
              ⋃ gamma : Fin (inp.pack.A r),
                L.innerBall inp.decay inp.D P inp.pack r k gamma)) ∧
        L.hatSourceBall inp.decay P r k ⊆
          ⋃ alpha : LiveSlot L inp.pack r,
            (d.chart j
              (seqCenterD inp.decay P L k (alpha.1 : Nat))).hom ''
                interior (innerTransitionCore L alpha) ∧
        ∀ y ∈ L.hatSourceBall inp.decay P r k,
          ∃ (alpha : LiveSlot L inp.pack r) (z : E),
            (d.chart j
                (seqCenterD inp.decay P L k (alpha.1 : Nat))).hom z = y ∧
              Metric.closedBall z (transitionCoreBuffer L alpha) ⊆
                interior (innerTransitionCore L alpha)) ∧
      ((∀ gamma : Fin (inp.pack.A r),
          (L.alive (gamma : Nat) = false →
            seqCenter inp.decay inp.D P (L.φ k) (gamma : Nat) = none) ∧
          (L.alive (gamma : Nat) = true →
            seqCenter inp.decay inp.D P (L.φ k) (gamma : Nat) =
              some (seqCenterD inp.decay P L k (gamma : Nat)))) ∧
        ∀ (alpha : LiveSlot L inp.pack r) (gamma : Fin (inp.pack.A r)),
          (∀ᶠ n : Nat in Filter.atTop,
              ¬ BInter inp.decay inp.D P L.lamInf
                (alpha.1 : Nat) (gamma : Nat) (L.φ n)) →
            ¬ BInter inp.decay inp.D P L.lamInf
              (alpha.1 : Nat) (gamma : Nat) (L.φ k)) ∧
      ∀ pair : PairSlot,
        (d.chartOverlapOn (L.φ k)
            (seqCenterD inp.decay P L k (pair.1.1 : Nat))
            (seqCenterD inp.decay P L k (pair.2.1.1 : Nat))
            (Metric.ball 0 (8 * L.lamInf (pair.1.1 : Nat))) ∧
          Set.MapsTo
            (d.chartTransition (L.φ k)
              (seqCenterD inp.decay P L k (pair.1.1 : Nat))
              (seqCenterD inp.decay P L k (pair.2.1.1 : Nat)))
            (Metric.ball 0 (8 * L.lamInf (pair.1.1 : Nat)))
            (Metric.ball 0 (72 * L.lamInf (pair.2.1.1 : Nat))) ∧
          ∀ z ∈ Metric.ball 0 (8 * L.lamInf (pair.1.1 : Nat)),
            ‖d.chartTransition (L.φ k)
              (seqCenterD inp.decay P L k (pair.1.1 : Nat))
              (seqCenterD inp.decay P L k (pair.2.1.1 : Nat)) z‖ =
                inp.decay.dist (L.φ k)
                  (seqCenterD inp.decay P L k (pair.2.1.1 : Nat))
                  (d.chartMap (L.φ k)
                    (seqCenterD inp.decay P L k (pair.1.1 : Nat)) z)) ∧
        (d.chartOverlapOn (L.φ k)
            (seqCenterD inp.decay P L k (pair.2.1.1 : Nat))
            (seqCenterD inp.decay P L k (pair.1.1 : Nat))
            (Metric.ball 0 (8 * L.lamInf (pair.2.1.1 : Nat))) ∧
          Set.MapsTo
            (d.chartTransition (L.φ k)
              (seqCenterD inp.decay P L k (pair.2.1.1 : Nat))
              (seqCenterD inp.decay P L k (pair.1.1 : Nat)))
            (Metric.ball 0 (8 * L.lamInf (pair.2.1.1 : Nat)))
            (Metric.ball 0 (72 * L.lamInf (pair.1.1 : Nat))) ∧
          ∀ z ∈ Metric.ball 0 (8 * L.lamInf (pair.2.1.1 : Nat)),
            ‖d.chartTransition (L.φ k)
              (seqCenterD inp.decay P L k (pair.2.1.1 : Nat))
              (seqCenterD inp.decay P L k (pair.1.1 : Nat)) z‖ =
                inp.decay.dist (L.φ k)
                  (seqCenterD inp.decay P L k (pair.1.1 : Nat))
                  (d.chartMap (L.φ k)
                    (seqCenterD inp.decay P L k (pair.2.1.1 : Nat)) z)) ∧
        Metric.ball (0 : E) (72 * L.lamInf (pair.1.1 : Nat)) ⊆
          Metric.ball 0
            (d.ratio * inp.decay.mu
              (inp.decay.dist (L.φ k)
                (seqCenterD inp.decay P L k (pair.1.1 : Nat))
                (X.obj (L.φ k)).basepoint)) ∧
        Metric.ball (0 : E) (72 * L.lamInf (pair.2.1.1 : Nat)) ⊆
          Metric.ball 0
            (d.ratio * inp.decay.mu
              (inp.decay.dist (L.φ k)
                (seqCenterD inp.decay P L k (pair.2.1.1 : Nat))
                (X.obj (L.φ k)).basepoint)) := by
    filter_upwards [d.transition_patch_eventually inp aMin hphys P L hcomplete hconn r hratio,
      Filter.eventually_all.mpr hcenter,
      Filter.eventually_all.mpr fun alpha => Filter.eventually_all.mpr (hsep alpha),
      Filter.eventually_all.mpr hpair] with k hpatchK hcenterK hsepK hpairK
    exact ⟨hpatchK, ⟨hcenterK, hsepK⟩, hpairK⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
  let shift : Nat → Nat := fun k => k + N
  have hshift : StrictMono shift := by
    intro a b hab
    exact Nat.add_lt_add_right hab N
  let L0 := L.subseq hshift
  have hstage (k : Nat) := hN (shift k) (by
    simpa only [shift] using Nat.le_add_left N k)
  let d0 := d.subseq L0.φ
  let x0 : PairSlot → ∀ k : Nat, ((X.subseq L0.φ).obj k).M :=
    fun pair k => seqCenterD inp.decay P L0 k (pair.1.1 : Nat)
  let y0 : PairSlot → ∀ k : Nat, ((X.subseq L0.φ).obj k).M :=
    fun pair k => seqCenterD inp.decay P L0 k (pair.2.1.1 : Nat)
  let U8 : PairSlot → Set E := fun pair =>
    Metric.ball 0 (8 * L.lamInf (pair.1.1 : Nat))
  let V8 : PairSlot → Set E := fun pair =>
    Metric.ball 0 (8 * L.lamInf (pair.2.1.1 : Nat))
  let Ua : PairSlot → Set E := fun pair =>
    Metric.ball 0 (72 * L.lamInf (pair.1.1 : Nat))
  let Va : PairSlot → Set E := fun pair =>
    Metric.ball 0 (72 * L.lamInf (pair.2.1.1 : Nat))
  obtain ⟨tau, htau, hlim⟩ :=
    trans_fin (I := I) (X := X.subseq L0.φ)
      (Finset.univ : Finset PairSlot) d0 x0 y0 U8 V8 Ua Va
      (fun _ _ => Metric.isOpen_ball)
      (fun _ _ => Metric.isOpen_ball)
      (fun _ _ => Metric.isOpen_ball)
      (fun _ _ => Metric.isOpen_ball)
      (fun pair _ => by
        refine ⟨72 * L.lamInf (pair.1.1 : Nat), ?_⟩
        intro z hz
        exact le_of_lt (by
          simpa only [Ua, Metric.mem_ball, dist_zero_right] using hz))
      (fun pair _ => by
        refine ⟨72 * L.lamInf (pair.2.1.1 : Nat), ?_⟩
        intro z hz
        exact le_of_lt (by
          simpa only [Va, Metric.mem_ball, dist_zero_right] using hz))
      (fun pair _ k => by
        have hk := (hstage k).2.2 pair
        with_unfolding_all
          exact hk.2.2.1)
      (fun pair _ k => by
        have hk := (hstage k).2.2 pair
        with_unfolding_all
          exact hk.2.2.2)
      (fun pair _ k => by
        have hk := (hstage k).2.2 pair
        with_unfolding_all
          exact hk.1.1)
      (fun pair _ k => by
        have hk := (hstage k).2.2 pair
        with_unfolding_all
          exact hk.2.1.1)
      (fun pair _ k => by
        have hk := (hstage k).2.2 pair
        with_unfolding_all
          exact hk.1.2.1)
      (fun pair _ k => by
        have hk := (hstage k).2.2 pair
        with_unfolding_all
          exact hk.2.1.2.1)
  have hlim0 (pair : PairSlot) :=
    hlim pair (Finset.mem_univ pair)
  let J : PairSlot → E → E := fun pair =>
    Classical.choose (hlim0 pair)
  let Jbar : PairSlot → E → E := fun pair =>
    Classical.choose (Classical.choose_spec (hlim0 pair))
  have hspec (pair : PairSlot) :
      ContDiffOn Real (⊤ : ℕ∞) (J pair) (U8 pair) ∧
      ContDiffOn Real (⊤ : ℕ∞) (Jbar pair) (V8 pair) ∧
      MapCInfConvergenceOnCompacts (U8 pair)
        (fun k => d0.chartTransition (tau k)
          (x0 pair (tau k)) (y0 pair (tau k))) (J pair) ∧
      MapCInfConvergenceOnCompacts (V8 pair)
        (fun k => d0.chartTransition (tau k)
          (y0 pair (tau k)) (x0 pair (tau k))) (Jbar pair) ∧
      (∀ z ∈ U8 pair, J pair z ∈ V8 pair →
        Jbar pair (J pair z) = z) ∧
      (∀ z ∈ V8 pair, Jbar pair z ∈ U8 pair →
        J pair (Jbar pair z) = z) := by
    simpa only [J, Jbar] using
      Classical.choose_spec (Classical.choose_spec (hlim0 pair))
  let phi : Nat → Nat := shift ∘ tau
  have hphi : StrictMono phi := hshift.comp htau
  let Lphi := L.subseq hphi
  let U : LiveSlot L inp.pack r → Set E := fun alpha => transitionPatch L alpha
  let C0 : LiveSlot L inp.pack r → Set E := fun alpha => innerTransitionCore L alpha
  let C1 : LiveSlot L inp.pack r → Set E := fun alpha => outerTransitionCore L alpha
  let Jinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E :=
    fun alpha target => J ⟨alpha, target⟩
  let Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E :=
    fun alpha target => Jbar ⟨alpha, target⟩
  let aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real := fun alpha gamma =>
    if htarget : ∃ target : InterSlot L inp.pack r alpha,
        target.1.1 = gamma then
      let target := Classical.choose htarget
      fun z => gluingBump (L.lamInf (gamma : Nat))
        (inp.decay.lambda_pos inp.divisor_pos (L.rInf (gamma : Nat)))
        (‖Jinf alpha target z‖ ^ 2)
    else fun _ => 0
  have hpatchPhi (k : Nat) :
      let j := Lphi.φ k
      let Y := X.obj j
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : MetricSpace Y.M := (P j).ms
      (∀ alpha : LiveSlot L inp.pack r,
        U alpha ⊆ Metric.ball 0
            (d.chart j
              (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).radius ∧
        Set.MapsTo
          (d.chart j
            (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).hom
          (U alpha)
          (Lphi.hatBall inp.decay inp.D P inp.pack r k alpha.1 ∩
            ⋃ gamma : Fin (inp.pack.A r),
              Lphi.innerBall inp.decay inp.D P inp.pack r k gamma)) ∧
      Lphi.hatSourceBall inp.decay P r k ⊆
        ⋃ alpha : LiveSlot L inp.pack r,
          (d.chart j
            (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).hom ''
              interior (C0 alpha) ∧
      ∀ y ∈ Lphi.hatSourceBall inp.decay P r k,
        ∃ (alpha : LiveSlot L inp.pack r) (z : E),
          (d.chart j
              (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).hom z = y ∧
            Metric.closedBall z (transitionCoreBuffer L alpha) ⊆
              interior (C0 alpha) := by
    have hk := (hstage (tau k)).1
    dsimp only [U, C0]
    convert hk using 1
    all_goals
      simp only [Lphi, phi, NetLimitData.subseq_phi, Function.comp_apply,
        seqCenterD_subseq, NetLimitData.hatBall_subseq,
        NetLimitData.innerBall_subseq, NetLimitData.hatSourceBall_subseq]
    all_goals rfl
  have hgeom := transition_patch_geometry inp P L r
  have hlimAll : ∀ alpha,
      HasAtomWeightLimOn (I := I) d.chart
        inp.decay inp.divisor_pos P Lphi inp.realizes inp.pack r hr
        (fun k => seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
        (U alpha) (aInf alpha) := by
    intro alpha
    let alphaPhi : LiveSlot Lphi inp.pack r :=
      ⟨alpha.1, by simpa only [Lphi, NetLimitData.subseq] using alpha.2⟩
    let beta : ∀ k : Nat, (X.obj (Lphi.φ k)).M :=
      fun k => seqCenterD inp.decay P Lphi k (alpha.1 : Nat)
    have hU8alpha :
        U alpha ⊆ Metric.ball (0 : E)
          (8 * L.lamInf (alpha.1 : Nat)) := by
      simpa only [U] using hgeom.2.1 alpha
    have hsourcePhi (k : Nat) :
        letI : TopologicalSpace (X.obj (Lphi.φ k)).M :=
          (X.obj (Lphi.φ k)).topology
        letI : ChartedSpace H (X.obj (Lphi.φ k)).M :=
          (X.obj (Lphi.φ k)).charted
        letI : IsManifold I ∞ (X.obj (Lphi.φ k)).M :=
          (X.obj (Lphi.φ k)).smooth
        letI : T2Space (TangentBundle I (X.obj (Lphi.φ k)).M) :=
          (X.obj (Lphi.φ k)).t2TangentBundle
        Set.MapsTo
          (d.chart (Lphi.φ k) (beta k)).hom
          (U alpha)
          (⋃ gamma : Fin (inp.pack.A r),
            Lphi.innerBall inp.decay inp.D P inp.pack r k gamma) := by
      let : TopologicalSpace (X.obj (Lphi.φ k)).M :=
        (X.obj (Lphi.φ k)).topology
      let : ChartedSpace H (X.obj (Lphi.φ k)).M :=
        (X.obj (Lphi.φ k)).charted
      let : IsManifold I ∞ (X.obj (Lphi.φ k)).M :=
        (X.obj (Lphi.φ k)).smooth
      let : T2Space (TangentBundle I (X.obj (Lphi.φ k)).M) :=
        (X.obj (Lphi.φ k)).t2TangentBundle
      intro z hz
      exact ((hpatchPhi k).1 alpha).2 hz |>.2
    have hJInf (target : InterSlot L inp.pack r alpha) :
        ContDiffOn Real (⊤ : ℕ∞) (Jinf alpha target) (U alpha) := by
      have hs := (hspec (⟨alpha, target⟩ : PairSlot)).1.mono hU8alpha
      simpa only [Jinf, J, U8] using hs
    have hJConvergence (target : InterSlot L inp.pack r alpha) :
        MapCInfConvergenceOnCompacts (U alpha)
          (fun k => d.chartTransition (Lphi.φ k)
            (beta k)
            (seqCenterD inp.decay P Lphi k (target.1.1 : Nat)))
          (Jinf alpha target) := by
      intro K hK hKU p
      have hc := (hspec (⟨alpha, target⟩ : PairSlot)).2.2.1
        K hK (hKU.trans hU8alpha) p
      with_unfolding_all
        exact hc
    have hJStage (target : InterSlot L inp.pack r alpha) (k : Nat) :
        ContDiffOn Real (⊤ : ℕ∞)
          (d.chartTransition (Lphi.φ k)
            (beta k)
            (seqCenterD inp.decay P Lphi k (target.1.1 : Nat)))
          (U alpha) := by
      have hp := (hstage (tau k)).2.2 (⟨alpha, target⟩ : PairSlot)
      have hov :
          d.chartOverlapOn (Lphi.φ k)
            (beta k)
            (seqCenterD inp.decay P Lphi k (target.1.1 : Nat))
            (Metric.ball (0 : E)
              (8 * L.lamInf (alpha.1 : Nat))) := by
        with_unfolding_all
          exact hp.1.1
      let : TopologicalSpace (X.obj (Lphi.φ k)).M :=
        (X.obj (Lphi.φ k)).topology
      let : ChartedSpace H (X.obj (Lphi.φ k)).M :=
        (X.obj (Lphi.φ k)).charted
      let : IsManifold I ∞ (X.obj (Lphi.φ k)).M :=
        (X.obj (Lphi.φ k)).smooth
      let : T2Space (TangentBundle I (X.obj (Lphi.φ k)).M) :=
        (X.obj (Lphi.φ k)).t2TangentBundle
      have hs := (d.chart (Lphi.φ k) (beta k)).transition_smooth
        (d.chart (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (target.1.1 : Nat)))
        (by simpa only [BoundedGeometryNormalChartData.chartOverlapOn] using hov)
      simpa only [BoundedGeometryNormalChartData.chartTransition] using hs.mono hU8alpha
    have hread (target : InterSlot L inp.pack r alpha) :
        ∀ᶠ k : Nat in Filter.atTop,
          ∀ z ∈ U alpha,
            ‖d.chartTransition (Lphi.φ k)
              (beta k)
              (seqCenterD inp.decay P Lphi k (target.1.1 : Nat)) z‖ =
              inp.decay.dist (Lphi.φ k)
                (seqCenterD inp.decay P Lphi k (target.1.1 : Nat))
                (d.chartMap (Lphi.φ k) (beta k) z) := by
      refine Filter.Eventually.of_forall fun k z hz => ?_
      have hp := (hstage (tau k)).2.2 (⟨alpha, target⟩ : PairSlot)
      have hreadK := hp.1.2.2 z (hU8alpha hz)
      with_unfolding_all
        exact hreadK
    have hatom (gamma : Fin (inp.pack.A r)) :
        MapCInfConvergenceOnCompacts (U alpha)
          (fun k => seqAtomOn (I := I) d.chart inp.decay inp.divisor_pos P Lphi
            inp.pack r beta gamma k)
          (aInf alpha gamma) := by
      by_cases htarget : ∃ target : InterSlot L inp.pack r alpha,
          target.1.1 = gamma
      · let target := Classical.choose htarget
        have hslot : target.1.1 = gamma := Classical.choose_spec htarget
        let gammaPhi : LiveSlot Lphi inp.pack r :=
          ⟨target.1.1, by
            simpa only [Lphi, NetLimitData.subseq] using target.1.2⟩
        have hc := d.atomOn_live_convergence inp P Lphi r
          alphaPhi gammaPhi (hgeom.1 alpha) (hJConvergence target)
          (hJStage target) (hJInf target) (hread target)
        simpa only [aInf, dite_eq_left htarget, target, Jinf, beta, alphaPhi,
          gammaPhi, hslot, Lphi, NetLimitData.subseq_lamInf] using hc
      · cases hgamma : L.alive (gamma : Nat) with
        | false =>
            have hgammaPhi : Lphi.alive (gamma : Nat) = false := by
              simpa only [Lphi, NetLimitData.subseq] using hgamma
            simpa only [aInf, dite_eq_right htarget] using
              atomOn_dead_convergence (I := I) d.chart inp.decay inp.divisor_pos P Lphi
                inp.pack r beta gamma (hgeom.1 alpha) hgammaPhi
        | true =>
            rcases hstable (alpha.1 : Nat) (gamma : Nat) with hinter | hdisjoint
            · exact (htarget
                ⟨⟨⟨gamma, hgamma⟩, hinter⟩, rfl⟩).elim
            · have hdisjointPhi : ∀ᶠ k in Filter.atTop,
                  ¬ BInter inp.decay inp.D P Lphi.lamInf
                    (alpha.1 : Nat) (gamma : Nat) (Lphi.φ k) := by
                with_unfolding_all
                  exact hphi.tendsto_atTop.eventually hdisjoint
              have hsourceTail : ∀ᶠ k in Filter.atTop,
                  letI : TopologicalSpace (X.obj (Lphi.φ k)).M :=
                    (X.obj (Lphi.φ k)).topology
                  letI : ChartedSpace H (X.obj (Lphi.φ k)).M :=
                    (X.obj (Lphi.φ k)).charted
                  letI : IsManifold I ∞ (X.obj (Lphi.φ k)).M :=
                    (X.obj (Lphi.φ k)).smooth
                  letI : T2Space (TangentBundle I (X.obj (Lphi.φ k)).M) :=
                    (X.obj (Lphi.φ k)).t2TangentBundle
                  Set.MapsTo
                    (d.chart (Lphi.φ k) (beta k)).hom
                    (U alpha)
                    (Lphi.hatBall inp.decay inp.D P inp.pack r k alpha.1) :=
                Filter.Eventually.of_forall fun k z hz =>
                  ((hpatchPhi k).1 alpha).2 hz |>.1
              simpa only [aInf, dite_eq_right htarget] using
                atomOn_disjoint_convergence (I := I) d.chart inp.decay inp.divisor_pos P Lphi
                  inp.pack r beta alpha.1 gamma (hgeom.1 alpha)
                  hsourceTail hdisjointPhi
    have hdead (gamma : Fin (inp.pack.A r))
        (hgamma : Lphi.alive (gamma : Nat) = false) :
        aInf alpha gamma = 0 := by
      have hnone : ¬ ∃ target : InterSlot L inp.pack r alpha,
          target.1.1 = gamma := by
        rintro ⟨target, hslot⟩
        have htrue : Lphi.alive (gamma : Nat) = true := by
          simpa only [Lphi, NetLimitData.subseq, hslot] using target.1.2
        rw [hgamma] at htrue
        contradiction
      simp only [aInf, dite_eq_right hnone]
      rfl
    have hatomSmooth (k : Nat) (gamma : Fin (inp.pack.A r)) :
        ContDiffOn Real (∞ : WithTop ℕ∞)
          (seqAtomOn (I := I) d.chart inp.decay inp.divisor_pos P Lphi
            inp.pack r beta gamma k) (U alpha) := by
      by_cases htarget : ∃ target : InterSlot L inp.pack r alpha,
          target.1.1 = gamma
      · let target := Classical.choose htarget
        have hslot : target.1.1 = gamma := Classical.choose_spec htarget
        have hgamma : L.alive (gamma : Nat) = true := by
          simpa only [hslot] using target.1.2
        have hc0 :=
          ((hstage (tau k)).2.1.1 gamma).2 hgamma
        have hc :
            seqCenter inp.decay inp.D P (Lphi.φ k) (gamma : Nat) =
              some (seqCenterD inp.decay P Lphi k (gamma : Nat)) := by
          with_unfolding_all
            exact hc0
        have hreadK (z : E) (hz : z ∈ U alpha) :
            ‖d.chartTransition (Lphi.φ k)
              (beta k)
              (seqCenterD inp.decay P Lphi k (gamma : Nat)) z‖ =
              inp.decay.dist (Lphi.φ k)
                (seqCenterD inp.decay P Lphi k (gamma : Nat))
                (d.chartMap (Lphi.φ k) (beta k) z) := by
          have hp := (hstage (tau k)).2.2
            (⟨alpha, target⟩ : PairSlot)
          have hr := hp.1.2.2 z (hU8alpha hz)
          simpa only [Lphi, phi, NetLimitData.subseq_phi,
            Function.comp_apply, beta, seqCenterD_subseq, hslot] using hr
        have hsmooth := normBump_smooth (hJStage target k)
          (Lphi.lamInf (gamma : Nat))
          (inp.decay.lambda_pos inp.divisor_pos (Lphi.rInf (gamma : Nat)))
        have hsmooth' : ContDiffOn Real (∞ : WithTop ℕ∞)
            (fun z => gluingBump (Lphi.lamInf (gamma : Nat))
              (inp.decay.lambda_pos inp.divisor_pos (Lphi.rInf (gamma : Nat)))
              (‖d.chartTransition (Lphi.φ k)
                (beta k)
                (seqCenterD inp.decay P Lphi k (gamma : Nat)) z‖ ^ 2))
            (U alpha) := by
          simpa only [hslot] using hsmooth
        exact ContDiffOn.congr hsmooth' fun z hz =>
          seqAtomOn_eq_gluingBump_chartTransition_norm_sq inp d P Lphi r k alpha.1 gamma hc
            (hreadK z hz)
      · cases hgamma : L.alive (gamma : Nat) with
        | false =>
            have hnone0 :=
              ((hstage (tau k)).2.1.1 gamma).1 hgamma
            have hnone :
                seqCenter inp.decay inp.D P (Lphi.φ k) (gamma : Nat) = none := by
              simpa only [Lphi, phi, L0, Function.comp_apply,
                NetLimitData.subseq] using hnone0
            refine ContDiffOn.congr
              (contDiffOn_const : ContDiffOn Real (∞ : WithTop ℕ∞)
                (fun _ : E => (0 : Real)) (U alpha)) fun z _ => ?_
            simp [seqAtomOn,
              seqAtom_none inp.decay inp.divisor_pos P Lphi inp.pack r k gamma hnone]
        | true =>
            rcases hstable (alpha.1 : Nat) (gamma : Nat) with hinter | hdisjoint
            · exact (htarget
                ⟨⟨⟨gamma, hgamma⟩, hinter⟩, rfl⟩).elim
            · have hdisjoint0 :=
                (hstage (tau k)).2.1.2 alpha gamma hdisjoint
              have hdisjointK :
                  ¬ BInter inp.decay inp.D P Lphi.lamInf
                    (alpha.1 : Nat) (gamma : Nat) (Lphi.φ k) := by
                with_unfolding_all
                  exact hdisjoint0
              refine ContDiffOn.congr
                (contDiffOn_const : ContDiffOn Real (∞ : WithTop ℕ∞)
                  (fun _ : E => (0 : Real)) (U alpha)) fun z hz => ?_
              by_contra hne
              apply hdisjointK
              exact Lphi.binter_of_mem_hat inp.decay inp.divisor_pos P inp.pack r k
                (((hpatchPhi k).1 alpha).2 hz).1
                (seqAtom_mem_hat inp.decay inp.divisor_pos P Lphi inp.pack r k
                  gamma (by simpa only [seqAtomOn] using hne))
    have hatomInfSmooth (gamma : Fin (inp.pack.A r)) :
        ContDiffOn Real (∞ : WithTop ℕ∞) (aInf alpha gamma) (U alpha) := by
      by_cases htarget : ∃ target : InterSlot L inp.pack r alpha,
          target.1.1 = gamma
      · let target := Classical.choose htarget
        simpa only [aInf, dite_eq_left htarget, target] using
          normBump_smooth (hJInf target)
            (L.lamInf (gamma : Nat))
            (inp.decay.lambda_pos inp.divisor_pos (L.rInf (gamma : Nat)))
      · simpa only [aInf, dite_eq_right htarget] using
          (contDiffOn_const : ContDiffOn Real (∞ : WithTop ℕ∞)
            (fun _ : E => (0 : Real)) (U alpha))
    exact HasAtomWeightLimOn.of_atoms (I := I) d.chart inp.divisor_pos P Lphi
      inp.realizes inp.pack r hr beta (U alpha) (hgeom.1 alpha)
      hsourcePhi (aInf alpha) hdead hatom hatomSmooth hatomInfSmooth
  have hweightAll : ∀ alpha,
      centerAverage.WeightDataOn (U alpha)
        (fun _ : Fin (inp.pack.A r) => Set.univ)
        (fun z gamma =>
          rawWeights
            (cutRaw
              (aInf alpha (baseIndex inp.decay inp.realizes inp.pack hr))
              (aInf alpha) (baseIndex inp.decay inp.realizes inp.pack hr))
            z gamma) := by
    intro alpha
    exact (hlimAll alpha).raw_weightDataOn
      (Filter.Eventually.of_forall fun k z hz =>
        ((hpatchPhi k).1 alpha).2 hz |>.2)
  have htransAll : ∀ alpha target,
      ContDiffOn Real (⊤ : ℕ∞) (Jinf alpha target)
          (Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat))) ∧
      ContDiffOn Real (⊤ : ℕ∞) (Jbarinf alpha target)
          (Metric.ball 0 (8 * L.lamInf (target.1.1 : Nat))) ∧
      ContinuousOn (Jinf alpha target)
          (Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat))) ∧
      ContinuousOn (Jbarinf alpha target)
          (Metric.ball 0 (8 * L.lamInf (target.1.1 : Nat))) ∧
      MapCInfConvergenceOnCompacts
        (Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat)))
        (fun k => d.chartTransition (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
          (seqCenterD inp.decay P Lphi k (target.1.1 : Nat)))
        (Jinf alpha target) ∧
      MapCInfConvergenceOnCompacts
        (Metric.ball 0 (8 * L.lamInf (target.1.1 : Nat)))
        (fun k => d.chartTransition (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (target.1.1 : Nat))
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)))
        (Jbarinf alpha target) ∧
      (∀ z, z ∈ Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat)) →
        Jinf alpha target z ∈
            Metric.ball 0 (8 * L.lamInf (target.1.1 : Nat)) →
          Jbarinf alpha target (Jinf alpha target z) = z) ∧
      ∀ w, w ∈ Metric.ball 0 (8 * L.lamInf (target.1.1 : Nat)) →
        Jbarinf alpha target w ∈
            Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat)) →
          Jinf alpha target (Jbarinf alpha target w) = w := by
    intro alpha target
    have hs := hspec (⟨alpha, target⟩ : PairSlot)
    have hsmoothF : ContDiffOn Real (⊤ : ℕ∞) (Jinf alpha target)
        (Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat))) := by
      simpa only [Jinf, J, U8] using hs.1
    have hsmoothR : ContDiffOn Real (⊤ : ℕ∞) (Jbarinf alpha target)
        (Metric.ball 0 (8 * L.lamInf (target.1.1 : Nat))) := by
      simpa only [Jbarinf, Jbar, V8] using hs.2.1
    refine ⟨hsmoothF, hsmoothR, hsmoothF.continuousOn,
      hsmoothR.continuousOn, ?_, ?_, ?_, ?_⟩
    · with_unfolding_all
        exact hs.2.2.1
    · with_unfolding_all
        exact hs.2.2.2.1
    · simpa only [Jinf, Jbarinf, J, Jbar, U8, V8] using
        hs.2.2.2.2.1
    · simpa only [Jinf, Jbarinf, J, Jbar, U8, V8] using
        hs.2.2.2.2.2
  have hsmoothAll (alpha : LiveSlot L inp.pack r)
      (target : InterSlot L inp.pack r alpha) (k : Nat) :
      let Y := X.obj (Lphi.φ k)
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      ContDiffOn Real (⊤ : ℕ∞)
        (d.chartTransition (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
          (seqCenterD inp.decay P Lphi k (target.1.1 : Nat)))
        (Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat))) ∧
      ContDiffOn Real (⊤ : ℕ∞)
        (d.chartTransition (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (target.1.1 : Nat))
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)))
        (Metric.ball 0 (8 * L.lamInf (target.1.1 : Nat))) := by
    let : TopologicalSpace (X.obj (Lphi.φ k)).M :=
      (X.obj (Lphi.φ k)).topology
    let : ChartedSpace H (X.obj (Lphi.φ k)).M :=
      (X.obj (Lphi.φ k)).charted
    let : IsManifold I ∞ (X.obj (Lphi.φ k)).M :=
      (X.obj (Lphi.φ k)).smooth
    let : T2Space (TangentBundle I (X.obj (Lphi.φ k)).M) :=
      (X.obj (Lphi.φ k)).t2TangentBundle
    have hp := (hstage (tau k)).2.2 (⟨alpha, target⟩ : PairSlot)
    have hovF :
        d.chartOverlapOn (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
          (seqCenterD inp.decay P Lphi k (target.1.1 : Nat))
          (Metric.ball (0 : E)
            (8 * L.lamInf (alpha.1 : Nat))) := by
      with_unfolding_all
        exact hp.1.1
    have hovR :
        d.chartOverlapOn (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (target.1.1 : Nat))
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
          (Metric.ball (0 : E)
            (8 * L.lamInf (target.1.1 : Nat))) := by
      with_unfolding_all
        exact hp.2.1.1
    have hsF :=
      (d.chart (Lphi.φ k)
        (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).transition_smooth
        (d.chart (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (target.1.1 : Nat)))
        (by simpa only [BoundedGeometryNormalChartData.chartOverlapOn] using hovF)
    have hsR :=
      (d.chart (Lphi.φ k)
        (seqCenterD inp.decay P Lphi k (target.1.1 : Nat))).transition_smooth
        (d.chart (Lphi.φ k)
          (seqCenterD inp.decay P Lphi k (alpha.1 : Nat)))
        (by simpa only [BoundedGeometryNormalChartData.chartOverlapOn] using hovR)
    exact ⟨by simpa only [BoundedGeometryNormalChartData.chartTransition] using hsF,
      by simpa only [BoundedGeometryNormalChartData.chartTransition] using hsR⟩
  have hchartAll (k : Nat) :
      let Y := X.obj (Lphi.φ k)
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space Y.M := Y.t2
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : MetricSpace Y.M := (P (Lphi.φ k)).ms
      (∀ alpha : LiveSlot L inp.pack r,
        U alpha ⊆ Metric.ball 0
            (d.chart (Lphi.φ k)
              (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).radius ∧
        Set.MapsTo
          (d.chart (Lphi.φ k)
            (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).hom
          (U alpha)
          (Lphi.hatBall inp.decay inp.D P inp.pack r k alpha.1 ∩
            ⋃ gamma : Fin (inp.pack.A r),
              Lphi.innerBall inp.decay inp.D P inp.pack r k gamma)) ∧
      Lphi.hatSourceBall inp.decay P r k ⊆
        ⋃ alpha : LiveSlot L inp.pack r,
          (d.chart (Lphi.φ k)
            (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))).hom ''
              U alpha := by
    let : TopologicalSpace (X.obj (Lphi.φ k)).M :=
      (X.obj (Lphi.φ k)).topology
    let : ChartedSpace H (X.obj (Lphi.φ k)).M :=
      (X.obj (Lphi.φ k)).charted
    let : IsManifold I ∞ (X.obj (Lphi.φ k)).M :=
      (X.obj (Lphi.φ k)).smooth
    let : T2Space (X.obj (Lphi.φ k)).M :=
      (X.obj (Lphi.φ k)).t2
    let : T2Space (TangentBundle I (X.obj (Lphi.φ k)).M) :=
      (X.obj (Lphi.φ k)).t2TangentBundle
    let : MetricSpace (X.obj (Lphi.φ k)).M := (P (Lphi.φ k)).ms
    refine ⟨(hpatchPhi k).1, ?_⟩
    intro y hy
    obtain ⟨alpha, z, hz, rfl⟩ :=
      Set.mem_iUnion.mp ((hpatchPhi k).2.1 hy)
    refine Set.mem_iUnion.mpr ⟨alpha, z, ?_, rfl⟩
    exact hgeom.2.2.2.2.2.1 alpha
      (interior_subset
        (hgeom.2.2.2.2.1 alpha (interior_subset hz)))
  refine ⟨phi, hphi, U, C0, C1, aInf, Jinf, Jbarinf, ?_⟩
  dsimp only [HasSupportedCenterMapConvergenceOn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simpa only [U] using hgeom.1
  · simpa only [U] using hgeom.2.1
  · simpa only [C0] using hgeom.2.2.1
  · simpa only [C1] using hgeom.2.2.2.1
  · simpa only [C0, C1] using hgeom.2.2.2.2.1
  · simpa only [C1, U] using hgeom.2.2.2.2.2.1
  · simpa only [C0] using hgeom.2.2.2.2.2.2.1
  · simpa only [C0] using hgeom.2.2.2.2.2.2.2.1
  · refine ⟨fun alpha => transitionCoreBuffer L alpha, hgeom.2.2.2.2.2.2.2.2, ?_⟩
    intro k
    with_unfolding_all
      exact (hpatchPhi k).2.2
  · intro k
    with_unfolding_all
      exact (hpatchPhi k).2.1
  · intro k
    simp only [NormalChartFamily.hom, NormalChartFamily.radius]
    convert hchartAll k using 1
    all_goals
      simp only [Lphi, phi, NetLimitData.subseq_phi, Function.comp_apply,
        seqCenterD_subseq, NetLimitData.hatBall_subseq,
        NetLimitData.innerBall_subseq, NetLimitData.hatSourceBall_subseq]
    all_goals rfl
  · with_unfolding_all
      exact hlimAll
  · exact hweightAll
  · intro alpha target
    with_unfolding_all
      exact htransAll alpha target
  · intro alpha target k
    with_unfolding_all
      exact hsmoothAll alpha target k

end BoundedGeometryNormalChartData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/CenterMap/Convergence/HigherRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageComparison/HigherRegularity.lean ======
section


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

namespace BoundedGeometryNormalChartData

theorem stage_root_tail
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
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (hdiag :
      let Lphi := L.subseq hphi
      ∀ n, IsNormalDiag (I := I) (X.obj (Lphi.φ n))
        (hcomplete.complete (Lphi.φ n)) (hconn (Lphi.φ n))
        (seqCenterD inp.decay P Lphi n (alpha.1 : Nat))
        (q alpha) (δ alpha) (e n)
        (c := d.chart (Lphi.φ n)
          (seqCenterD inp.decay P Lphi n (alpha.1 : Nat))))
    (hfence :
      let Lphi := L.subseq hphi
      ∀ n, NormalDiagFence (I := I) (X.obj (Lphi.φ n))
        (seqCenterD inp.decay P Lphi n (alpha.1 : Nat))
        (q alpha) (e n)
        (c := d.chart (Lphi.φ n)
          (seqCenterD inp.decay P Lphi n (alpha.1 : Nat))))
    (W : Set E) (PhiInf : E → E) (rootRho : Real)
    (Phi3 : Nat → Nat → Nat → E → E)
    (hroot : HasStageRootCube inp P L hr phi hphi C1 alpha e
      W PhiInf rootRho Phi3 (chart := d.chart)) :
    HasStageRootChartEquation inp P L hr phi hphi C0 alpha Phi3
      (chart := d.chart) := by
  dsimp only [HasStageRootChartEquation]
  rcases hroot with
    ⟨_hW, _hWcpt, hC1W, hrootRho, hPhiInf, _htriple,
      Nroot, hrootTail⟩
  have heps : 0 < rootRho / 4 := by positivity
  obtain ⟨rad, hrad, hradSmall, Ncm, hcmTail⟩ :=
    d.actual_cm_tail inp aMin haMin hphys P L hr phi hphi
      U C0 C1 aInf Jinf Jbarinf hdata hcomplete hconn q δ
      hqdata hbranch alpha (rootRho / 4) heps
  obtain ⟨Ntgt, htgtTail⟩ :=
    d.points_target_tail inp aMin haMin hphys P L hstable hr
      phi hphi U C0 C1 aInf Jinf Jbarinf hdata hcomplete hconn
      q δ hqdata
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
      (fun y : Yl.M ↦ TangentSpace I y) :=
    Yl.riemBundle_cont (I := I)
  let : EMetricSpace Yl.M := Yl.emetricSpace (I := I)
  let : CompleteSpace Yl.M :=
    MetricComplete.complete (I := I) Yl (hcomplete.complete (Lphi.φ l))
  let : MetricSpace Yl.M :=
    HopfRinow.riemMetricSpace (I := I) (M := Yl.M)
  let chiK := d.chart (Lphi.φ k)
    (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
  let chiL := d.chart (Lphi.φ l)
    (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
  let mu := stageWeightSub inp P L hr phi hphi alpha k
    (chart := d.chart)
  let stagePoints := fun w gamma =>
    chiL.hom (stagePointsSub inp P L phi hphi alpha k l w gamma
      (chart := d.chart))
  let qstar := chiL.hom
  let p := qstar z
  let x0 := seqCenterD inp.decay P Lphi l (alpha.1 : Nat)
  let join := minJoin (I := I) Yl.metric (normal_enorm (I := I) Yl)
  let points := centerAverage.activeFill mu stagePoints qstar z
  have hcmOut := hcmTail k hkCm l hlCm z hz
  dsimp only at hcmOut
  rcases hcmOut with ⟨hcm, hstrict, hcoord⟩
  let c := centerOfMass (I := I) Yl.metric (mu z) points join p rad hcm
  let zc := chiL.inv c
  let xi : Fin (inp.pack.A r) → E := fun i => chiL.inv (points i)
  have hzcClose : dist zc z < rootRho := by
    have hfour : 4 * rad < rootRho := by nlinarith [hradSmall]
    have hcoordLe : dist zc z ≤ 4 * rad := by
      simpa only [zc, c, mu, points, join, p, qstar, stagePoints, chiL] using
        hcoord
    exact hcoordLe.trans_lt hfour
  dsimp only [HasLiveChartCenterSolution, HasChartCenterOfMassSolution] at hstrict
  rcases hstrict with ⟨hqSel, eSel, heSel, hfSel, hread⟩
  rcases hread with ⟨hcTarget, hsol⟩
  let chartSel := chiL
  have hsolSel : HasCenterOfMassChartSolution (I := I) Yl.metric
      (normal_enorm (I := I) Yl) x0 chartSel
      (IsNormalDiag.toBranch (I := I) Yl
        (hcomplete.complete (Lphi.φ l)) (hconn (Lphi.φ l))
        x0 hqSel heSel) zc (mu z, xi) := by
    with_unfolding_all
      exact hsol
  have htgtSel : ∀ i, (zc, xi i) ∈ eSel.target := by
    intro i
    have hzcTarget : chartSel.hom zc ∈ chartSel.restrictBall.target := by
      have hmap := chartSel.restrictBall.map_source hsolSel.1
      change chartSel.hom zc ∈ chartSel.restrictBall.target at hmap
      exact hmap
    have hxiTarget :
        chartSel.hom (xi i) ∈ chartSel.restrictBall.target := by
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
    have hout' :
        (chartSel.inv (chartSel.hom zc),
          chartSel.inv (chartSel.hom (xi i))) ∈ eSel.target := by
      with_unfolding_all
        exact hout
    rwa [hzcDecode, hxiDecode] at hout'
  have hselZero : invVelocitySum eSel (mu z) xi zc = 0 :=
    (IsNormalDiag.chartCenterOfMassEquation_zero_iff (I := I) Yl
      (hcomplete.complete (Lphi.φ l)) (hconn (Lphi.φ l))
      x0 hqSel heSel hfSel zc (mu z) xi htgtSel).mp
        hsolSel.2.2.2.1
  have heCanon : IsNormalDiag (I := I) Yl
      (hcomplete.complete (Lphi.φ l)) (hconn (Lphi.φ l)) x0
      (q alpha) (δ alpha) (e l) (c := chiL) := by
    simpa only [Lphi, Yl, x0, chiL] using hdiag l
  have hfCanon : NormalDiagFence (I := I) Yl x0
      (q alpha) (e l) (c := chiL) := by
    simpa only [Lphi, Yl, x0, chiL] using hfence l
  have heq : e l ≈ eSel :=
    IsNormalDiag.eqOnSource (I := I) Yl
      (hcomplete.complete (Lphi.φ l)) (hconn (Lphi.φ l)) x0
      heCanon hfCanon heSel hfSel
  have hcanonXiZero : invVelocitySum (e l) (mu z) xi zc = 0 := by
    calc
      invVelocitySum (e l) (mu z) xi zc =
          invVelocitySum eSel (mu z) xi zc :=
        (invVelocitySum_congr_br eSel (e l) (mu z) xi zc
          (Setoid.symm heq)
          (fun i _hne => by
            simpa only [zc, xi, c, mu, points, join, p] using
              htgtSel i)).symm
      _ = 0 := hselZero
  obtain ⟨_hU, _hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr d.chart U C0 C1 aInf Jinf Jbarinf
      alpha
  have hzU : z ∈ U alpha :=
    hC1U (interior_subset (hC01 hz))
  have hxi : ∀ i, mu z i ≠ 0 →
      xi i = stagePointsSub inp P L phi hphi alpha k l z i
        (chart := d.chart) := by
    intro i hi
    have hdecode :=
      htgtTail k hkTarget l hlTarget alpha z hzU i hi
    dsimp only at hdecode
    dsimp only [xi, points]
    simp only [centerAverage.activeFill, hi, ↓reduceIte]
    change chiL.inv
      (chiL.hom
        (stagePointsSub inp P L phi hphi alpha k l z i
          (chart := d.chart))) =
      stagePointsSub inp P L phi hphi alpha k l z i
        (chart := d.chart)
    rw [hdecode.1]
    exact hdecode.2
  have hcanonPointsZero : invVelocitySum (e l) (mu z)
      (stagePointsSub inp P L phi hphi alpha k l z
        (chart := d.chart)) zc = 0 := by
    calc
      invVelocitySum (e l) (mu z)
          (stagePointsSub inp P L phi hphi alpha k l z
            (chart := d.chart)) zc =
          invVelocitySum (e l) (mu z) xi zc :=
        (invVelocitySum_congr_ne (e l) (mu z) xi
          (stagePointsSub inp P L phi hphi alpha k l z
            (chart := d.chart)) zc hxi).symm
      _ = 0 := hcanonXiZero
  have hstageZero : stageInvVelocitySub inp P L hr phi hphi alpha e
      l k l (z, zc) (chart := d.chart) = 0 := by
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
  let x : Yk.M := chiK.hom z
  let i0 := baseIndex inp.decay inp.realizes inp.pack hr
  let muM := fun (y : Yk.M) (gamma : Fin (inp.pack.A r)) =>
    rawWeights
      (cutRaw
        (seqAtom inp.decay inp.divisor_pos P Lphi inp.pack r k i0)
        (seqAtom inp.decay inp.divisor_pos P Lphi inp.pack r k) i0)
      y gamma
  let qstarM : Yk.M → Yl.M := fun _ => p
  let pM : Yk.M → Yl.M := fun _ => p
  let radM : Yk.M → Real := fun _ => rad
  have hseqAtom :
      seqAtom inp.decay inp.divisor_pos P Lphi inp.pack r k =
        seqAtom inp.decay inp.divisor_pos P L inp.pack r (phi k) := by
    funext gamma
    simpa only [Lphi] using
      seqAtom_subseq inp.decay inp.divisor_pos P L inp.pack r hphi k gamma
  have hmu : muM x = mu z := by
    funext gamma
    dsimp only [muM, x, mu, i0]
    rw [hseqAtom]
    simpa only [Lphi, chiK,
      NetLimitData.subseq_phi, Function.comp_apply, seqCenterD_subseq,
      NormalChartFamily.hom] using
        (stageWeightSub_eq (I := I) inp P L hr phi hphi alpha k z gamma
          (chart := d.chart)).symm
  have hptsEq : centerAverage.activeFill muM
      (stageTarget inp P Lphi r k l (chart := d.chart))
      qstarM x = points := by
    dsimp only [points]
    funext gamma
    simp only [centerAverage.activeFill]
    rw [congrFun hmu gamma]
    by_cases hi : mu z gamma = 0
    · simp only [hi, ↓reduceIte, qstarM, qstar, p]
    · simp only [hi, ↓reduceIte]
      have hdecode :=
        htgtTail k hkTarget l hlTarget alpha z hzU gamma hi
      dsimp only at hdecode
      simpa only [x, stagePoints, chiK, Lphi] using hdecode.1.symm
  have hcmM : CenterOfMassConditions (I := I) Yl.metric (muM x)
      (centerAverage.activeFill muM
        (stageTarget inp P Lphi r k l (chart := d.chart))
        qstarM x) join (pM x) (radM x) := by
    rw [hmu, hptsEq]
    simpa only [pM, radM] using hcm
  have hmap := stageCompare_eq_cm (I := I) inp P Lphi r hr hconn
    k l qstarM join pM radM x hx (chart := d.chart) hcmM
  have hcGlobal : c = centerOfMass (I := I) Yl.metric (muM x)
      (centerAverage.activeFill muM
        (stageTarget inp P Lphi r k l (chart := d.chart))
        qstarM x) join (pM x) (radM x) hcmM := by
    apply centerOfMass.unique hcmM c
    intro y
    rw [hmu, hptsEq]
    simpa only [c] using centerOfMass.min hcm y
  have hmapC :
      stageComparisonMap inp P Lphi r hr k l x
          (chart := d.chart) = c :=
    hmap.trans hcGlobal.symm
  have hchartDiagonalInverseCoordinates :
      chiL.inv
          (stageComparisonMap inp P Lphi r hr k l x
            (chart := d.chart)) =
        Phi3 l k l z := by
    rw [hmapC]
    exact hcenterRoot
  have hrootBall : Phi3 l k l z ∈ Metric.ball 0 chiL.radius := by
    rw [← hcenterRoot]
    simpa only [zc, x0, chartSel, chiL] using hsolSel.1
  have hdecode : chiL.hom zc = c := by
    have hright := chiL.restrictBall.right_inv hcTarget
    with_unfolding_all
      exact hright
  have hmapDecode :
      stageComparisonMap inp P Lphi r hr k l x
          (chart := d.chart) =
        chiL.hom (Phi3 l k l z) := by
    calc
      stageComparisonMap inp P Lphi r hr k l x
          (chart := d.chart) = c := hmapC
      _ = chiL.hom zc := hdecode.symm
      _ = chiL.hom (Phi3 l k l z) :=
        congrArg chiL.hom hcenterRoot
  have htarget :
      stageComparisonMap inp P Lphi r hr k l x
          (chart := d.chart) ∈ chiL.hom.target := by
    rw [hmapDecode]
    exact chiL.hom.map_source (chiL.ball_subset hrootBall)
  exact ⟨hchartDiagonalInverseCoordinates, hrootBall, hmapDecode, htarget⟩

end BoundedGeometryNormalChartData

theorem HasSupportedCenterMapConvergenceOn.stage_jet_of_root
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
    (e : Nat → OpenPartialHomeomorph (E × E) (E × E))
    (W : Set E) (PhiInf : E → E) (rootRho : Real)
    (Phi3 : Nat → Nat → Nat → E → E)
    (hroot : HasStageRootCube inp P L hr phi hphi C1 alpha e
      W PhiInf rootRho Phi3 (chart := chart))
    (hread : HasStageRootChartEquation inp P L hr phi hphi C0 alpha Phi3
      (chart := chart))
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
          ∀ j ≤ p, mapDerivNorm j Fkl id z ≤ eps := by
  obtain ⟨_hU, hC0, _hC1, hC01, hC1U⟩ :=
    hdata.core_on inp P L r hr chart U C0 C1 aInf Jinf Jbarinf alpha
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
    let chiK := chart (Lphi.φ k)
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    let chiL := chart (Lphi.φ l)
      (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
    fun w => chiL.inv
      (stageComparisonMap inp P Lphi r hr k l
        (chiK.hom w) (chart := chart))
  let S : Nat → E → Prop := fun k z =>
    let Yk := X.obj (Lphi.φ k)
    letI : TopologicalSpace Yk.M := Yk.topology
    letI : ChartedSpace H Yk.M := Yk.charted
    letI : IsManifold I ∞ Yk.M := Yk.smooth
    letI : T2Space Yk.M := Yk.t2
    letI : T2Space (TangentBundle I Yk.M) := Yk.t2TangentBundle
    let chiK := chart (Lphi.φ k)
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    z ∈ interior (C0 alpha) ∧
      chiK.hom z ∈ Lphi.hatSourceBall inp.decay P R k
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
    let chiK := chart (Lphi.φ k)
      (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
    let chiL := chart (Lphi.φ l)
      (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
    change z ∈ interior (C0 alpha) ∧
      chiK.hom z ∈ Lphi.hatSourceBall inp.decay P R k at hSz
    have hzU : z ∈ U alpha :=
      hC1U (interior_subset (hC01 (interior_subset hSz.1)))
    obtain ⟨hRad, _hMaps⟩ :=
      hdata.geom_on inp P L r hr chart U C0 C1 aInf Jinf Jbarinf k alpha
    have hzBall : z ∈ Metric.ball 0 chiK.radius := hRad hzU
    have hchi : ContinuousAt chiK.hom z :=
      chiK.smooth_to.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds hzBall)
    have hbigNhd : Lphi.hatSourceBall inp.decay P r k ∈
        nhds (chiK.hom z) :=
      NetLimitData.hatSource_nhds (I := I) (X := X) inp.decay P Lphi
        (n := k) (R := R) (s := r) hRr hSz.2
    have hsource : ∀ᶠ y in nhds z,
        chiK.hom y ∈ Lphi.hatSourceBall inp.decay P r k :=
      hchi.eventually hbigNhd
    have hreadKL := hreadTail k hk l hl
    change (fun w => chiL.inv
      (stageComparisonMap inp P Lphi r hr k l
        (chiK.hom w) (chart := chart))) =ᶠ[nhds z] Phi3 l k l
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
  let chiK := chart (Lphi.φ k)
    (seqCenterD inp.decay P Lphi k (alpha.1 : Nat))
  let Yl := X.obj (Lphi.φ l)
  let : TopologicalSpace Yl.M := Yl.topology
  let : ChartedSpace H Yl.M := Yl.charted
  let : IsManifold I ∞ Yl.M := Yl.smooth
  let : T2Space Yl.M := Yl.t2
  let : T2Space (TangentBundle I Yl.M) := Yl.t2TangentBundle
  let chiL := chart (Lphi.φ l)
    (seqCenterD inp.decay P Lphi l (alpha.1 : Nat))
  have hxBig : chiK.hom z ∈ Lphi.hatSourceBall inp.decay P r k :=
    mem_of_mem_nhds (NetLimitData.hatSource_nhds
      (I := I) (X := X) inp.decay P Lphi
      (n := k) (R := R) (s := r) hRr hxR)
  have hreadAt := hreadTail k hkRead l hlRead z hz hxBig
  have htarget :
      stageComparisonMap inp P Lphi r hr k l
          (chiK.hom z) (chart := chart) ∈ chiL.restrictBall.target := by
    rw [hreadAt.2.2.1]
    exact chiL.restrictBall.map_source hreadAt.2.1
  refine ⟨htarget, ?_⟩
  simpa only [Psi] using hout

theorem HasSupportedCenterMapConvergenceOn.stage_jet_tail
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
    (e : (alpha : LiveSlot L inp.pack r) →
      Nat → OpenPartialHomeomorph (E × E) (E × E))
    (W : LiveSlot L inp.pack r → Set E)
    (PhiInf : LiveSlot L inp.pack r → E → E)
    (rootRho : LiveSlot L inp.pack r → Real)
    (Phi3 : LiveSlot L inp.pack r → Nat → Nat → Nat → E → E)
    (hroot : ∀ alpha, HasStageRootCube inp P L hr phi hphi C1 alpha
      (e alpha) (W alpha) (PhiInf alpha) (rootRho alpha) (Phi3 alpha)
      (chart := chart))
    (hread : ∀ alpha,
      HasStageRootChartEquation inp P L hr phi hphi C0 alpha
        (Phi3 alpha) (chart := chart))
    (R : Real) (hRr : R < r)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    HasStageJetTail inp P L hr phi hphi C0 R p eps
      (chart := chart) := by
  classical
  dsimp only [HasStageJetTail]
  have hlocal := fun alpha : LiveSlot L inp.pack r =>
    hdata.stage_jet_of_root inp P L hr phi hphi chart U C0 C1
      aInf Jinf Jbarinf alpha (e alpha) (W alpha)
      (PhiInf alpha) (rootRho alpha) (Phi3 alpha) (hroot alpha)
      (hread alpha) R hRr p eps heps
  let := Fintype.ofFinite (LiveSlot L inp.pack r)
  choose N hN using hlocal
  refine ⟨Finset.univ.sup N, ?_⟩
  intro k hk l hl alpha z hz
  have hAlpha : N alpha ≤ Finset.univ.sup N :=
    Finset.le_sup (f := N) (Finset.mem_univ alpha)
  exact hN alpha k (hAlpha.trans hk) l (hAlpha.trans hl) z hz

namespace BoundedGeometryNormalChartData

theorem stage_jet_tail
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
    (e : (alpha : LiveSlot L inp.pack r) →
      Nat → OpenPartialHomeomorph (E × E) (E × E))
    (hdiag : ∀ alpha,
      let Lphi := L.subseq hphi
      ∀ n, IsNormalDiag (I := I) (X.obj (Lphi.φ n))
        (hcomplete.complete (Lphi.φ n)) (hconn (Lphi.φ n))
        (seqCenterD inp.decay P Lphi n (alpha.1 : Nat))
        (q alpha) (δ alpha) (e alpha n)
        (c := d.chart (Lphi.φ n)
          (seqCenterD inp.decay P Lphi n (alpha.1 : Nat))))
    (hfence : ∀ alpha,
      let Lphi := L.subseq hphi
      ∀ n, NormalDiagFence (I := I) (X.obj (Lphi.φ n))
        (seqCenterD inp.decay P Lphi n (alpha.1 : Nat))
        (q alpha) (e alpha n)
        (c := d.chart (Lphi.φ n)
          (seqCenterD inp.decay P Lphi n (alpha.1 : Nat))))
    (W : LiveSlot L inp.pack r → Set E)
    (PhiInf : LiveSlot L inp.pack r → E → E)
    (rootRho : LiveSlot L inp.pack r → Real)
    (Phi3 : LiveSlot L inp.pack r → Nat → Nat → Nat → E → E)
    (hroot : ∀ alpha, HasStageRootCube inp P L hr phi hphi C1 alpha
      (e alpha) (W alpha) (PhiInf alpha) (rootRho alpha) (Phi3 alpha)
      (chart := d.chart))
    (R : Real) (hRr : R < r)
    (p : Nat) (eps : Real) (heps : 0 < eps) :
    HasStageJetTail inp P L hr phi hphi C0 R p eps
      (chart := d.chart) := by
  apply hdata.stage_jet_tail inp P L hr phi hphi d.chart U C0 C1
    aInf Jinf Jbarinf e W PhiInf rootRho Phi3 hroot
  · intro alpha
    exact d.stage_root_tail inp aMin haMin hphys P L hstable hr
      phi hphi U C0 C1 aInf Jinf Jbarinf hdata hcomplete hconn
      q δ hqdata hbranch alpha (e alpha) (hdiag alpha) (hfence alpha)
      (W alpha) (PhiInf alpha) (rootRho alpha) (Phi3 alpha)
      (hroot alpha)
  · exact hRr
  · exact heps

theorem stage_base_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P)
    {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi) :
    HasStageBaseTail inp P L hr phi hphi (chart := d.chart) := by
  dsimp only [HasStageBaseTail]
  exact Filter.Eventually.of_forall fun k l =>
    stageCompare_base inp P (L.subseq hphi) r hr k l
      (chart := d.chart)

theorem exists_support_base
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (r : Real) (hr : 0 ≤ r)
    (hratio : 48 * aMin < d.ratio) :
    ∃ (phi : Nat → Nat) (hphi : StrictMono phi)
        (U C0 C1 : LiveSlot L inp.pack r → Set E)
        (aInf : (alpha : LiveSlot L inp.pack r) →
          Fin (inp.pack.A r) → E → Real)
        (Jinf : (alpha : LiveSlot L inp.pack r) →
          InterSlot L inp.pack r alpha → E → E)
        (Jbarinf : (alpha : LiveSlot L inp.pack r) →
          InterSlot L inp.pack r alpha → E → E),
      HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
          U C0 C1 aInf Jinf Jbarinf ∧
        HasStageBaseTail inp P L hr phi hphi
          (chart := d.chart) := by
  obtain ⟨phi, hphi, U, C0, C1, aInf, Jinf, Jbarinf, hdata⟩ :=
    d.exists_supported_center_map_convergence inp aMin hphys P L hstable hcomplete hconn
      r hr hratio
  exact ⟨phi, hphi, U, C0, C1, aInf, Jinf, Jbarinf, hdata,
    d.stage_base_tail inp P L hr phi hphi⟩

theorem exists_support_metric
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (r : Real) (hr : 0 ≤ r)
    (hratio : 48 * aMin < d.ratio) :
    ∃ (phi : Nat → Nat) (hphi : StrictMono phi)
        (V U C0 C1 : LiveSlot L inp.pack r → Set E)
        (aInf : (alpha : LiveSlot L inp.pack r) →
          Fin (inp.pack.A r) → E → Real)
        (Jinf : (alpha : LiveSlot L inp.pack r) →
          InterSlot L inp.pack r alpha → E → E)
        (Jbarinf : (alpha : LiveSlot L inp.pack r) →
          InterSlot L inp.pack r alpha → E → E)
        (gInf : LiveSlot L inp.pack r →
          E → (E →L[Real] E →L[Real] Real)),
      (∀ alpha, V alpha =
        Metric.ball 0 (d.phaseRadius (L.rInf (alpha.1 : Nat) + 1))) ∧
        (∀ n (alpha : LiveSlot L inp.pack r),
          inp.decay.dist ((L.subseq hphi).φ n)
            (seqCenterD inp.decay P (L.subseq hphi) n
              (alpha.1 : Nat))
            (X.obj ((L.subseq hphi).φ n)).basepoint <
              L.rInf (alpha.1 : Nat) + 1) ∧
        HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
          U C0 C1 aInf Jinf Jbarinf ∧
        HasStageMetricOn inp P L phi hphi d.chart V C1 gInf ∧
        HasStageBaseTail inp P L hr phi hphi
          (chart := d.chart) := by
  classical
  obtain ⟨phi0, hphi0, U, C0, C1, aInf, Jinf, Jbarinf,
      hdata0, hbase0⟩ :=
    d.exists_support_base inp aMin hphys P L hstable hcomplete hconn
      r hr hratio
  let L0 := L.subseq hphi0
  obtain ⟨psi, gInf, hpsi, hcenter, hmetric⟩ :=
    d.exists_stage_metric inp P L0 r
  let phi := phi0 ∘ psi
  have hphi : StrictMono phi := hphi0.comp hpsi
  let V : LiveSlot L inp.pack r → Set E := fun alpha =>
    Metric.ball 0 (d.phaseRadius (L.rInf (alpha.1 : Nat) + 1))
  have hdata : HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
      U C0 C1 aInf Jinf Jbarinf :=
    hdata0.subseq inp P L r hr hphi0 d.chart
      U C0 C1 aInf Jinf Jbarinf hpsi
  have hbase : HasStageBaseTail inp P L hr phi hphi
      (chart := d.chart) :=
    hbase0.subseq inp P L hr hphi0
      (chart := d.chart) (hψ := hpsi)
  have hcenter' : ∀ n (alpha : LiveSlot L inp.pack r),
      inp.decay.dist ((L.subseq hphi).φ n)
        (seqCenterD inp.decay P (L.subseq hphi) n (alpha.1 : Nat))
        (X.obj ((L.subseq hphi).φ n)).basepoint <
          L.rInf (alpha.1 : Nat) + 1 := by
    intro n alpha
    with_unfolding_all
      exact hcenter n alpha
  have hU8 : ∀ alpha : LiveSlot L inp.pack r,
      U alpha ⊆ Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat)) := by
    have hcopy := hdata
    dsimp only [HasSupportedCenterMapConvergenceOn] at hcopy
    exact hcopy.2.1
  have hstageMetric :
      HasStageMetricOn inp P L phi hphi d.chart V C1 gInf := by
    intro alpha
    obtain ⟨hgInf, hconv, hequiv⟩ := hmetric alpha
    have hC1U : C1 alpha ⊆ U alpha :=
      (hdata.core_on inp P L r hr d.chart U C0 C1
        aInf Jinf Jbarinf alpha).2.2.2.2
    let Ralpha := L.rInf (alpha.1 : Nat) + 1
    have hhalf := lamInf_lt_halfMin inp.decay inp.divisor_pos hphys P L
      (alpha.1 : Nat)
    have hmu : 0 < inp.decay.mu Ralpha := inp.decay.mu_pos Ralpha
    have hprod :
        48 * aMin * inp.decay.mu Ralpha <
          d.ratio * inp.decay.mu Ralpha :=
      mul_lt_mul_of_pos_right hratio hmu
    have hlam : 0 < L.lamInf (alpha.1 : Nat) :=
      inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))
    have height :
        8 * L.lamInf (alpha.1 : Nat) <
          aMin * inp.decay.mu Ralpha := by
      dsimp only [Ralpha] at hhalf ⊢
      nlinarith
    have hfour :
        4 * (aMin * inp.decay.mu Ralpha) <
          d.ratio * inp.decay.mu Ralpha := by
      nlinarith [hprod, height, hlam]
    have hsmall :
        8 * L.lamInf (alpha.1 : Nat) < d.phaseRadius Ralpha := by
      dsimp only [BoundedGeometryNormalChartData.phaseRadius]
      nlinarith [height, hfour]
    have hC1V : C1 alpha ⊆ V alpha :=
      hC1U.trans <| (hU8 alpha).trans <|
        Metric.ball_subset_ball hsmall.le
    refine ⟨hC1V, ?_, ?_, ?_⟩
    · with_unfolding_all
        exact hgInf
    · with_unfolding_all
        exact hconv
    · with_unfolding_all
        exact hequiv
  exact ⟨phi, hphi, V, U, C0, C1, aInf, Jinf, Jbarinf, gInf,
    fun _alpha => rfl, hcenter', hdata, hstageMetric, hbase⟩

theorem stage_jet_convergence_of_supported_center_maps_and_metrics
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (aMin : Real) (haMin : 0 < aMin)
    (hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
    (hratio : 48 * aMin < d.ratio)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    {r : Real} (hr : 0 ≤ r)
    (phi : Nat → Nat) (hphi : StrictMono phi)
    (V U C0 C1 : LiveSlot L inp.pack r → Set E)
    (aInf : (alpha : LiveSlot L inp.pack r) →
      Fin (inp.pack.A r) → E → Real)
    (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
      InterSlot L inp.pack r alpha → E → E)
    (gInf : LiveSlot L inp.pack r →
      E → (E →L[Real] E →L[Real] Real))
    (hV : ∀ alpha, V alpha =
      Metric.ball 0 (d.phaseRadius (L.rInf (alpha.1 : Nat) + 1)))
    (hdata : HasSupportedCenterMapConvergenceOn (I := I) inp P L r hr phi hphi d.chart
      U C0 C1 aInf Jinf Jbarinf)
    (hmetric : HasStageMetricOn inp P L phi hphi d.chart V C1 gInf)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (hbase : HasStageBaseTail inp P L hr phi hphi
      (chart := d.chart))
    (hcenter : ∀ n (alpha : LiveSlot L inp.pack r),
      inp.decay.dist ((L.subseq hphi).φ n)
        (seqCenterD inp.decay P (L.subseq hphi) n (alpha.1 : Nat))
        (X.obj ((L.subseq hphi).φ n)).basepoint ≤
          L.rInf (alpha.1 : Nat) + 1)
    (q : LiveSlot L inp.pack r → NNReal)
    (hqdata : ∀ gamma : LiveSlot L inp.pack r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
      0 < q gamma ∧ 0 < rho ∧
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
    HasStageJetConvergenceOn (I := I) inp P L hr phi hphi d.chart
      V U C0 C1 aInf Jinf Jbarinf gInf := by
  classical
  obtain ⟨deltaStage, _deltaInf, e, _eInf, hpair, hstage⟩ :=
    d.exists_stage_pair inp P L phi hphi hcomplete hconn
      V C1 gInf hV hcenter hmetric q (fun alpha => by
        rcases hqdata alpha with
          ⟨hq, _hrho, _hrhoq, hqWide, hqAcc, herr, hinvErr⟩
        exact ⟨hq, hqWide, hqAcc, herr, hinvErr⟩)
  have hdiag : ∀ alpha,
      let Lphi := L.subseq hphi
      ∀ n, IsNormalDiag (I := I) (X.obj (Lphi.φ n))
        (hcomplete.complete (Lphi.φ n)) (hconn (Lphi.φ n))
        (seqCenterD inp.decay P Lphi n (alpha.1 : Nat))
        (q alpha) (deltaStage alpha) (e alpha n)
        (c := d.chart (Lphi.φ n)
          (seqCenterD inp.decay P Lphi n (alpha.1 : Nat))) := by
    intro alpha
    let Lphi := L.subseq hphi
    let index : Nat → Nat := fun n => Lphi.φ n
    let Xphi : PointedRiemannianSeq.{u, uE, uH} (I := I) :=
      X.subseq index
    let dphi : BoundedGeometryNormalChartData (I := I) Xphi
        (inp.decay.subseq index) := d.subseq index
    let c : LiveSlot L inp.pack r → ∀ n : Nat, (Xphi.obj n).M :=
      fun beta n =>
        seqCenterD inp.decay P Lphi n (beta.1 : Nat)
    simpa only [Lphi, index, Xphi, dphi, c,
      PointedRiemannianSeq.subseq, BoundedGeometryNormalChartData.subseq] using
      (hpair alpha).2.2.2.2.2.1
  have hfence : ∀ alpha,
      let Lphi := L.subseq hphi
      ∀ n, NormalDiagFence (I := I) (X.obj (Lphi.φ n))
        (seqCenterD inp.decay P Lphi n (alpha.1 : Nat))
        (q alpha) (e alpha n)
        (c := d.chart (Lphi.φ n)
          (seqCenterD inp.decay P Lphi n (alpha.1 : Nat))) := by
    intro alpha
    let Lphi := L.subseq hphi
    let index : Nat → Nat := fun n => Lphi.φ n
    let Xphi : PointedRiemannianSeq.{u, uE, uH} (I := I) :=
      X.subseq index
    let dphi : BoundedGeometryNormalChartData (I := I) Xphi
        (inp.decay.subseq index) := d.subseq index
    let c : LiveSlot L inp.pack r → ∀ n : Nat, (Xphi.obj n).M :=
      fun beta n =>
        seqCenterD inp.decay P Lphi n (beta.1 : Nat)
    dsimp only
    intro stage
    simpa only [Lphi, index, Xphi, dphi, c,
      PointedRiemannianSeq.subseq, BoundedGeometryNormalChartData.subseq] using
      (hstage alpha stage).1
  have hinv : ∀ alpha,
      let Lphi := L.subseq hphi
      ∀ n, ApproximatesLinearOn
        ((e alpha n).symm : E × E → E × E)
        ((PhaseFlow.freeDiagCLE (E := E)).symm :
          (E × E) →L[Real] (E × E))
        (e alpha n).target
        (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
            (E × E) →L[Real] (E × E))‖₊ *
          (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
              (E × E) →L[Real] (E × E))‖₊⁻¹ -
            PhaseFlow.phaseErr (d.phaseK (2 * q alpha)))⁻¹ *
          PhaseFlow.phaseErr (d.phaseK (2 * q alpha))) := by
    intro alpha
    let Lphi := L.subseq hphi
    let index : Nat → Nat := fun n => Lphi.φ n
    let Xphi : PointedRiemannianSeq.{u, uE, uH} (I := I) :=
      X.subseq index
    let dphi : BoundedGeometryNormalChartData (I := I) Xphi
        (inp.decay.subseq index) := d.subseq index
    let c : LiveSlot L inp.pack r → ∀ n : Nat, (Xphi.obj n).M :=
      fun beta n =>
        seqCenterD inp.decay P Lphi n (beta.1 : Nat)
    dsimp only
    intro stage
    simpa only [Lphi, index, Xphi, dphi, c,
      PointedRiemannianSeq.subseq, BoundedGeometryNormalChartData.subseq] using
      (hstage alpha stage).2
  have hqdata' : ∀ gamma : LiveSlot L inp.pack r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
      0 < q gamma ∧ 0 < deltaStage gamma ∧ 0 < rho ∧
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
            PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) < 1 / 24 := by
    intro gamma
    rcases hqdata gamma with
      ⟨hq, hrho, hrhoq, hqWide, hqAcc, herr, hinvErr⟩
    exact ⟨hq, (hpair gamma).2.2.2.1, hrho, hrhoq,
      hqWide, hqAcc, herr, hinvErr⟩
  have hbranch : ∀ᶠ n in Filter.atTop,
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
        letI : T2Space (TangentBundle I
            (X.obj ((L.subseq hphi).φ n)).M) :=
          (X.obj ((L.subseq hphi).φ n)).t2TangentBundle
        ∃ e0 : OpenPartialHomeomorph (E × E) (E × E),
          IsNormalDiag (I := I) (X.obj ((L.subseq hphi).φ n))
              (hcomplete.complete ((L.subseq hphi).φ n))
              (hconn ((L.subseq hphi).φ n))
              x0 (q gamma) (deltaStage gamma) e0
              (c := d.chart ((L.subseq hphi).φ n) x0) ∧
            NormalDiagFence (I := I) (X.obj ((L.subseq hphi).φ n))
              x0 (q gamma) e0
              (c := d.chart ((L.subseq hphi).φ n) x0) ∧
            ApproximatesLinearOn
              (e0.symm : E × E → E × E)
              ((PhaseFlow.freeDiagCLE (E := E)).symm :
                (E × E) →L[Real] (E × E))
              e0.target
              (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                  (E × E) →L[Real] (E × E))‖₊ *
                (‖((PhaseFlow.freeDiagCLE (E := E)).symm :
                    (E × E) →L[Real] (E × E))‖₊⁻¹ -
                  PhaseFlow.phaseErr (d.phaseK (2 * q gamma)))⁻¹ *
                PhaseFlow.phaseErr (d.phaseK (2 * q gamma))) ∧
            rho ≤ (d.chart ((L.subseq hphi).φ n) x0).radius / 4 := by
    apply Filter.Eventually.of_forall
    intro n gamma
    let Lphi := L.subseq hphi
    let Rgamma := L.rInf (gamma.1 : Nat) + 1
    let rho := aMin * inp.decay.mu Rgamma
    let x0 := seqCenterD inp.decay P Lphi n (gamma.1 : Nat)
    let : TopologicalSpace (X.obj (Lphi.φ n)).M :=
      (X.obj (Lphi.φ n)).topology
    let : ChartedSpace H (X.obj (Lphi.φ n)).M :=
      (X.obj (Lphi.φ n)).charted
    let : IsManifold I ∞ (X.obj (Lphi.φ n)).M :=
      (X.obj (Lphi.φ n)).smooth
    let : T2Space (TangentBundle I (X.obj (Lphi.φ n)).M) :=
      (X.obj (Lphi.φ n)).t2TangentBundle
    have hfour : 4 * aMin < d.ratio := by nlinarith [hratio]
    have hmu : 0 < inp.decay.mu Rgamma := inp.decay.mu_pos Rgamma
    have hrhoPhase : rho < d.phaseRadius Rgamma := by
      have hmul := mul_lt_mul_of_pos_right hfour hmu
      dsimp only [rho, BoundedGeometryNormalChartData.phaseRadius]
      nlinarith
    have hphaseChart :
        d.phaseRadius Rgamma ≤
          (d.chart (Lphi.φ n) x0).radius / 4 := by
      rw [BoundedGeometryNormalChartData.phaseRadius, d.radius_eq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (inp.decay.mu_antitone (hcenter n gamma)) d.ratio_pos.le)
        (by norm_num)
    exact ⟨e gamma n, hdiag gamma n, hfence gamma n, hinv gamma n,
      hrhoPhase.le.trans hphaseChart⟩
  have hU8 : ∀ alpha : LiveSlot L inp.pack r,
      U alpha ⊆ Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat)) := by
    have hcopy := hdata
    dsimp only [HasSupportedCenterMapConvergenceOn] at hcopy
    exact hcopy.2.1
  have hC1q : ∀ alpha : LiveSlot L inp.pack r,
      C1 alpha ⊆ Metric.ball 0 ((q alpha : Real) / 2) := by
    intro alpha
    have hC1U : C1 alpha ⊆ U alpha :=
      (hdata.core_on inp P L r hr d.chart U C0 C1
        aInf Jinf Jbarinf alpha).2.2.2.2
    have hlam := lamInf_lt_halfMin inp.decay inp.divisor_pos hphys P L
      (alpha.1 : Nat)
    rcases hqdata alpha with
      ⟨_hq, _hrho, hrhoq, _hqWide, _hqAcc, _herr, _hinvErr⟩
    have hsmall :
        8 * L.lamInf (alpha.1 : Nat) < (q alpha : Real) / 2 := by
      nlinarith
    exact hC1U.trans <| (hU8 alpha).trans <|
      Metric.ball_subset_ball hsmall.le
  have hcube : ∀ alpha : LiveSlot L inp.pack r,
      ∃ (W : Set E) (PhiInf : E → E) (rootRho : Real)
          (Phi3 : Nat → Nat → Nat → E → E),
        HasStageRootCube inp P L hr phi hphi C1 alpha (e alpha)
          W PhiInf rootRho Phi3 (chart := d.chart) := by
    intro alpha
    exact hdata.exists_stage_cube inp P L hr phi hphi d.chart
      U C0 C1 aInf Jinf Jbarinf alpha (hpair alpha) (hC1q alpha)
  choose W PhiInf rootRho Phi3 hroot using hcube
  have hjets : ∀ R, R < r → ∀ p eps, 0 < eps →
      HasStageJetTail inp P L hr phi hphi C0 R p eps
        (chart := d.chart) := by
    intro R hR p eps heps
    exact d.stage_jet_tail inp aMin haMin hphys P L hstable hr
      phi hphi U C0 C1 aInf Jinf Jbarinf hdata hcomplete hconn
      q deltaStage hqdata' hbranch e hdiag hfence
      W PhiInf rootRho Phi3 hroot R hR p eps heps
  exact ⟨hdata, hmetric, hjets, hbase⟩

private noncomputable def baseScale
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hre : hd.RealizesDistance)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) : Real :=
  Classical.choose (d.exists_center_of_mass_scale hre hcomplete hconn)

noncomputable def stageScale
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hre : hd.RealizesDistance)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) : Real :=
  min (baseScale d hre hcomplete hconn) (d.ratio / 96)

omit [CompleteSpace E] in
theorem stageScale_pos
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hre : hd.RealizesDistance)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    0 < d.stageScale hre hcomplete hconn := by
  apply lt_min
  · exact (Classical.choose_spec
      (d.exists_center_of_mass_scale hre hcomplete hconn)).1
  · exact div_pos d.ratio_pos (by norm_num)

omit [CompleteSpace E] in
theorem stageScale_ratio
    {hd : InjectivityRadiusDecay (I := I) X}
    (d : BoundedGeometryNormalChartData (I := I) X hd)
    (hre : hd.RealizesDistance)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    48 * d.stageScale hre hcomplete hconn < d.ratio := by
  have hle :
      d.stageScale hre hcomplete hconn ≤ d.ratio / 96 := by
    exact min_le_right _ _
  calc
    48 * d.stageScale hre hcomplete hconn ≤ 48 * (d.ratio / 96) :=
      mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = d.ratio / 2 := by ring
    _ < d.ratio := half_lt_self d.ratio_pos

theorem exists_stage_jet_convergence
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (hphys : 8 * Real.exp inp.decay.C <
      d.stageScale inp.realizes hcomplete hconn * inp.D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P)
    (hstable : ∀ a b : Nat,
      (∀ᶠ k in Filter.atTop,
        BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
      (∀ᶠ k in Filter.atTop,
        ¬ BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
    (r : Real) (hr : 0 ≤ r) :
    ∃ (phi : Nat → Nat) (hphi : StrictMono phi)
        (V U C0 C1 : LiveSlot L inp.pack r → Set E)
        (aInf : (alpha : LiveSlot L inp.pack r) →
          Fin (inp.pack.A r) → E → Real)
        (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
          InterSlot L inp.pack r alpha → E → E)
        (gInf : LiveSlot L inp.pack r →
          E → (E →L[Real] E →L[Real] Real)),
      HasStageJetConvergenceOn (I := I) inp P L hr phi hphi d.chart
        V U C0 C1 aInf Jinf Jbarinf gInf := by
  classical
  let aBase := baseScale d inp.realizes hcomplete hconn
  have hscaleRaw := Classical.choose_spec
    (d.exists_center_of_mass_scale inp.realizes hcomplete hconn)
  have haBase : 0 < aBase := by
    simpa only [aBase, baseScale] using hscaleRaw.1
  let aMin := d.stageScale inp.realizes hcomplete hconn
  have haMin : 0 < aMin := d.stageScale_pos inp.realizes hcomplete hconn
  have haMinBase : aMin ≤ aBase := by
    dsimp only [aMin, stageScale]
    exact min_le_left _ _
  have hratio : 48 * aMin < d.ratio :=
    d.stageScale_ratio inp.realizes hcomplete hconn
  obtain ⟨q, _delta, hqraw, _hbranch⟩ :=
    hscaleRaw.2 P L inp.pack r
  have hqdata : ∀ gamma : LiveSlot L inp.pack r,
      let Rgamma := L.rInf (gamma.1 : Nat) + 1
      let rho := aMin * inp.decay.mu Rgamma
      0 < q gamma ∧ 0 < rho ∧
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
            PhaseFlow.phaseErr (d.phaseK (2 * q gamma)) < 1 / 24 := by
    intro gamma
    have hraw := hqraw gamma
    dsimp only at hraw ⊢
    rcases hraw with
      ⟨hq, _hdelta, _hrho, hqMin, hqWide, hqAcc, herr, hinvErr⟩
    have hmu : 0 < inp.decay.mu (L.rInf (gamma.1 : Nat) + 1) :=
      inp.decay.mu_pos _
    have hrho : 0 <
        aMin * inp.decay.mu (L.rInf (gamma.1 : Nat) + 1) :=
      mul_pos haMin hmu
    have hscaleLe :
        aMin * inp.decay.mu (L.rInf (gamma.1 : Nat) + 1) ≤
          aBase * inp.decay.mu (L.rInf (gamma.1 : Nat) + 1) :=
      mul_le_mul_of_nonneg_right haMinBase hmu.le
    refine ⟨hq, hrho, ?_, hqWide, hqAcc, herr, hinvErr⟩
    exact (mul_le_mul_of_nonneg_left hscaleLe (by norm_num)).trans_lt hqMin
  obtain ⟨phi, hphi, V, U, C0, C1, aInf, Jinf, Jbarinf, gInf,
      hV, hcenter, hdata, hmetric, hbase⟩ :=
    d.exists_support_metric inp aMin hphys P L hstable hcomplete hconn
      r hr hratio
  refine ⟨phi, hphi, V, U, C0, C1, aInf, Jinf, Jbarinf, gInf, ?_⟩
  exact d.stage_jet_convergence_of_supported_center_maps_and_metrics inp aMin haMin hphys hratio P L hstable hr
    phi hphi V U C0 C1 aInf Jinf Jbarinf gInf hV hdata hmetric
    hcomplete hconn hbase (fun n alpha => (hcenter n alpha).le) q hqdata

theorem exists_scale_with_stage_jet_convergence
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    ∃ aMin : Real, 0 < aMin ∧ 48 * aMin < d.ratio ∧
      ∀ (_hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
        (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
        (L : NetLimitData inp.decay inp.D P)
        (_hstable : ∀ a b : Nat,
          (∀ᶠ k in Filter.atTop,
            BInter inp.decay inp.D P L.lamInf a b (L.φ k)) ∨
          (∀ᶠ k in Filter.atTop,
            ¬ BInter inp.decay inp.D P L.lamInf a b (L.φ k)))
        (r : Real) (hr : 0 ≤ r),
        ∃ (phi : Nat → Nat) (hphi : StrictMono phi)
            (V U C0 C1 : LiveSlot L inp.pack r → Set E)
            (aInf : (alpha : LiveSlot L inp.pack r) →
              Fin (inp.pack.A r) → E → Real)
            (Jinf Jbarinf : (alpha : LiveSlot L inp.pack r) →
              InterSlot L inp.pack r alpha → E → E)
            (gInf : LiveSlot L inp.pack r →
              E → (E →L[Real] E →L[Real] Real)),
          HasStageJetConvergenceOn (I := I) inp P L hr phi hphi d.chart
            V U C0 C1 aInf Jinf Jbarinf gInf := by
  refine ⟨d.stageScale inp.realizes hcomplete hconn,
    d.stageScale_pos inp.realizes hcomplete hconn,
    d.stageScale_ratio inp.realizes hcomplete hconn, ?_⟩
  intro hphys P L hstable r hr
  exact d.exists_stage_jet_convergence inp hcomplete hconn hphys P L hstable r hr

theorem stage_diag
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M)
    (hphys : 8 * Real.exp inp.decay.C <
      d.stageScale inp.realizes hcomplete hconn * inp.D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (hstable : IsStableNet inp P L0) :
    ∃ (hseed : HasStageSeedOn inp P L0 d.chart)
        (psi : Nat → Nat) (_hpsi : StrictMono psi),
      ∀ q : Nat,
        HasRadiusTailOn inp P L0 d.chart hseed psi q := by
  have hseed : HasStageSeedOn inp P L0 d.chart := by
    refine ⟨hstable, ?_⟩
    intro L hstableL r hr
    exact d.exists_stage_jet_convergence inp hcomplete hconn hphys P L hstableL r hr
  obtain ⟨psi, hpsi, htail⟩ :=
    hseed.exists_radius_diag inp P L0 d.chart
  exact ⟨hseed, psi, hpsi, htail⟩

theorem exists_stage_diag
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k,
      letI : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    ∃ aMin : Real, 0 < aMin ∧ 48 * aMin < d.ratio ∧
      ∀ (_hphys : 8 * Real.exp inp.decay.C < aMin * inp.D)
        (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
        (L0 : NetLimitData inp.decay inp.D P)
        (_hstable : IsStableNet inp P L0),
        ∃ (hseed : HasStageSeedOn inp P L0 d.chart)
            (psi : Nat → Nat) (_hpsi : StrictMono psi),
          ∀ q : Nat,
            HasRadiusTailOn inp P L0 d.chart hseed psi q := by
  refine ⟨d.stageScale inp.realizes hcomplete hconn,
    d.stageScale_pos inp.realizes hcomplete hconn,
    d.stageScale_ratio inp.realizes hcomplete hconn, ?_⟩
  intro hphys P L0 hstable
  exact d.stage_diag inp hcomplete hconn hphys P L0 hstable

end BoundedGeometryNormalChartData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageComparison/HigherRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageConstruction/RadiusTail.lean ======
section


open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set Filter Topology Bundle Manifold
open scoped ContDiff Manifold Topology

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

noncomputable def stageMapCast
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (hs : 0 ≤ s)
    (k l K L' : Nat) (hk : L.φ k = K) (hl : L.φ l = L')
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X) :
    (X.obj K).M → (X.obj L').M := by
  subst K
  subst L'
  exact stageComparisonMap inp P L s hs k l (chart := chart)

private theorem cast_geom
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (hs : 0 ≤ s)
    (k l K L' : Nat) (hk : L.φ k = K) (hl : L.φ l = L') (R : Real)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X)
    (hgeom :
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
      letI : MetricSpace Yk.M := (P (L.φ k)).ms
      letI : MetricSpace Yl.M := (P (L.φ l)).ms
      IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞)
          (stageComparisonMap inp P L s hs k l (chart := chart))
          (Metric.closedBall Yk.basepoint R) ∧
        Set.InjOn
          (stageComparisonMap inp P L s hs k l (chart := chart))
          (Metric.closedBall Yk.basepoint R) ∧
        stageComparisonMap inp P L s hs k l
            Yk.basepoint (chart := chart) =
          Yl.basepoint) :
    let YK := X.obj K
    let YL := X.obj L'
    letI : TopologicalSpace YK.M := YK.topology
    letI : ChartedSpace H YK.M := YK.charted
    letI : IsManifold I ∞ YK.M := YK.smooth
    letI : T2Space YK.M := YK.t2
    letI : T2Space (TangentBundle I YK.M) := YK.t2TangentBundle
    letI : TopologicalSpace YL.M := YL.topology
    letI : ChartedSpace H YL.M := YL.charted
    letI : IsManifold I ∞ YL.M := YL.smooth
    letI : T2Space YL.M := YL.t2
    letI : T2Space (TangentBundle I YL.M) := YL.t2TangentBundle
    letI : MetricSpace YK.M := (P K).ms
    letI : MetricSpace YL.M := (P L').ms
    IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞)
        (stageMapCast inp P L s hs k l K L' hk hl
          (chart := chart))
        (Metric.closedBall YK.basepoint R) ∧
      Set.InjOn
        (stageMapCast inp P L s hs k l K L' hk hl
          (chart := chart))
        (Metric.closedBall YK.basepoint R) ∧
      stageMapCast inp P L s hs k l K L' hk hl
          (chart := chart) YK.basepoint =
        YL.basepoint := by
  subst K
  subst L'
  simpa only [stageMapCast] using hgeom

private theorem cast_local
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (hs : 0 ≤ s)
    (k l K L' : Nat) (hk : L.φ k = K) (hl : L.φ l = L') (R : Real)
    (chart : NormalChartFamily (I := I) X)
    (hgeom :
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
      letI : MetricSpace Yk.M := (P (L.φ k)).ms
      letI : MetricSpace Yl.M := (P (L.φ l)).ms
      IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞)
          (stageComparisonMap inp P L s hs k l (chart := chart))
          (Metric.closedBall Yk.basepoint R) ∧
        stageComparisonMap inp P L s hs k l
            Yk.basepoint (chart := chart) =
          Yl.basepoint) :
    let YK := X.obj K
    let YL := X.obj L'
    letI : TopologicalSpace YK.M := YK.topology
    letI : ChartedSpace H YK.M := YK.charted
    letI : IsManifold I ∞ YK.M := YK.smooth
    letI : T2Space YK.M := YK.t2
    letI : T2Space (TangentBundle I YK.M) := YK.t2TangentBundle
    letI : TopologicalSpace YL.M := YL.topology
    letI : ChartedSpace H YL.M := YL.charted
    letI : IsManifold I ∞ YL.M := YL.smooth
    letI : T2Space YL.M := YL.t2
    letI : T2Space (TangentBundle I YL.M) := YL.t2TangentBundle
    letI : MetricSpace YK.M := (P K).ms
    letI : MetricSpace YL.M := (P L').ms
    IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞)
        (stageMapCast inp P L s hs k l K L' hk hl
          (chart := chart))
        (Metric.closedBall YK.basepoint R) ∧
      stageMapCast inp P L s hs k l K L' hk hl
          (chart := chart) YK.basepoint =
        YL.basepoint := by
  subst K
  subst L'
  simpa only [stageMapCast] using hgeom

theorem HasRadiusTailOn.local_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (chart : NormalChartFamily (I := I) X)
    (hseed : HasStageSeedOn inp P L0 chart)
    (psi : Nat → Nat) (q : Nat)
    (htail : HasRadiusTailOn inp P L0 chart hseed psi q)
    (R : Real) (hRq : R < (q : Real)) :
    let S := stageSubsequenceOn inp P L0 chart hseed q
    let d := radiusConvergenceSelectionOn inp P L0 chart hseed q
    ∃ (rho : Nat → Nat) (hrho : StrictMono rho)
        (hindex : ∀ n,
          (((L0.subseq S.sigma_strict).subseq
            (d.phi_strict.comp hrho)).φ n) = psi (q + n)),
      HasStageJetConvergenceOn inp P (L0.subseq S.sigma_strict)
          (Nat.cast_nonneg q) (d.phi ∘ rho) (d.phi_strict.comp hrho)
          chart d.V d.U d.C0 d.C1 d.aInf d.Jinf d.Jbarinf d.gInf ∧
        ∃ (N : Nat) (hNq : q ≤ N), ∀ (k : Nat) (hk : N ≤ k)
          (l : Nat) (hl : N ≤ l),
        let Xpsi := X.subseq psi
        let Ppsi : ∀ n : Nat, ProperMetricOn (I := I) (Xpsi.obj n) :=
          fun n => P (psi n)
        let Yk := Xpsi.obj k
        let Yl := Xpsi.obj l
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
        letI : MetricSpace Yk.M := (Ppsi k).ms
        letI : MetricSpace Yl.M := (Ppsi l).ms
        let Lq := (L0.subseq S.sigma_strict).subseq
          (d.phi_strict.comp hrho)
        let hkq : q ≤ k := hNq.trans hk
        let hlq : q ≤ l := hNq.trans hl
        let hki : Lq.φ (k - q) = psi k :=
          (hindex (k - q)).trans
            (congrArg psi (Nat.add_sub_of_le hkq))
        let hli : Lq.φ (l - q) = psi l :=
          (hindex (l - q)).trans
            (congrArg psi (Nat.add_sub_of_le hlq))
        let F : Yk.M → Yl.M :=
          stageMapCast inp P Lq q (Nat.cast_nonneg q)
            (k - q) (l - q) (psi k) (psi l) hki hli
            (chart := chart)
        IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞) F
            (Metric.closedBall Yk.basepoint R) ∧
          F Yk.basepoint = Yl.basepoint := by
  classical
  dsimp only
  obtain ⟨rho, hrho, hindex, hstage⟩ := htail
  let S := stageSubsequenceOn inp P L0 chart hseed q
  let d := radiusConvergenceSelectionOn inp P L0 chart hseed q
  let Lbase := L0.subseq S.sigma_strict
  let Lq := Lbase.subseq (d.phi_strict.comp hrho)
  obtain ⟨Nloc, hloc⟩ := hstage.hloc_tail inp P Lbase
    (Nat.cast_nonneg q) (d.phi ∘ rho) (d.phi_strict.comp hrho)
      chart d.V d.U d.C0 d.C1 d.aInf d.Jinf d.Jbarinf d.gInf R hRq
  rcases hstage with ⟨hdata, hmetric, hjets, hbase⟩
  dsimp only [HasStageBaseTail] at hbase
  obtain ⟨Nbase, hbase⟩ := eventually_atTop.mp hbase
  let Nt := max Nloc Nbase
  refine ⟨rho, hrho, hindex, ?_, q + Nt, Nat.le_add_right q Nt, ?_⟩
  · exact ⟨hdata, hmetric, hjets, by
      dsimp only [HasStageBaseTail]
      exact eventually_atTop.mpr ⟨Nbase, hbase⟩⟩
  intro k hk l hl
  have hkq : q ≤ k := (Nat.le_add_right q Nt).trans hk
  have hlq : q ≤ l := (Nat.le_add_right q Nt).trans hl
  have hkNt : Nt ≤ k - q := by omega
  have hlNt : Nt ≤ l - q := by omega
  have hkLocal : Nloc ≤ k - q := (le_max_left _ _).trans hkNt
  have hlLocal : Nloc ≤ l - q := (le_max_left _ _).trans hlNt
  have hkBase : Nbase ≤ k - q :=
    (le_max_right _ _).trans hkNt
  have hki : Lq.φ (k - q) = psi k := by
    exact (hindex (k - q)).trans (congrArg psi (Nat.add_sub_of_le hkq))
  have hli : Lq.φ (l - q) = psi l := by
    exact (hindex (l - q)).trans (congrArg psi (Nat.add_sub_of_le hlq))
  have hloc0 := hloc (k - q) hkLocal (l - q) hlLocal
  have hbase0 := hbase (k - q) hkBase (l - q)
  apply cast_local inp P Lq q (Nat.cast_nonneg q)
    (k - q) (l - q) (psi k) (psi l) hki hli R chart
  dsimp only
  exact ⟨by
    simpa only [Lq, Lbase, NetLimitData.hatSourceBall] using hloc0,
    by simpa only [Lq, Lbase] using hbase0⟩

theorem HasRadiusTailOn.geom_tail
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (hcomplete : ∀ j, MetricComplete (I := I) (X.obj j))
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (hseed : HasStageSeedOn inp P L0 d.chart)
    (psi : Nat → Nat) (q : Nat)
    (htail : HasRadiusTailOn inp P L0 d.chart hseed psi q)
    (R0 R1 : Real)
    (hroom : R0 + (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 < R1)
    (hR1q : R1 < (q : Real)) :
    let S := stageSubsequenceOn inp P L0 d.chart hseed q
    let a := radiusConvergenceSelectionOn inp P L0 d.chart hseed q
    ∃ (rho : Nat → Nat) (hrho : StrictMono rho)
        (hindex : ∀ n,
          (((L0.subseq S.sigma_strict).subseq
            (a.phi_strict.comp hrho)).φ n) = psi (q + n)),
      HasStageJetConvergenceOn inp P (L0.subseq S.sigma_strict)
          (Nat.cast_nonneg q) (a.phi ∘ rho) (a.phi_strict.comp hrho)
          d.chart a.V a.U a.C0 a.C1 a.aInf a.Jinf a.Jbarinf a.gInf ∧
        ∃ (N : Nat) (hNq : q ≤ N), ∀ (k : Nat) (hk : N ≤ k)
          (l : Nat) (hl : N ≤ l),
        let Xpsi := X.subseq psi
        let Ppsi : ∀ n : Nat, ProperMetricOn (I := I) (Xpsi.obj n) :=
          fun n => P (psi n)
        let Yk := Xpsi.obj k
        let Yl := Xpsi.obj l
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
        letI : MetricSpace Yk.M := (Ppsi k).ms
        letI : MetricSpace Yl.M := (Ppsi l).ms
        let Lq := (L0.subseq S.sigma_strict).subseq
          (a.phi_strict.comp hrho)
        let hkq : q ≤ k := hNq.trans hk
        let hlq : q ≤ l := hNq.trans hl
        let hki : Lq.φ (k - q) = psi k :=
          (hindex (k - q)).trans
            (congrArg psi (Nat.add_sub_of_le hkq))
        let hli : Lq.φ (l - q) = psi l :=
          (hindex (l - q)).trans
            (congrArg psi (Nat.add_sub_of_le hlq))
        let F : Yk.M → Yl.M :=
          stageMapCast inp P Lq q (Nat.cast_nonneg q)
            (k - q) (l - q) (psi k) (psi l) hki hli
            (chart := d.chart)
        IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞) F
            (Metric.closedBall Yk.basepoint R0) ∧
          Set.InjOn F (Metric.closedBall Yk.basepoint R0) ∧
          F Yk.basepoint = Yl.basepoint := by
  classical
  dsimp only
  obtain ⟨rho, hrho, hindex, hstage⟩ := htail
  let S := stageSubsequenceOn inp P L0 d.chart hseed q
  let a := radiusConvergenceSelectionOn inp P L0 d.chart hseed q
  let Lbase := L0.subseq S.sigma_strict
  let Lq := Lbase.subseq (a.phi_strict.comp hrho)
  have hR0q : R0 < (q : Real) := by
    have hlam : 0 ≤ inp.decay.lambda inp.D 0 :=
      (inp.decay.lambda_pos inp.divisor_pos 0).le
    have hcoef : 0 ≤
        (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 := by
      positivity
    linarith
  obtain ⟨Nloc, hloc⟩ := hstage.hloc_tail inp P Lbase
    (Nat.cast_nonneg q) (a.phi ∘ rho) (a.phi_strict.comp hrho)
      d.chart a.V a.U a.C0 a.C1 a.aInf a.Jinf a.Jbarinf a.gInf
      R0 hR0q
  obtain ⟨Ninj, hinj⟩ := d.inj_tail inp P Lbase
    (Nat.cast_nonneg q) (a.phi ∘ rho) (a.phi_strict.comp hrho)
      hcomplete hconn a.V a.U a.C0 a.C1 a.aInf a.Jinf a.Jbarinf a.gInf
      hstage R0 R1 hroom hR1q
  rcases hstage with ⟨hdata, hmetric, hjets, hbase⟩
  dsimp only [HasStageBaseTail] at hbase
  obtain ⟨Nbase, hbase⟩ := eventually_atTop.mp hbase
  let Nt := max Nloc (max Ninj Nbase)
  refine ⟨rho, hrho, hindex, ?_, q + Nt, Nat.le_add_right q Nt, ?_⟩
  · exact ⟨hdata, hmetric, hjets, by
      dsimp only [HasStageBaseTail]
      exact eventually_atTop.mpr ⟨Nbase, hbase⟩⟩
  intro k hk l hl
  have hkq : q ≤ k := (Nat.le_add_right q Nt).trans hk
  have hlq : q ≤ l := (Nat.le_add_right q Nt).trans hl
  have hkNt : Nt ≤ k - q := by omega
  have hlNt : Nt ≤ l - q := by omega
  have hkLocal : Nloc ≤ k - q := (le_max_left _ _).trans hkNt
  have hlLocal : Nloc ≤ l - q := (le_max_left _ _).trans hlNt
  have hkInj : Ninj ≤ k - q :=
    (le_max_left _ _).trans
      ((le_max_right Nloc (max Ninj Nbase)).trans hkNt)
  have hlInj : Ninj ≤ l - q :=
    (le_max_left _ _).trans
      ((le_max_right Nloc (max Ninj Nbase)).trans hlNt)
  have hkBase : Nbase ≤ k - q :=
    (le_max_right _ _).trans
      ((le_max_right Nloc (max Ninj Nbase)).trans hkNt)
  have hki : Lq.φ (k - q) = psi k := by
    exact (hindex (k - q)).trans
      (congrArg psi (Nat.add_sub_of_le hkq))
  have hli : Lq.φ (l - q) = psi l := by
    exact (hindex (l - q)).trans
      (congrArg psi (Nat.add_sub_of_le hlq))
  have hloc0 := hloc (k - q) hkLocal (l - q) hlLocal
  have hinj0 := hinj (k - q) hkInj (l - q) hlInj
  have hbase0 := hbase (k - q) hkBase (l - q)
  apply cast_geom inp P Lq q (Nat.cast_nonneg q)
    (k - q) (l - q) (psi k) (psi l) hki hli R0
      (chart := d.chart)
  dsimp only
  exact ⟨by
    simpa only [Lq, Lbase, NetLimitData.hatSourceBall] using hloc0,
    by simpa only [Lq, Lbase, NetLimitData.hatSourceBall] using hinj0,
    by simpa only [Lq, Lbase] using hbase0⟩

theorem HasRadiusTail.geom_tail
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L0 : NetLimitData inp.decay inp.D P)
    (hcomplete : ∀ j, MetricComplete (I := I) (X.obj j))
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (hseed : HasStageSeed inp P L0)
    (psi : Nat → Nat) (q : Nat)
    (htail : HasRadiusTail inp P L0 hseed psi q)
    (R0 R1 : Real)
    (hroom : R0 + (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 < R1)
    (hR1q : R1 < (q : Real)) :
    let S := stageSubsequence inp P L0 hseed q
    let d := radiusConvergenceSelection inp P L0 hseed q
    ∃ (rho : Nat → Nat) (hrho : StrictMono rho)
        (hindex : ∀ n,
          (((L0.subseq S.sigma_strict).subseq
            (d.phi_strict.comp hrho)).φ n) = psi (q + n)),
      HasStageJetConvergence inp P (L0.subseq S.sigma_strict)
          (Nat.cast_nonneg q) (d.phi ∘ rho) (d.phi_strict.comp hrho)
          d.U d.C0 d.C1 d.aInf d.Jinf d.Jbarinf d.gInf ∧
        ∃ (N : Nat) (hNq : q ≤ N), ∀ (k : Nat) (hk : N ≤ k)
          (l : Nat) (hl : N ≤ l),
        let Xpsi := X.subseq psi
        let Ppsi : ∀ n : Nat, ProperMetricOn (I := I) (Xpsi.obj n) :=
          fun n => P (psi n)
        let Yk := Xpsi.obj k
        let Yl := Xpsi.obj l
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
        letI : MetricSpace Yk.M := (Ppsi k).ms
        letI : MetricSpace Yl.M := (Ppsi l).ms
        let Lq := (L0.subseq S.sigma_strict).subseq
          (d.phi_strict.comp hrho)
        let hkq : q ≤ k := hNq.trans hk
        let hlq : q ≤ l := hNq.trans hl
        let hki : Lq.φ (k - q) = psi k :=
          (hindex (k - q)).trans
            (congrArg psi (Nat.add_sub_of_le hkq))
        let hli : Lq.φ (l - q) = psi l :=
          (hindex (l - q)).trans
            (congrArg psi (Nat.add_sub_of_le hlq))
        let F : Yk.M → Yl.M :=
          stageMapCast inp P Lq q (Nat.cast_nonneg q)
            (k - q) (l - q) (psi k) (psi l) hki hli
        IsLocalDiffeomorphOn I I (∞ : WithTop ℕ∞) F
            (Metric.closedBall Yk.basepoint R0) ∧
          Set.InjOn F (Metric.closedBall Yk.basepoint R0) ∧
          F Yk.basepoint = Yl.basepoint := by
  classical
  dsimp only
  obtain ⟨rho, hrho, hindex, hstage⟩ := htail
  let S := stageSubsequence inp P L0 hseed q
  let d := radiusConvergenceSelection inp P L0 hseed q
  let Lbase := L0.subseq S.sigma_strict
  let Lq := Lbase.subseq (d.phi_strict.comp hrho)
  have hR0q : R0 < (q : Real) := by
    have hlam : 0 ≤ inp.decay.lambda inp.D 0 :=
      (inp.decay.lambda_pos inp.divisor_pos 0).le
    have hcoef : 0 ≤
        (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0 := by
      positivity
    linarith
  obtain ⟨Nloc, hloc⟩ := hstage.hloc_tail inp P Lbase
    (Nat.cast_nonneg q) (d.phi ∘ rho) (d.phi_strict.comp hrho)
      d.U d.C0 d.C1 d.aInf d.Jinf d.Jbarinf d.gInf R0 hR0q
  obtain ⟨Ninj, hinj⟩ := hstage.inj_tail inp P Lbase
    (Nat.cast_nonneg q) (d.phi ∘ rho) (d.phi_strict.comp hrho)
      hcomplete hconn d.U d.C0 d.C1 d.aInf d.Jinf d.Jbarinf d.gInf
      R0 R1 hroom hR1q
  rcases hstage with ⟨_hdata, _hmetric, _hjets, hbase⟩
  dsimp only [HasStageBaseTail] at hbase
  obtain ⟨Nbase, hbase⟩ := eventually_atTop.mp hbase
  let Nt := max Nloc (max Ninj Nbase)
  refine ⟨rho, hrho, hindex, ?_, q + Nt, Nat.le_add_right q Nt, ?_⟩
  · exact ⟨_hdata, _hmetric, _hjets, by
      dsimp only [HasStageBaseTail]
      exact eventually_atTop.mpr ⟨Nbase, hbase⟩⟩
  intro k hk l hl
  have hkq : q ≤ k := (Nat.le_add_right q Nt).trans hk
  have hlq : q ≤ l := (Nat.le_add_right q Nt).trans hl
  have hkNt : Nt ≤ k - q := by omega
  have hlNt : Nt ≤ l - q := by omega
  have hkLocal : Nloc ≤ k - q := (le_max_left _ _).trans hkNt
  have hlLocal : Nloc ≤ l - q := (le_max_left _ _).trans hlNt
  have hkInj : Ninj ≤ k - q :=
    (le_max_left _ _).trans ((le_max_right Nloc (max Ninj Nbase)).trans hkNt)
  have hlInj : Ninj ≤ l - q :=
    (le_max_left _ _).trans ((le_max_right Nloc (max Ninj Nbase)).trans hlNt)
  have hkBase : Nbase ≤ k - q :=
    (le_max_right _ _).trans ((le_max_right Nloc (max Ninj Nbase)).trans hkNt)
  have hki : Lq.φ (k - q) = psi k := by
    exact (hindex (k - q)).trans (congrArg psi (Nat.add_sub_of_le hkq))
  have hli : Lq.φ (l - q) = psi l := by
    exact (hindex (l - q)).trans (congrArg psi (Nat.add_sub_of_le hlq))
  have hloc0 := hloc (k - q) hkLocal (l - q) hlLocal
  have hinj0 := hinj (k - q) hkInj (l - q) hlInj
  have hbase0 := hbase (k - q) hkBase (l - q)
  apply cast_geom inp P Lq q (Nat.cast_nonneg q)
    (k - q) (l - q) (psi k) (psi l) hki hli R0
  dsimp only
  exact ⟨by
    simpa only [Lq, Lbase, NetLimitData.hatSourceBall] using hloc0,
    by simpa only [Lq, Lbase, NetLimitData.hatSourceBall] using hinj0,
    by
      convert hbase0 using 1 <;> rfl⟩

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Gluing/StageConstruction/RadiusTail.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/PairwiseApproximation/BoundedGeometry.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open scoped ContDiff Manifold

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

private theorem cast_preapprox
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (s : Real) (hs : 0 ≤ s)
    (i j K L' : Nat) (hi : L.φ i = K) (hj : L.φ j = L')
    (r R ε : Real) (p : Nat)
    (chart : NormalChartFamily (I := I) X :=
      c2RadiusNormalChartFamily (I := I) X)
    (hnative :
      let Yi := X.obj (L.φ i)
      let Yj := X.obj (L.φ j)
      letI : TopologicalSpace Yi.M := Yi.topology
      letI : ChartedSpace H Yi.M := Yi.charted
      letI : IsManifold I ∞ Yi.M := Yi.smooth
      letI : SigmaCompactSpace Yi.M := Yi.sigmaCompact
      letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) Yi.M := Yi.smooth
      letI : T2Space Yi.M := Yi.t2
      letI : TopologicalSpace Yj.M := Yj.topology
      letI : ChartedSpace H Yj.M := Yj.charted
      letI : IsManifold I ∞ Yj.M := Yj.smooth
      letI : SigmaCompactSpace Yj.M := Yj.sigmaCompact
      letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) Yj.M := Yj.smooth
      letI : T2Space Yj.M := Yj.t2
      letI : MetricSpace Yi.M := (P (L.φ i)).ms
      letI : MetricSpace Yj.M := (P (L.φ j)).ms
      letI : Nonempty Yi.M := ⟨Yi.basepoint⟩
      let F₀ := stageComparisonMap inp P L s hs i j
        (chart := chart)
      Nonempty (MapMetricApproximationOn (I := I)
          (Metric.closedBall Yi.basepoint r) ε p F₀ Yi.metric Yj.metric) ∧
        Nonempty (MapMetricApproximationOn (I := I)
          (F₀ '' Metric.closedBall Yi.basepoint r) ε p
          (Function.invFunOn F₀ (Metric.ball Yi.basepoint R))
          Yj.metric Yi.metric)) :
    let YK := X.obj K
    let YL := X.obj L'
    letI : TopologicalSpace YK.M := YK.topology
    letI : ChartedSpace H YK.M := YK.charted
    letI : IsManifold I ∞ YK.M := YK.smooth
    letI : SigmaCompactSpace YK.M := YK.sigmaCompact
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) YK.M := YK.smooth
    letI : T2Space YK.M := YK.t2
    letI : TopologicalSpace YL.M := YL.topology
    letI : ChartedSpace H YL.M := YL.charted
    letI : IsManifold I ∞ YL.M := YL.smooth
    letI : SigmaCompactSpace YL.M := YL.sigmaCompact
    letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) YL.M := YL.smooth
    letI : T2Space YL.M := YL.t2
    letI : MetricSpace YK.M := (P K).ms
    letI : MetricSpace YL.M := (P L').ms
    letI : Nonempty YK.M := ⟨YK.basepoint⟩
    let F := stageMapCast inp P L s hs i j K L' hi hj
      (chart := chart)
    Nonempty (MapMetricApproximationOn (I := I)
        (Metric.closedBall YK.basepoint r) ε p F YK.metric YL.metric) ∧
      Nonempty (MapMetricApproximationOn (I := I)
        (F '' Metric.closedBall YK.basepoint r) ε p
        (Function.invFunOn F (Metric.ball YK.basepoint R))
        YL.metric YK.metric) := by
  subst K
  subst L'
  simpa only [stageMapCast] using hnative

theorem MetricCompactBase.exists_pairwise_approximate_isometry_subsequence
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : MetricCompactBase (I := I) X)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M) :
    let P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j) :=
      fun j => properMetricOn (I := I) (X.obj j)
        (hcomplete.complete j) (hconn j)
    ∃ psi : Nat → Nat, StrictMono psi ∧
      let Xpsi := X.subseq psi
      let Ppsi : ∀ k : Nat, ProperMetricOn (I := I) (Xpsi.obj k) :=
        fun k => P (psi k)
      HasPairwiseApproximateIsometries (I := I) (X := Xpsi) Ppsi := by
  classical
  dsimp only
  obtain ⟨inp, L0, hseed, psi, hpsi, htail⟩ :=
    b.exists_stage_diag hcomplete hconn
  refine ⟨psi, hpsi, ?_⟩
  refine { comparison := ?_ }
  intro r hr ε hε hε1 p
  let gap := (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0
  let Smid := r + 1 / 2
  let R := r + 1
  let R1 := R + gap + 1
  let q := Nat.ceil R1 + 1
  have hrR : r < R := by
    dsimp only [R]
    linarith
  have hrS : r < Smid := by
    dsimp only [Smid]
    norm_num
  have hSR : Smid < R := by
    dsimp only [Smid, R]
    norm_num
  have hgap : 0 < gap := by
    dsimp only [gap]
    exact mul_pos (by positivity) (inp.decay.lambda_pos inp.divisor_pos 0)
  have hroom : R + gap < R1 := by
    dsimp only [R1]
    linarith
  have hR1q : R1 < (q : Real) := by
    have hceil := Nat.le_ceil R1
    dsimp only [q]
    push_cast
    linarith
  obtain ⟨rho, hrho, hindex, hstage, N, hNq, hgeom⟩ :=
    HasRadiusTail.geom_tail inp (properMetricsOfCompleteConnected (I := I) hcomplete hconn) L0
      hcomplete.complete hconn hseed psi q (htail q) R R1 hroom hR1q
  let Sstate := stageSubsequence inp
    (properMetricsOfCompleteConnected (I := I) hcomplete hconn) L0 hseed q
  let d := radiusConvergenceSelection inp
    (properMetricsOfCompleteConnected (I := I) hcomplete hconn) L0 hseed q
  let Lbase := L0.subseq Sstate.sigma_strict
  obtain ⟨Nm, hmetric⟩ :=
    hstage.preapprox_tail inp (properMetricsOfCompleteConnected (I := I) hcomplete hconn) Lbase
      (Nat.cast_nonneg q) (d.phi ∘ rho) (d.phi_strict.comp hrho)
      hcomplete.complete hconn d.U d.C0 d.C1 d.aInf d.Jinf d.Jbarinf d.gInf
      hrS hSR hroom hR1q p ε hε hε1
  let Nall := max N (q + Nm)
  refine ⟨Nall, ?_⟩
  intro k l hk hl
  let : MetricSpace ((X.subseq psi).obj k).M :=
    ((properMetricsOfCompleteConnected (I := I) hcomplete hconn) (psi k)).ms
  let : MetricSpace ((X.subseq psi).obj l).M :=
    ((properMetricsOfCompleteConnected (I := I) hcomplete hconn) (psi l)).ms
  let Lq := Lbase.subseq (d.phi_strict.comp hrho)
  have hkGeom : N ≤ k := (Nat.le_max_left _ _).trans hk
  have hlGeom : N ≤ l := (Nat.le_max_left _ _).trans hl
  have hkMetric : q + Nm ≤ k := (Nat.le_max_right _ _).trans hk
  have hlMetric : q + Nm ≤ l := (Nat.le_max_right _ _).trans hl
  let hkq : q ≤ k := hNq.trans hkGeom
  let hlq : q ≤ l := hNq.trans hlGeom
  have hkNative : Nm ≤ k - q := by omega
  have hlNative : Nm ≤ l - q := by omega
  let hki : Lq.φ (k - q) = psi k :=
    (hindex (k - q)).trans (congrArg psi (Nat.add_sub_of_le hkq))
  let hli : Lq.φ (l - q) = psi l :=
    (hindex (l - q)).trans (congrArg psi (Nat.add_sub_of_le hlq))
  let F : (X.obj (psi k)).M → (X.obj (psi l)).M :=
    stageMapCast inp (properMetricsOfCompleteConnected (I := I) hcomplete hconn) Lq q
      (Nat.cast_nonneg q) (k - q) (l - q) (psi k) (psi l) hki hli
  have hgeomKL := hgeom k hkGeom l hlGeom
  have hnative := hmetric (k - q) hkNative (l - q) hlNative
  have hpair := cast_preapprox inp (properMetricsOfCompleteConnected (I := I) hcomplete hconn) Lq q
    (Nat.cast_nonneg q) (k - q) (l - q) (psi k) (psi l)
    hki hli r R ε p (chart := c2RadiusNormalChartFamily (I := I) X) hnative
  refine ⟨R, hrR, F, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact hgeomKL.1 ⟨x, Metric.ball_subset_closedBall x.property⟩
  · intro x hx y hy hxy
    exact hgeomKL.2.1 (Metric.ball_subset_closedBall hx)
      (Metric.ball_subset_closedBall hy) hxy
  · exact hgeomKL.2.2
  · exact hpair.1
  · exact hpair.2

theorem BoundedGeometryNormalChartData.has_pairwise_approximate_isometries_of_radius_tails
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (inp : MetricCompactSeedWithDivisor (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X inp.decay)
    (P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j))
    (L0 : NetLimitData inp.decay inp.D P)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M)
    (hseed : HasStageSeedOn inp P L0 d.chart)
    (psi : Nat → Nat)
    (htail : ∀ q : Nat,
      HasRadiusTailOn inp P L0 d.chart hseed psi q) :
    let Xpsi := X.subseq psi
    let Ppsi : ∀ k : Nat, ProperMetricOn (I := I) (Xpsi.obj k) :=
      fun k => P (psi k)
    HasPairwiseApproximateIsometries (I := I) (X := Xpsi) Ppsi := by
  classical
  dsimp only
  refine { comparison := ?_ }
  intro r hr ε hε hε1 p
  let gap := (4 + 8 * Real.sqrt 2) * inp.decay.lambda inp.D 0
  let Smid := r + 1 / 2
  let R := r + 1
  let R1 := R + gap + 1
  let q := Nat.ceil R1 + 1
  have hrR : r < R := by
    dsimp only [R]
    linarith
  have hrS : r < Smid := by
    dsimp only [Smid]
    norm_num
  have hSR : Smid < R := by
    dsimp only [Smid, R]
    norm_num
  have hgap : 0 < gap := by
    dsimp only [gap]
    exact mul_pos (by positivity) (inp.decay.lambda_pos inp.divisor_pos 0)
  have hroom : R + gap < R1 := by
    dsimp only [R1]
    linarith
  have hR1q : R1 < (q : Real) := by
    have hceil := Nat.le_ceil R1
    dsimp only [q]
    push_cast
    linarith
  obtain ⟨rho, hrho, hindex, hstage, N, hNq, hgeom⟩ :=
    HasRadiusTailOn.geom_tail inp d P L0 hcomplete.complete hconn hseed psi q
      (htail q) R R1 hroom hR1q
  let Sstate := stageSubsequenceOn inp P L0 d.chart hseed q
  let a := radiusConvergenceSelectionOn inp P L0 d.chart hseed q
  let Lbase := L0.subseq Sstate.sigma_strict
  obtain ⟨Nm, hmetric⟩ :=
    d.preapprox_tail inp P Lbase (Nat.cast_nonneg q)
      (a.phi ∘ rho) (a.phi_strict.comp hrho) hcomplete.complete hconn
      a.V a.U a.C0 a.C1 a.aInf a.Jinf a.Jbarinf a.gInf hstage
      hrS hSR hroom hR1q p ε hε hε1
  let Nall := max N (q + Nm)
  refine ⟨Nall, ?_⟩
  intro k l hk hl
  let : MetricSpace ((X.subseq psi).obj k).M := (P (psi k)).ms
  let : MetricSpace ((X.subseq psi).obj l).M := (P (psi l)).ms
  let Lq := Lbase.subseq (a.phi_strict.comp hrho)
  have hkGeom : N ≤ k := (Nat.le_max_left _ _).trans hk
  have hlGeom : N ≤ l := (Nat.le_max_left _ _).trans hl
  have hkMetric : q + Nm ≤ k := (Nat.le_max_right _ _).trans hk
  have hlMetric : q + Nm ≤ l := (Nat.le_max_right _ _).trans hl
  let hkq : q ≤ k := hNq.trans hkGeom
  let hlq : q ≤ l := hNq.trans hlGeom
  have hkNative : Nm ≤ k - q := by omega
  have hlNative : Nm ≤ l - q := by omega
  let hki : Lq.φ (k - q) = psi k :=
    (hindex (k - q)).trans (congrArg psi (Nat.add_sub_of_le hkq))
  let hli : Lq.φ (l - q) = psi l :=
    (hindex (l - q)).trans (congrArg psi (Nat.add_sub_of_le hlq))
  let F : (X.obj (psi k)).M → (X.obj (psi l)).M :=
    stageMapCast inp P Lq q (Nat.cast_nonneg q)
      (k - q) (l - q) (psi k) (psi l) hki hli (chart := d.chart)
  have hgeomKL := hgeom k hkGeom l hlGeom
  have hnative := hmetric (k - q) hkNative (l - q) hlNative
  have hpair := cast_preapprox inp P Lq q (Nat.cast_nonneg q)
    (k - q) (l - q) (psi k) (psi l) hki hli r R ε p
    (chart := d.chart) hnative
  refine ⟨R, hrR, F, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact hgeomKL.1 ⟨x, Metric.ball_subset_closedBall x.property⟩
  · intro x hx y hy hxy
    exact hgeomKL.2.1 (Metric.ball_subset_closedBall hx)
      (Metric.ball_subset_closedBall hy) hxy
  · exact hgeomKL.2.2
  · exact hpair.1
  · exact hpair.2

theorem MetricCompactSeed.exists_pairwise_approximate_isometry_subsequence_of_bounded_geometry
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : MetricCompactSeed (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X b.decay)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M) :
    let P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j) :=
      fun j => properMetricOn (I := I) (X.obj j)
        (hcomplete.complete j) (hconn j)
    ∃ psi : Nat → Nat, StrictMono psi ∧
      let Xpsi := X.subseq psi
      let Ppsi : ∀ k : Nat, ProperMetricOn (I := I) (Xpsi.obj k) :=
        fun k => P (psi k)
      HasPairwiseApproximateIsometries (I := I) (X := Xpsi) Ppsi := by
  classical
  dsimp only
  let aMin := d.stageScale b.realizes hcomplete hconn
  have haMin : 0 < aMin :=
    d.stageScale_pos b.realizes hcomplete hconn
  let c0 := 8 * Real.exp b.decay.C / aMin
  obtain ⟨D, hD, hcap, _hD_one, _hmuD, hc0⟩ := b.exists_admissible_divisor c0
  let inp := b.withDivisor D hD hcap
  have haMin' :
      0 < d.stageScale inp.realizes hcomplete hconn := by
    simpa only [MetricCompactSeed.withDivisor, aMin] using haMin
  have hc0' :
      (8 * Real.exp inp.decay.C /
          d.stageScale inp.realizes hcomplete hconn) < inp.D := by
    change 8 * Real.exp b.decay.C / aMin < D at hc0
    change 8 * Real.exp b.decay.C / aMin < D
    exact hc0
  have hphys :
      8 * Real.exp inp.decay.C <
        d.stageScale inp.realizes hcomplete hconn * inp.D := by
    simpa only [mul_comm] using (div_lt_iff₀ haMin').1 hc0'
  let P := properMetricsOfCompleteConnected (I := I) hcomplete hconn
  obtain ⟨L0, hstable⟩ := inp.exists_stable_net P
  obtain ⟨hseed, psi, hpsi, htail⟩ :=
    d.stage_diag inp hcomplete hconn hphys P L0 hstable
  refine ⟨psi, hpsi, ?_⟩
  exact d.has_pairwise_approximate_isometries_of_radius_tails
    inp P L0 hcomplete hconn hseed psi htail

theorem MetricCompactBase.exists_pairwise_approximate_isometry_subsequence_of_bounded_geometry
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : MetricCompactBase (I := I) X)
    (d : BoundedGeometryNormalChartData (I := I) X b.decay)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ j,
      letI : TopologicalSpace (X.obj j).M := (X.obj j).topology
      ConnectedSpace (X.obj j).M) :
    let P : ∀ j : Nat, ProperMetricOn (I := I) (X.obj j) :=
      fun j => properMetricOn (I := I) (X.obj j)
        (hcomplete.complete j) (hconn j)
    ∃ psi : Nat → Nat, StrictMono psi ∧
      let Xpsi := X.subseq psi
      let Ppsi : ∀ k : Nat, ProperMetricOn (I := I) (Xpsi.obj k) :=
        fun k => P (psi k)
      HasPairwiseApproximateIsometries (I := I) (X := Xpsi) Ppsi := by
  exact b.toSeed.exists_pairwise_approximate_isometry_subsequence_of_bounded_geometry d hcomplete hconn

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/ApproximateIsometry/PairwiseApproximation/BoundedGeometry.lean ======
