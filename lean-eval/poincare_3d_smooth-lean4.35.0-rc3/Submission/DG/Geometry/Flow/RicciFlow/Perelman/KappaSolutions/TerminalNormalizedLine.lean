-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CanonicalPointedMetricControl.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/RiemannianLineLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/TerminalNormalizedLine.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Metric.Endpoint.Basic
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.AmbientQuadraticControl
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RescaledPointedSequence
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Line
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.HarnackPointSelection
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedSectionalCurvature
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.IntrinsicLineNullPlane
import Submission.DG.Geometry.Curvature.Metric.Scaling

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CanonicalPointedMetricControl.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

theorem metricCompactness_reference_eq_limit
    (inp : MetricCompactnessAssumptions (I := I) X)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k : ℕ,
      let _ : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    let C := inp.metricCompactness hcomplete hconn
    ∀ k : ℕ, (C.convergence.metrics.domain k).referenceMetric =
      (C.convergence.metrics.domain k).limitMetric := by
  exact fun k => (inp.canonicalMetricCompactness hcomplete hconn).reference_eq_limit k

theorem metricCompactness_limit_connected
    (inp : MetricCompactnessAssumptions (I := I) X)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k : ℕ,
      let _ : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    let C := inp.metricCompactness hcomplete hconn
    let _ : TopologicalSpace C.limit.M := C.limit.topology
    ConnectedSpace C.limit.M := by
  classical
  dsimp only [MetricCompactnessAssumptions.metricCompactness,
    MetricCompactnessAssumptions.canonicalMetricCompactness,
    CanonicalMetricCompactness.ofSubsequence, MetricCompactLimit.ofSeqSubseq]
  exact canonical_metric_compactness_connected (I := I) _ _

theorem exists_metricCompactness_full_ambient_quadratic_control
    (inp : MetricCompactnessAssumptions (I := I) X)
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k : ℕ,
      let _ : TopologicalSpace (X.obj k).M := (X.obj k).topology
      ConnectedSpace (X.obj k).M) :
    let C := inp.metricCompactness hcomplete hconn
    let _ : TopologicalSpace C.limit.M := C.limit.topology
    let _ : ChartedSpace H C.limit.M := C.limit.charted
    let _ : IsManifold I ∞ C.limit.M := C.limit.smooth
    ∀ K : Set C.limit.M, IsCompact K → ∀ epsilon : ℝ, 0 < epsilon →
      ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → K ⊆ C.maps.source k ∧
        (let _ : TopologicalSpace (X.obj (C.subseq k)).M :=
           (X.obj (C.subseq k)).topology
         let _ : ChartedSpace H (X.obj (C.subseq k)).M :=
           (X.obj (C.subseq k)).charted
         let _ : IsManifold I ∞ (X.obj (C.subseq k)).M :=
           (X.obj (C.subseq k)).smooth
         ∀ x : C.limit.M, x ∈ K → ∀ v : TangentSpace I x,
           |(X.obj (C.subseq k)).metric.inner (C.maps.map k x)
               (mfderiv I I (C.maps.map k) x v) (mfderiv I I (C.maps.map k) x v) -
             C.limit.metric.inner x v v| ≤ epsilon * C.limit.metric.inner x v v) := by
  let C := inp.metricCompactness hcomplete hconn
  let _ : TopologicalSpace C.limit.M := C.limit.topology
  let _ : ChartedSpace H C.limit.M := C.limit.charted
  let _ : IsManifold I ∞ C.limit.M := C.limit.smooth
  dsimp only
  intro K hK epsilon hepsilon
  exact exists_pointed_full_ambient_quadratic_control C.convergence.metrics
    (metricCompactness_reference_eq_limit inp hcomplete hconn)
    K hK epsilon hepsilon

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/CanonicalPointedMetricControl.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/RiemannianLineLimit.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped _root_.Topology ContDiff Manifold ENNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

universe u uE uH

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

section ArbitraryConvergence

variable {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}

local instance riemannianLineLimitTopology : TopologicalSpace L.M := L.topology
local instance riemannianLineLimitCharted : ChartedSpace H L.M := L.charted
local instance riemannianLineLimitSmooth : IsManifold I ∞ L.M := L.smooth

theorem exists_riemannian_line_of_rescaled_pointed_convergence
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete (I := I) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p : M) (x : ℕ → M) (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i)
    (hescape : Tendsto (fun i => (riemannianEDistOf (I := I) g p (x i)).toReal)
      atTop atTop)
    (hscaled : Tendsto (fun i => lam i *
      (riemannianEDistOf (I := I) g p (x i)).toReal) atTop atTop)
    {psi : ℕ → ℕ} (hpsi : StrictMono psi)
    (Phi : PointedRiemannianConvergenceMaps (I := I)
      (spatialRescaledPointedSeq g x lam hlam) L psi)
    (C : MetricConvergenceData (I := I) Phi)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : MetricComplete (I := I) L) (hconnected : ConnectedSpace L.M) :
    let P := properMetricOn (I := I) L hcomplete hconnected
    let _ : MetricSpace L.M := P.ms.replaceTopology (ProperMetricOn.top_eq L P).symm
    ∃ gamma : ℝ → L.M, Isometry gamma ∧ gamma 0 = L.basepoint ∧
      ∀ s t : ℝ, riemannianEDistOf (I := I) L.metric (gamma s) (gamma t) =
        ENNReal.ofReal |s - t| := by
  let _ : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g := fun y v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  have hescapeNative : Tendsto (fun i => (riemannianEDist I p (x i)).toReal)
      atTop atTop := by
    simpa only [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm] using hescape
  have hscaledNative : Tendsto (fun i => lam i * (riemannianEDist I p (x i)).toReal)
      atTop atTop := by
    simpa only [riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm] using hscaled
  have hselectedEscape : Tendsto
      (fun k => (riemannianEDist I p ((x ∘ psi) k)).toReal) atTop atTop :=
    hescapeNative.comp hpsi.tendsto_atTop
  have hselectedScaled : Tendsto
      (fun k => (lam ∘ psi) k * (riemannianEDist I p ((x ∘ psi) k)).toReal)
      atTop atTop := hscaledNative.comp hpsi.tendsto_atTop
  obtain ⟨phi, hphi, alpha, beta, hcenter, _, hsame, hopposite⟩ :=
    exists_spatialRescaledPointedSeq_approximate_opposite_rays (I := I)
      g hEnorm hsec p (x ∘ psi) (lam ∘ psi) (fun k => hlam (psi k))
      hselectedEscape hselectedScaled
  let X := spatialRescaledPointedSeq g x lam hlam
  have hfinite (n : ℕ) (y z : M) :
      riemannianEDistOf (I := I) (X.obj ((psi ∘ phi) n)).metric y z ≠ ⊤ := by
    rw [spatialRescaledPointedSeq_edist,
      riemannianEDistOf_eq_riemannianEDist (I := I) g hEnorm]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Exponential.riemannianEDist_ne_top (I := I) y z)
  have halpha : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      Tendsto (fun n => riemannianEDistOf (I := I) (X.obj ((psi ∘ phi) n)).metric
        (alpha n s) (alpha n t)) atTop (𝓝 (ENNReal.ofReal |s - t|)) := by
    intro s t hs ht
    have heq : ∀ᶠ n in atTop,
        ENNReal.ofReal |s - t| = riemannianEDistOf (I := I)
          (X.obj ((psi ∘ phi) n)).metric (alpha n s) (alpha n t) := by
      filter_upwards [hsame s t hs ht] with n hn
      have hr : (riemannianEDistOf (I := I) (X.obj ((psi ∘ phi) n)).metric
          (alpha n s) (alpha n t)).toReal = |s - t| := hn.1
      rw [← hr, ENNReal.ofReal_toReal (hfinite n (alpha n s) (alpha n t))]
    exact tendsto_const_nhds.congr' heq
  have hbeta : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      Tendsto (fun n => riemannianEDistOf (I := I) (X.obj ((psi ∘ phi) n)).metric
        (beta n s) (beta n t)) atTop (𝓝 (ENNReal.ofReal |s - t|)) := by
    intro s t hs ht
    have heq : ∀ᶠ n in atTop,
        ENNReal.ofReal |s - t| = riemannianEDistOf (I := I)
          (X.obj ((psi ∘ phi) n)).metric (beta n s) (beta n t) := by
      filter_upwards [hsame s t hs ht] with n hn
      have hr : (riemannianEDistOf (I := I) (X.obj ((psi ∘ phi) n)).metric
          (beta n s) (beta n t)).toReal = |s - t| := hn.2
      rw [← hr, ENNReal.ofReal_toReal (hfinite n (beta n s) (beta n t))]
    exact tendsto_const_nhds.congr' heq
  have hoppositeExtended : ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun n => riemannianEDistOf (I := I) (X.obj ((psi ∘ phi) n)).metric
        (alpha n r) (beta n r)) atTop (𝓝 (ENNReal.ofReal (2 * r))) := by
    intro r hr
    have hreal : Tendsto (fun n =>
        (riemannianEDistOf (I := I) (X.obj ((psi ∘ phi) n)).metric
          (alpha n r) (beta n r)).toReal) atTop (𝓝 (2 * r)) := hopposite r hr
    exact (ENNReal.tendsto_ofReal hreal).congr' (Filter.Eventually.of_forall fun n =>
      ENNReal.ofReal_toReal (hfinite n (alpha n r) (beta n r)))
  exact exists_pointed_line_of_approximate_opposite_rays
    (C.compSubseq phi hphi) (reference_eq_limit_compSubseq C hreference phi hphi)
    hcomplete hconnected alpha beta (fun n => (hcenter n).1) (fun n => (hcenter n).2)
    halpha hbeta hoppositeExtended

end ArbitraryConvergence

theorem exists_riemannian_line_of_canonical_rescaled_compactness
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete (I := I) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p : M) (x : ℕ → M) (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i)
    (hescape : Tendsto (fun i => (riemannianEDistOf (I := I) g p (x i)).toReal)
      atTop atTop)
    (hscaled : Tendsto (fun i => lam i *
      (riemannianEDistOf (I := I) g p (x i)).toReal) atTop atTop)
    (C : CanonicalMetricCompactness (I := I) (spatialRescaledPointedSeq g x lam hlam))
    (hconnected : @ConnectedSpace C.compactness.limit.M C.compactness.limit.topology) :
    let L := C.compactness.limit
    let _ : TopologicalSpace L.M := L.topology
    let _ : ChartedSpace H L.M := L.charted
    let _ : IsManifold I ∞ L.M := L.smooth
    let P := properMetricOn (I := I) L C.compactness.limit_complete hconnected
    let _ : MetricSpace L.M := P.ms.replaceTopology (ProperMetricOn.top_eq L P).symm
    ∃ gamma : ℝ → L.M, Isometry gamma ∧ gamma 0 = L.basepoint ∧
      ∀ s t : ℝ, riemannianEDistOf (I := I) L.metric (gamma s) (gamma t) =
        ENNReal.ofReal |s - t| := by
  exact exists_riemannian_line_of_rescaled_pointed_convergence
    g hg hsec p x lam hlam hescape hscaled C.compactness.strictMono
    C.compactness.maps C.compactness.convergence.metrics C.reference_eq_limit
    C.compactness.limit_complete hconnected

theorem exists_riemannian_line_in_rescaled_metricCompactness
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete (I := I) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p : M) (x : ℕ → M) (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i)
    (hescape : Tendsto (fun i => (riemannianEDistOf (I := I) g p (x i)).toReal)
      atTop atTop)
    (hscaled : Tendsto (fun i => lam i *
      (riemannianEDistOf (I := I) g p (x i)).toReal) atTop atTop)
    (inp : MetricCompactnessAssumptions (I := I) (spatialRescaledPointedSeq g x lam hlam)) :
    let C := inp.metricCompactness (spatialRescaledPointedSeq_complete g hg x lam hlam)
      (spatialRescaledPointedSeq_connected g x lam hlam)
    let L := C.limit
    let _ : TopologicalSpace L.M := L.topology
    let _ : ChartedSpace H L.M := L.charted
    let _ : IsManifold I ∞ L.M := L.smooth
    let P := properMetricOn (I := I) L C.limit_complete
      (metricCompactness_limit_connected inp
        (spatialRescaledPointedSeq_complete g hg x lam hlam)
        (spatialRescaledPointedSeq_connected g x lam hlam))
    let _ : MetricSpace L.M := P.ms.replaceTopology (ProperMetricOn.top_eq L P).symm
    ∃ gamma : ℝ → L.M, Isometry gamma ∧ gamma 0 = L.basepoint ∧
      ∀ s t : ℝ, riemannianEDistOf (I := I) L.metric (gamma s) (gamma t) =
        ENNReal.ofReal |s - t| := by
  exact exists_riemannian_line_of_canonical_rescaled_compactness
    g hg hsec p x lam hlam hescape hscaled
    (inp.canonicalMetricCompactness (spatialRescaledPointedSeq_complete g hg x lam hlam)
      (spatialRescaledPointedSeq_connected g x lam hlam))
    (metricCompactness_limit_connected inp
      (spatialRescaledPointedSeq_complete g hg x lam hlam)
      (spatialRescaledPointedSeq_connected g x lam hlam))

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/RiemannianLineLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/TerminalNormalizedLine.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance terminalNormalizedLineOne {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] : IsManifold I 1 N :=
  IsManifold.of_le (I := I) (M := N) (n := ∞) (by decide)

section ExactTransport

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}

local instance terminalLineTransportTopology : TopologicalSpace L.M := L.topology
local instance terminalLineTransportCharted : ChartedSpace H L.M := L.charted
local instance terminalLineTransportSmooth : IsManifold I ∞ L.M := L.smooth

private theorem terminalLine_of_exact_sequence [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete (I := I) g)
    (hsec : ∀ y : M, metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M))
    (p : M) (x : ℕ → M) (lam : ℕ → ℝ) (hlam : ∀ i, 0 < lam i)
    (hX : X = spatialRescaledPointedSeq g x lam hlam)
    (hescape : Tendsto (fun i => (riemannianEDistOf (I := I) g p (x i)).toReal)
      atTop atTop)
    (hscaled : Tendsto (fun i => lam i *
      (riemannianEDistOf (I := I) g p (x i)).toReal) atTop atTop)
    {psi : ℕ → ℕ} (hpsi : StrictMono psi)
    (Phi : PointedRiemannianConvergenceMaps (I := I) X L psi)
    (C : MetricConvergenceData (I := I) Phi)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : MetricComplete (I := I) L) (hconnected : ConnectedSpace L.M) :
    ∃ gamma : ℝ → L.M, gamma 0 = L.basepoint ∧
      ∀ s t : ℝ, riemannianEDistOf (I := I) L.metric (gamma s) (gamma t) =
        ENNReal.ofReal |s - t| := by
  subst X
  obtain ⟨gamma, -, hbase, hline⟩ :=
    exists_riemannian_line_of_rescaled_pointed_convergence
      g hg hsec p x lam hlam hescape hscaled hpsi Phi C hreference hcomplete hconnected
  exact ⟨gamma, hbase, hline⟩

end ExactTransport

variable {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)

local instance terminalLineFlowTopology : TopologicalSpace F.M := F.topology
local instance terminalLineFlowCharted : ChartedSpace H F.M := F.charted
local instance terminalLineFlowSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalLineFlowT2 : T2Space F.M := F.t2
local instance terminalLineFlowSigma : SigmaCompactSpace F.M := F.sigmaCompact

variable {L : PointedRiemannianManifold.{u, uE, uH} (I := I)}

local instance terminalLineLimitTopology : TopologicalSpace L.M := L.topology
local instance terminalLineLimitCharted : ChartedSpace H L.M := L.charted
local instance terminalLineLimitSmooth : IsManifold I ∞ L.M := L.smooth
local instance terminalLineLimitT2 : T2Space L.M := L.t2
local instance terminalLineLimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

theorem exists_line_of_terminalCurvatureNormalizedFlowSeq_limit
    [NeZero (Module.finrank ℝ E)]
    {kappa : ℝ} (hK : KLim kappa F)
    (p : F.M) (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hescape : Tendsto
      (fun i => (riemannianEDistOf (I := I) (F.S.base.metric 0) p (x i)).toReal)
      atTop atTop)
    (hscaled : Tendsto (fun i => Real.sqrt (F.S.scalar 0 (x i)) *
      (riemannianEDistOf (I := I) (F.S.base.metric 0) p (x i)).toReal) atTop atTop)
    {psi : ℕ → ℕ} (hpsi : StrictMono psi)
    (Phi : PointedRiemannianConvergenceMaps (I := I)
      ((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)) L psi)
    (C : MetricConvergenceData (I := I) Phi)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : MetricComplete (I := I) L) (hconnected : ConnectedSpace L.M) :
    ∃ gamma : ℝ → L.M, gamma 0 = L.basepoint ∧
      ∀ s t : ℝ, riemannianEDistOf (I := I) L.metric (gamma s) (gamma t) =
        ENNReal.ofReal |s - t| := by
  let _ : ConnectedSpace F.M := hK.connected
  have hzero : (0 : ℝ) ∈ D.carrier := by
    simpa only [hK.carrier_eq, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0)
  have hcompleteSource : RiemannianMetricComplete (I := I) (F.S.base.metric 0) :=
    ⟨hK.complete 0 hzero⟩
  have hsecSource : ∀ y : F.M, metricRm04At (I := I) (F.S.base.metric 0) y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := F.M) := by
    intro y
    apply (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff
      (I := I) (F.S.base.metric 0) y).mpr
    intro v w
    have h := hK.nonnegativeCurvatureOperator 0 hzero y 1
      (fun _ => 1) (fun _ => v) (fun _ => w)
    simpa only [Fin.sum_univ_one, one_mul, SolutionFamily.rm04,
      metricRm04_apply, metricRm04StandardAt_apply, vec4] using h
  exact terminalLine_of_exact_sequence (F.S.base.metric 0) hcompleteSource hsecSource
    p x (fun i => Real.sqrt (F.S.scalar 0 (x i))) (fun i => Real.sqrt_pos.mpr (hQ i))
    (terminalCurvatureNormalizedFlowSeq_atZero_eq F hK x hQ)
    hescape hscaled hpsi Phi C hreference hcomplete hconnected

theorem exists_null_plane_of_terminalCurvatureNormalizedFlowSeq_limit
    {kappa : ℝ} (hK : KLim kappa F) (hdim : 2 ≤ Module.finrank ℝ E)
    (p : F.M) (x : ℕ → F.M) (hQ : ∀ i, 0 < F.S.scalar 0 (x i))
    (hescape : Tendsto
      (fun i => (riemannianEDistOf (I := I) (F.S.base.metric 0) p (x i)).toReal)
      atTop atTop)
    (hscaled : Tendsto (fun i => Real.sqrt (F.S.scalar 0 (x i)) *
      (riemannianEDistOf (I := I) (F.S.base.metric 0) p (x i)).toReal) atTop atTop)
    {psi : ℕ → ℕ} (hpsi : StrictMono psi)
    (Phi : PointedRiemannianConvergenceMaps (I := I)
      ((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)) L psi)
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k, C.domain k =
      CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : MetricComplete (I := I) L) (hconnected : ConnectedSpace L.M)
    (q : L.M) :
    ∃ a b : TangentSpace I q,
      0 < L.metric.inner q a a * L.metric.inner q b b -
        (L.metric.inner q a b) ^ 2 ∧
          metricRm04StandardAt (I := I) L.metric q a b b a = 0 := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let _ : ConnectedSpace L.M := hconnected
  obtain ⟨gamma, -, hline⟩ := exists_line_of_terminalCurvatureNormalizedFlowSeq_limit
    F hK p x hQ hescape hscaled hpsi Phi C hreference hcomplete hconnected
  have hC : C.domain = CanonicalMetricCompactness.canonicalSourceData Phi :=
    funext hcanonical
  have hconv : ∀ K : Set L.M, IsCompact K →
      metricSourceConvergesOn (I := I) Phi
        (CanonicalMetricCompactness.canonicalSourceData Phi) K 2 := by
    intro K hKc
    have h := C.converges K hKc 2
    rw [hC] at h
    exact h
  have hsecSeq : ∀ i : ℕ, ∀ y : F.M,
      let g : SmoothRiemannianMetric I F.M :=
        (((terminalCurvatureNormalizedFlowSeq F hK x hQ).atZero (I := I)).obj i).metric
      metricRm04At (I := I) g y ∈
        tensor04SectionalNonnegativeCone (I := I) (M := F.M) := by
    intro i y
    let g : SmoothRiemannianMetric I F.M :=
      scaleMetric (F.S.scalar 0 (x i)) (hQ i)
        (F.S.base.metric (parabolicTime 0 (F.S.scalar 0 (x i)) 0))
    change metricRm04At (I := I) g y ∈
      tensor04SectionalNonnegativeCone (I := I) (M := F.M)
    apply (metricRm04At_mem_tensor04SectionalNonnegativeCone_iff (I := I) g y).mpr
    intro v w
    dsimp only [g]
    rw [parabolicTime_zero, metricRmStandard_scale]
    apply mul_nonneg (hQ i).le
    have hzero : (0 : ℝ) ∈ D.carrier := by
      simpa only [hK.carrier_eq, Set.mem_Iic] using (le_rfl : (0 : ℝ) ≤ 0)
    have h := hK.nonnegativeCurvatureOperator 0 hzero y 1
        (fun _ => 1) (fun _ => v) (fun _ => w)
    simpa only [Fin.sum_univ_one, one_mul, SolutionFamily.rm04,
      metricRm04_apply, metricRm04StandardAt_apply, vec4] using h
  have hsec : ∀ q : L.M, metricRm04At (I := I) L.metric q ∈
      tensor04SectionalNonnegativeCone (I := I) (M := L.M) := by
    apply sectional_nonnegative_of_pointed_canonical_convergence hconv
    exact Filter.Eventually.of_forall (fun k y _ => hsecSeq (psi k) (Phi.map k y))
  exact exists_null_plane_of_nonnegative_sectional_intrinsic_line L.metric
    ⟨MetricComplete.complete L hcomplete⟩ hdim hsec hline q

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/TerminalNormalizedLine.lean ======
