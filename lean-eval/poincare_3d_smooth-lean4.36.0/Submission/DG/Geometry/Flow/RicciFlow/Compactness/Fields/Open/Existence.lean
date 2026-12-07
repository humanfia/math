-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/MetricLowerBound.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/Completeness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/InitialMetric.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/Existence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.Open.Convergence
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.MetricLowerBound
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Metric.Completeness
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.Open.FlowLimit

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/MetricLowerBound.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

variable {X : PointedFlowSeq (I := I)}
variable {P : PointedRiemannianManifold (I := I)}
variable {subseq : Nat → Nat}
variable (Φ : PointedCGHMaps (I := I) X P subseq)

namespace OpenMetricConvergenceData

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem metric_lower
    {R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted;
      letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    {a b t₀ : Real} (co : OpenMetricConvergenceData (I := I) Φ R bf hsrc htgt a b t₀)
    (c : Nat → Real) (hc : ∀ n, 0 < c n)
    (hseq : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted;
      letI : IsManifold I ∞ P.M := P.smooth;
      ∀ (n k : Nat) (t : Real),
        t ∈ RealTimeInterval.openWindow a b t₀ n →
          ∀ (x : P.M) (v : TangentSpace I x),
            c n * R.inner x v v ≤
              (gSeqExt (I := I) Φ R bf hsrc htgt (co.φ k) t).inner x v v)
    {t : Real} (ht : t ∈ Set.Ioo a b) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    ∃ c₀ : Real, 0 < c₀ ∧
      ∀ (x : P.M) (v : TangentSpace I x),
        c₀ * R.inner x v v ≤ (co.gInf t).inner x v v := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  obtain ⟨n, htn⟩ := RealTimeInterval.mem_openWindow (t₀ := t₀) ht
  refine ⟨c n, hc n, ?_⟩
  exact FlowMetricConvergenceData.lower_of (I := I) (Φ := Φ) (OpenMetricConvergenceData.atWindow Φ co n)
    (hseq n) t htn

end OpenMetricConvergenceData
end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/MetricLowerBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/Completeness.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

variable {X : PointedFlowSeq (I := I)}
variable {P : PointedRiemannianManifold (I := I)}
variable {subseq : Nat → Nat}
variable (Φ : PointedCGHMaps (I := I) X P subseq)

namespace OpenMetricConvergenceData

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem complete_at
    (hP : MetricComplete (I := I) P)
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    {a b t₀ : Real}
    (co : OpenMetricConvergenceData (I := I) Φ P.metric bf hsrc htgt a b t₀)
    (c : Nat → Real) (hc : ∀ n, 0 < c n)
    (hseq : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted;
      letI : IsManifold I ∞ P.M := P.smooth;
      ∀ (n k : Nat) (t : Real),
        t ∈ RealTimeInterval.openWindow a b t₀ n →
          ∀ (x : P.M) (v : TangentSpace I x),
            c n * P.metric.inner x v v ≤
              (gSeqExt (I := I) Φ P.metric bf hsrc htgt (co.φ k) t).inner x v v)
    {t : Real} (ht : t ∈ Set.Ioo a b) :
    MetricComplete (I := I)
      ({ P with metric := co.gInf t } : PointedRiemannianManifold (I := I)) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  obtain ⟨c₀, hc₀, hlower⟩ := metric_lower Φ co c hc hseq ht
  exact MetricComplete.complete_of_lower P hP (co.gInf t) c₀ hc₀ hlower

end OpenMetricConvergenceData
end CheegerGromovCompactness
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/Completeness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/InitialMetric.lean ======
section


open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Set Bundle Manifold
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

variable {X : PointedFlowSeq (I := I)}
variable {P : PointedRiemannianManifold (I := I)}
variable {subseq : Nat → Nat}
variable (Φ : PointedCGHMaps (I := I) X P subseq)

namespace OpenMetricConvergenceData

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem gInf_zero_eq
    (R : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted;
      letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    {a b t₀ : Real} (co : OpenMetricConvergenceData (I := I) Φ R bf hsrc htgt a b t₀)
    (hzero : (0 : Real) ∈ Set.Ioo a b)
    (g₀ : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted;
      letI : IsManifold I ∞ P.M := P.smooth;
      SmoothRiemannianMetric I P.M)
    (hconv₀ : letI : TopologicalSpace P.M := P.topology;
      letI : ChartedSpace H P.M := P.charted;
      letI : T2Space P.M := P.t2;
      letI : IsManifold I ∞ P.M := P.smooth;
      letI : SigmaCompactSpace P.M := P.sigmaCompact;
      ∀ (x : P.M) (v w : TangentSpace I x) (ε : Real), 0 < ε →
        ∃ k₀ : Nat, ∀ k : Nat, k₀ ≤ k → ∀ hx : x ∈ Φ.source k,
          |(letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
                sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
                sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) :=
                sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ hsrc htgt k 0).inner ⟨x, hx⟩ v w) -
              g₀.inner x v w| < ε) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : IsManifold I ∞ P.M := P.smooth
    co.gInf 0 = g₀ := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  obtain ⟨n, hzeroN⟩ := RealTimeInterval.mem_openWindow (t₀ := t₀) hzero
  exact DifferentialGeometry.CheegerGromovCompactness.gInf_zero_eq (I := I) Φ R bf hsrc htgt
    (RealTimeInterval.openWindowLeft a t₀ n)
    (RealTimeInterval.openWindowRight b t₀ n)
    (OpenMetricConvergenceData.atWindow Φ co n) hzeroN g₀ hconv₀

end OpenMetricConvergenceData
end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/InitialMetric.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/Existence.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedFlowSeq (I := I)}

theorem exists_complete_smooth_flow_limit_subsequence_of_open_metric_bounds
    (mc : MetricCompactLimit (I := I) (X.atZero (I := I)))
    (Phi : PointedCGHMaps (I := I) X mc.limit mc.subseq)
    (bf : BumpFamily (I := I) Phi)
    (hsrc : SourceIsSigmaCompact (I := I) Phi) (htgt : TargetIsSigmaCompact (I := I) Phi)
    {a b : Real} (hzero_mem : (0 : Real) ∈ Set.Ioo a b)
    (hD : X.D = RealTimeInterval.openInterval a b 0 hzero_mem)
    (cLow : Nat -> Real) (hcLow : forall n, 0 < cLow n)
    (hbound : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      forall n k : Nat, forall t : Real,
        t ∈ RealTimeInterval.openWindow a b 0 n ->
        forall (y : SourceDomain (I := I) Phi k)
          (v : letI : TopologicalSpace (SourceDomain (I := I) Phi k) :=
                sourceDomTop (I := I) Phi k
            letI : ChartedSpace H (SourceDomain (I := I) Phi k) :=
                sourceDomCharted (I := I) Phi k
            TangentSpace I y),
          cLow n * mc.limit.metric.inner (y : mc.limit.M) v v <=
            letI : TopologicalSpace (SourceDomain (I := I) Phi k) :=
              sourceDomTop (I := I) Phi k
            letI : ChartedSpace H (SourceDomain (I := I) Phi k) :=
              sourceDomCharted (I := I) Phi k
            letI : IsManifold I ∞ (SourceDomain (I := I) Phi k) :=
              sourceDomSmooth (I := I) Phi k
            (sourceMetric (I := I) Phi hsrc htgt k t).inner y v v)
    (hcovTail : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      forall n q : Nat, exists C : Real, forall (k : Nat) (t : Real),
        t ∈ RealTimeInterval.openWindow a b 0 n ->
        forall z : mc.limit.M, z ∈ bf.grow k ->
          metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Phi mc.limit.metric bf hsrc htgt k t)
              mc.limit.metric z <= C)
    (hlipTail : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      forall n p : Nat, exists Lt : Real, 0 <= Lt /\
        forall (k : Nat) (s t : Real),
          s ∈ RealTimeInterval.openWindow a b 0 n ->
          t ∈ RealTimeInterval.openWindow a b 0 n ->
          forall q : Nat, q <= p -> forall z : mc.limit.M, z ∈ bf.grow k ->
            metricDerivNorm (I := I) q
              (gSeqExt (I := I) Phi mc.limit.metric bf hsrc htgt k s)
              (gSeqExt (I := I) Phi mc.limit.metric bf hsrc htgt k t)
              mc.limit.metric z <= Lt * |s - t|)
    (hlipSource : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      forall n k : Nat,
        letI : TopologicalSpace (SourceDomain (I := I) Phi k) :=
          sourceDomTop (I := I) Phi k
        letI : ChartedSpace H (SourceDomain (I := I) Phi k) :=
          sourceDomCharted (I := I) Phi k
        letI : T2Space (SourceDomain (I := I) Phi k) :=
          sourceDomT2 (I := I) Phi k
        letI : IsManifold I ∞ (SourceDomain (I := I) Phi k) :=
          sourceDomSmooth (I := I) Phi k
        letI : SigmaCompactSpace (SourceDomain (I := I) Phi k) :=
          sourceDomSigmaOf (I := I) Phi k (hsrc k)
        letI : SigmaCompactSpace ↥(sourceOpen (I := I) Phi k) :=
          sourceDomSigmaOf (I := I) Phi k (hsrc k)
        letI : T2Space ↥(sourceOpen (I := I) Phi k) := sourceDomT2 (I := I) Phi k
        forall C : Set (SourceDomain (I := I) Phi k), IsCompact C -> forall p : Nat,
          exists Ls : Real, 0 <= Ls /\
            forall (s t : Real),
              s ∈ RealTimeInterval.openWindow a b 0 n ->
              t ∈ RealTimeInterval.openWindow a b 0 n ->
              forall q : Nat, q <= p ->
                forall y : SourceDomain (I := I) Phi k, y ∈ C ->
                  metricDerivNorm (I := I) q
                    (sourceMetric (I := I) Phi hsrc htgt k s)
                    (sourceMetric (I := I) Phi hsrc htgt k t)
                    (sourceMetricRestriction (I := I) Phi mc.limit.metric k) y <=
                      Ls * |s - t|)
    (hcp : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      forall K : Set mc.limit.M, IsCompact K -> forall eps : Real, 0 < eps ->
        exists k0 : Nat, forall k : Nat, k0 <= k -> K ⊆ Phi.source k /\
          (letI : TopologicalSpace (SourceDomain (I := I) Phi k) :=
              sourceDomTop (I := I) Phi k
           letI : ChartedSpace H (SourceDomain (I := I) Phi k) :=
              sourceDomCharted (I := I) Phi k
           letI : T2Space (SourceDomain (I := I) Phi k) := sourceDomT2 (I := I) Phi k
           letI : IsManifold I ∞ (SourceDomain (I := I) Phi k) :=
              sourceDomSmooth (I := I) Phi k
           letI : SigmaCompactSpace (SourceDomain (I := I) Phi k) :=
              sourceDomSigmaOf (I := I) Phi k (hsrc k)
           metricDerivNormSupOn (I := I) (sourceCompactSet (I := I) Phi k K) 0
             (sourceMetric (I := I) Phi hsrc htgt k 0)
             (sourceMetricRestriction (I := I) Phi (k := k) mc.limit.metric)
             (sourceMetricRestriction (I := I) Phi mc.limit.metric k) < eps)) :
    exists d : SmoothFlowLimitSubsequence (I := I) X mc,
      forall t : Real, t ∈ X.D.carrier ->
        MetricComplete (I := I) (d.limit.L.atTime (I := I) t) := by
  let : TopologicalSpace mc.limit.M := mc.limit.topology
  let : ChartedSpace H mc.limit.M := mc.limit.charted
  let : T2Space mc.limit.M := mc.limit.t2
  let : IsManifold I ∞ mc.limit.M := mc.limit.smooth
  let : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
  let : IsManifold I 1 mc.limit.M :=
    IsManifold.of_le (I := I) (M := mc.limit.M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) <= ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) mc.limit.M := by
    change IsManifold I ∞ mc.limit.M
    infer_instance
  obtain ⟨co⟩ := exists_openMetricConvergenceData_of_bounds (I := I) (Φ := Phi)
    (R := mc.limit.metric) (bf := bf) (hsrc := hsrc) (htgt := htgt)
    hzero_mem cLow hcLow hbound hcovTail hlipTail hlipSource
  have hsol := OpenMetricConvergenceData.isSolution (I := I) (Φ := Phi)
    hzero_mem hD co cLow hcLow hbound hcovTail
  have hzero : co.gInf 0 = mc.limit.metric :=
    OpenMetricConvergenceData.gInf_zero_eq (I := I) Phi mc.limit.metric bf hsrc htgt co
      hzero_mem mc.limit.metric
      (conv0_of_cp (I := I) Phi mc.limit.metric hsrc htgt mc.limit.metric hcp)
  let L := flowOfMetric (I := I) X.D mc.limit co.gInf hsol
  have hL0 : L.atTime (I := I) 0 = mc.limit :=
    flowOfMetric_atTime (I := I) X.D mc.limit co.gInf hsol 0 hzero
  have hscalarRaw := OpenMetricConvergenceData.scalar_convergence (I := I) (Φ := Phi)
    hzero_mem hD co cLow hcLow hbound hcovTail
  have hricciRaw := OpenMetricConvergenceData.ricci_convergence (I := I) (Φ := Phi)
    hzero_mem hD co cLow hcLow hbound hcovTail
  have hricRaw := OpenMetricConvergenceData.ricNorm_convergence (I := I) (Φ := Phi)
    hzero_mem hD co cLow hcLow hbound hcovTail
  have map_cast {P Q : PointedRiemannianManifold (I := I)}
      {s : Nat -> Nat} (h : P = Q) (maps : PointedCGHMaps (I := I) X Q s)
      (k : Nat) (x : P.M) :
      HEq ((h.symm ▸ maps : PointedCGHMaps (I := I) X P s).map k x)
        (maps.map k (h ▸ x)) := by
    cases h
    rfl
  have hmap (k : Nat) (x : mc.limit.M) :
      (hL0.symm ▸ (Phi.compSubseq co.φ co.strictMono) : PointedCGHMaps (I := I) X
        (L.atTime (I := I) 0) (mc.subseq ∘ co.φ)).map k x =
        (Phi.compSubseq co.φ co.strictMono).map k x := by
    have hx : hL0 ▸ x = x :=
      eq_of_heq ((eqRec_heq
        (φ := fun Q : PointedRiemannianManifold (I := I) => Q.M) hL0) x)
    exact (eq_of_heq (map_cast hL0 (Phi.compSubseq co.φ co.strictMono) k x)).trans
      (congrArg (fun y => (Phi.compSubseq co.φ co.strictMono).map k y) hx)
  have scalar : ScalarPullbackTendsto (I := I)
      (hL0.symm ▸ (Phi.compSubseq co.φ co.strictMono) : PointedCGHMaps (I := I) X
        (L.atTime (I := I) 0) (mc.subseq ∘ co.φ)) := by
    unfold ScalarPullbackTendsto FunctionPullbackTendsto
    intro t ht x
    change mc.limit.M at x
    change Filter.Tendsto _ Filter.atTop
      (nhds (metricScalarAt (I := I) (co.gInf t) x))
    refine Filter.Tendsto.congr' (Filter.Eventually.of_forall (fun k => ?_))
      (hscalarRaw t ht x)
    let : TopologicalSpace (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).topology
    let : ChartedSpace H (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).charted
    let : IsManifold I ∞ (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).smooth
    let : SigmaCompactSpace (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).sigmaCompact
    let : T2Space (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).t2
    let : IsManifold I 1 (X.term ((mc.subseq ∘ co.φ) k)).M :=
      IsManifold.of_le (n := ∞)
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    let : IsManifold I ((∞ : WithTop ℕ∞) + 1)
        (X.term ((mc.subseq ∘ co.φ) k)).M := by
      change IsManifold I ∞ (X.term ((mc.subseq ∘ co.φ) k)).M
      infer_instance
    exact congrArg
      (fun y => (X.term ((mc.subseq ∘ co.φ) k)).S.scalar t y) (hmap k x).symm
  have ricciNorm : RicNormPullback (I := I)
      (hL0.symm ▸ (Phi.compSubseq co.φ co.strictMono) : PointedCGHMaps (I := I) X
        (L.atTime (I := I) 0) (mc.subseq ∘ co.φ)) := by
    unfold RicNormPullback FunctionPullbackTendsto
    intro t ht x
    change mc.limit.M at x
    change Filter.Tendsto _ Filter.atTop
      (nhds (normSq0S (I := I) (co.gInf t) x 2
        (metricRicci (I := I) (co.gInf t) x)))
    refine Filter.Tendsto.congr' (Filter.Eventually.of_forall (fun k => ?_))
      (hricRaw t ht x)
    let : TopologicalSpace (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).topology
    let : ChartedSpace H (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).charted
    let : IsManifold I ∞ (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).smooth
    let : SigmaCompactSpace (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).sigmaCompact
    let : T2Space (X.term ((mc.subseq ∘ co.φ) k)).M :=
      (X.term ((mc.subseq ∘ co.φ) k)).t2
    let : IsManifold I 1 (X.term ((mc.subseq ∘ co.φ) k)).M :=
      IsManifold.of_le (n := ∞)
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    let : IsManifold I ((∞ : WithTop ℕ∞) + 1)
        (X.term ((mc.subseq ∘ co.φ) k)).M := by
      change IsManifold I ∞ (X.term ((mc.subseq ∘ co.φ) k)).M
      infer_instance
    exact congrArg
      (fun y => DifferentialGeometry.PDE.RicciFlow.ricciNorm (I := I)
        (X.term ((mc.subseq ∘ co.φ) k)).S t y) (hmap k x).symm
  let d := smoothFlowLimitSubsequenceOfOpenMetricConvergence (I := I) mc L mc.limit rfl hL0 Phi
    mc.limit.metric bf hsrc htgt hzero_mem hD co (fun _ _ => HEq.rfl) scalar
    hricciRaw ricciNorm
  refine ⟨d, ?_⟩
  intro t ht
  have htOpen : t ∈ Set.Ioo a b := by
    simpa only [hD, RealTimeInterval.openInterval] using ht
  have hcExt : forall n : Nat, 0 < min (cLow n) 1 :=
    fun n => lt_min (hcLow n) one_pos
  have hseq : forall (n k : Nat) (s : Real),
      s ∈ RealTimeInterval.openWindow a b 0 n ->
        forall (x : mc.limit.M) (v : TangentSpace I x),
          min (cLow n) 1 * mc.limit.metric.inner x v v <=
            (gSeqExt (I := I) Phi mc.limit.metric bf hsrc htgt (co.φ k) s).inner x v v := by
    intro n k s hs x v
    exact gSeqExt_lower (I := I) Phi mc.limit.metric bf hsrc htgt
      (cLow n) (RealTimeInterval.openWindowLeft a 0 n)
      (RealTimeInterval.openWindowRight b 0 n) (hcLow n)
      (fun j u hu => hbound n j u hu) (co.φ k) s hs x v
  have hcomplete := OpenMetricConvergenceData.complete_at (I := I) Phi mc.limit_complete co
    (fun n => min (cLow n) 1) hcExt hseq htOpen
  have hdL : d.limit.L = L := by
    exact smoothFlowLimitSubsequenceOfOpenMetricConvergence_limit (I := I) mc L mc.limit rfl hL0 Phi
      mc.limit.metric bf hsrc htgt hzero_mem hD co (fun _ _ => HEq.rfl) scalar
      hricciRaw ricciNorm
  rw [hdL]
  change MetricComplete (I := I)
    ({ mc.limit with metric := co.gInf t } : PointedRiemannianManifold (I := I))
  exact hcomplete

end CheegerGromovCompactness
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/Existence.lean ======
