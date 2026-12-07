-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/HalfLineFlowLimit.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/ScalarConvergence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/HalfLineRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineExistence
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.Open.FlowLimit
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.Completeness
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Limits.FlowOfMetric
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Limits.FlowConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.Equation
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Fields.MetricLowerBound
import Submission.DG.Geometry.Metric.Convergence.Curvature.Scalar
import Submission.DG.Topology.UniformConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Limits.Regularity
import Submission.DG.Geometry.Flow.RicciFlow.Extension.Regularity
import Submission.DG.Geometry.Metric.Family.Continuity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/HalfLineFlowLimit.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedFlowSeq (I := I)}
variable {P : PointedRiemannianManifold (I := I)}
variable {subseq : Nat → Nat}
variable (Φ : PointedCGHMaps (I := I) X P subseq)

namespace HalfLineMetricConvergenceData

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem metricComplete
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    (co : HalfLineMetricConvergenceData (I := I) Φ R bf hsrc htgt)
    (hR : MetricComplete (I := I)
      ({ P with metric := R } : PointedRiemannianManifold (I := I)))
    (hcarrier : X.D.carrier ⊆ Set.Iic 0)
    (c : Nat → Real) (hc : ∀ n, 0 < c n)
    (hseq : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : IsManifold I ∞ P.M := P.smooth
      ∀ (n k : Nat) (t : Real), t ∈ Set.Icc (-(n : Real)) 0 →
        ∀ (x : P.M) (v : TangentSpace I x),
          c n * R.inner x v v ≤
            (gSeqExt (I := I) Φ R bf hsrc htgt (co.φ k) t).inner x v v)
    {t : Real} (ht : t ∈ X.D.carrier) :
    MetricComplete (I := I)
      ({ P with metric := co.gInf t } : PointedRiemannianManifold (I := I)) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : IsManifold I ∞ P.M := P.smooth
  obtain ⟨n, hn⟩ : ∃ n : Nat, t ∈ Set.Icc (-(n : Real)) 0 := by
    obtain ⟨n, hn⟩ := exists_nat_ge (-t)
    exact ⟨n, ⟨by linarith, hcarrier ht⟩⟩
  let coN := HalfLineMetricConvergenceData.atWindow Φ co n
  have hlow := (FlowMetricConvergenceData.lower_of (I := I) (Φ := Φ) coN
    (fun k s hs => hseq n k s hs)) t hn
  exact MetricComplete.complete_of_lower (I := I)
    ({ P with metric := R } : PointedRiemannianManifold (I := I)) hR (coN.gInf t) (c n) (hc n)
    hlow

end HalfLineMetricConvergenceData

section HalfLineFlowLimit

variable {Y : PointedFlowSeq (I := I)}

noncomputable def smoothFlowLimitSubsequenceOfHalfLineMetricData
    (mc : MetricCompactLimit (I := I) (Y.atZero (I := I)))
    (L : PointedFlowData (I := I) Y.D)
    (P : PointedRiemannianManifold (I := I))
    (hPlim : P = mc.limit)
    (hPL : L.atTime (I := I) 0 = P)
    (Φ : PointedCGHMaps (I := I) Y P mc.subseq)
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact (I := I) Φ)
    (htgt : TargetIsSigmaCompact (I := I) Φ)
    (co : HalfLineMetricConvergenceData (I := I) Φ R bf hsrc htgt)
    (hcarrier : Y.D.carrier ⊆ Set.Iic 0)
    (hLmetric :
      letI : TopologicalSpace L.M := L.topology
      letI : ChartedSpace H L.M := L.charted
      letI : T2Space L.M := L.t2
      letI : IsManifold I ∞ L.M := L.smooth
      letI : SigmaCompactSpace L.M := L.sigmaCompact
      ∀ t : Real, t ∈ Set.Iic 0 → HEq (L.S.family.metric t) (co.gInf t))
    (scalar : ScalarPullbackTendsto (I := I)
      (hPL.symm ▸ (Φ.compSubseq co.φ co.strictMono) :
        PointedCGHMaps (I := I) Y (L.atTime 0) (mc.subseq ∘ co.φ)))
    (ricci : MetricRicciPullbackTendsto (I := I)
      (Φ.compSubseq co.φ co.strictMono) co.gInf)
    (ricciNorm : RicNormPullback (I := I)
      (hPL.symm ▸ (Φ.compSubseq co.φ co.strictMono) :
        PointedCGHMaps (I := I) Y (L.atTime 0) (mc.subseq ∘ co.φ))) :
    SmoothFlowLimitSubsequence (I := I) Y mc := by
  have hL0 : L.atTime (I := I) 0 = mc.limit := hPL.trans hPlim
  subst hPL
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : T2Space L.M := L.t2
  letI : IsManifold I ∞ L.M := L.smooth
  letI : SigmaCompactSpace L.M := L.sigmaCompact
  letI : TopologicalSpace (L.atTime 0).M := L.topology
  letI : ChartedSpace H (L.atTime 0).M := L.charted
  letI : T2Space (L.atTime 0).M := L.t2
  letI : IsManifold I ∞ (L.atTime 0).M := L.smooth
  letI : SigmaCompactSpace (L.atTime 0).M := L.sigmaCompact
  have hLm : ∀ t : Real, t ∈ Set.Iic 0 → L.S.family.metric t = co.gInf t :=
    fun t ht => eq_of_heq (hLmetric t ht)
  have hmetricRaw : MetricInnerPullbackTendsto (I := I)
      (Φ.compSubseq co.φ co.strictMono) co.gInf :=
    HalfLineMetricConvergenceData.metric_convergence (I := I) Φ co hcarrier
  have hmetric : MetricPullbackTendsto (I := I) (Φ.compSubseq co.φ co.strictMono) :=
    MetricInnerPullbackTendsto.congr_metric (I := I)
      (fun t ht => (hLm t (hcarrier ht)).symm) hmetricRaw
  have hscalar : ScalarPullbackTendsto (I := I) (Φ.compSubseq co.φ co.strictMono) := scalar
  have hricci : RicciPullbackTendsto (I := I) (Φ.compSubseq co.φ co.strictMono) :=
    MetricRicciPullbackTendsto.congr_metric (I := I)
      (fun t ht => (hLm t (hcarrier ht)).symm) ricci
  have hricciNorm : RicNormPullback (I := I) (Φ.compSubseq co.φ co.strictMono) := ricciNorm
  set mc' := mc.compSubseq co.φ co.strictMono with hmc'
  set Φ' := (Φ).compSubseq co.φ co.strictMono with hΦ'
  refine ⟨co.φ, co.strictMono, ?_⟩
  change SmoothFlowLimitAlongMetricSubsequence (I := I) Y mc'
  refine
    { L := L
      atTime_zero := by simpa [mc'] using hL0
      maps := Φ'
      metric := hmetric
      scalar := hscalar
      ricci := hricci
      ricciNorm := hricciNorm
      source_sigmaCompact := ?_
      target_sigmaCompact := ?_
      refMetric := ?_
      convergence := ?_ }
  · intro k
    exact Geometry.isSigmaCompact_of_isOpen I (PointedCGHMaps.source_open (I := I) Φ' k)
  · intro k
    let : TopologicalSpace (Y.term (mc'.subseq k)).M := (Y.term (mc'.subseq k)).topology
    let : ChartedSpace H (Y.term (mc'.subseq k)).M := (Y.term (mc'.subseq k)).charted
    let : SigmaCompactSpace (Y.term (mc'.subseq k)).M := (Y.term (mc'.subseq k)).sigmaCompact
    exact Geometry.isSigmaCompact_of_isOpen I (PointedCGHMaps.target_open (I := I) Φ' k)
  · intro k
    exact fun _ => sourceMetricRestriction (I := I) Φ' R k
  · intro K hK p a b hab ε hε
    by_cases hle : a ≤ b
    · have hb0 : b ≤ 0 := hcarrier (hab ⟨hle, le_rfl⟩)
      obtain ⟨n, hn⟩ := exists_nat_ge (-a)
      have hna : -(n : Real) ≤ a := by linarith
      have hsub' : Set.Icc a b ⊆ Set.Icc (-(n : Real)) 0 :=
        fun t ht => ⟨hna.trans ht.1, ht.2.trans hb0⟩
      have hLmN : ∀ t : Real, t ∈ Set.Icc (-(n : Real)) 0 →
          L.S.family.metric t = co.gInf t :=
        fun t ht => hLm t ht.2
      have hbridge := ofRP_supOn_convergence (I := I) Φ R bf hsrc htgt (-(n : Real)) 0
        (HalfLineMetricConvergenceData.atWindow Φ co n) (L.S.family.metric) hLmN K hK p ε hε
      obtain ⟨k0, hk0⟩ := hbridge
      exact ⟨k0, fun k hk t ht => hk0 k hk t (hsub' ht)⟩
    · exact ⟨0, fun _ _ t ht => absurd (ht.1.trans ht.2) hle⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem smoothFlowLimitSubsequenceOfHalfLineMetricData_limit
    (mc : MetricCompactLimit (I := I) (Y.atZero (I := I)))
    (L : PointedFlowData (I := I) Y.D)
    (P : PointedRiemannianManifold (I := I))
    (hPlim : P = mc.limit)
    (hPL : L.atTime (I := I) 0 = P)
    (Φ : PointedCGHMaps (I := I) Y P mc.subseq)
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact (I := I) Φ)
    (htgt : TargetIsSigmaCompact (I := I) Φ)
    (co : HalfLineMetricConvergenceData (I := I) Φ R bf hsrc htgt)
    (hcarrier : Y.D.carrier ⊆ Set.Iic 0)
    (hLmetric :
      letI : TopologicalSpace L.M := L.topology
      letI : ChartedSpace H L.M := L.charted
      letI : T2Space L.M := L.t2
      letI : IsManifold I ∞ L.M := L.smooth
      letI : SigmaCompactSpace L.M := L.sigmaCompact
      ∀ t : Real, t ∈ Set.Iic 0 → HEq (L.S.family.metric t) (co.gInf t))
    (scalar : ScalarPullbackTendsto (I := I)
      (hPL.symm ▸ (Φ.compSubseq co.φ co.strictMono) :
        PointedCGHMaps (I := I) Y (L.atTime 0) (mc.subseq ∘ co.φ)))
    (ricci : MetricRicciPullbackTendsto (I := I)
      (Φ.compSubseq co.φ co.strictMono) co.gInf)
    (ricciNorm : RicNormPullback (I := I)
      (hPL.symm ▸ (Φ.compSubseq co.φ co.strictMono) :
        PointedCGHMaps (I := I) Y (L.atTime 0) (mc.subseq ∘ co.φ))) :
    (smoothFlowLimitSubsequenceOfHalfLineMetricData (I := I) mc L P hPlim hPL Φ R bf hsrc htgt co
      hcarrier hLmetric scalar ricci ricciNorm).limit.L = L := by
  cases hPL
  rfl

theorem exists_complete_smooth_flow_limit_subsequence_of_halfLine_metric_bounds
    (mc : MetricCompactLimit (I := I) (Y.atZero (I := I)))
    (Φ₀ : PointedCGHMaps (I := I) Y mc.limit mc.subseq)
    (R : letI : TopologicalSpace mc.limit.M := mc.limit.topology
      letI : ChartedSpace H mc.limit.M := mc.limit.charted
      letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      SmoothRiemannianMetric I mc.limit.M)
    (bf : BumpFamily (I := I) Φ₀) (hsrc : SourceIsSigmaCompact (I := I) Φ₀)
    (htgt : TargetIsSigmaCompact (I := I) Φ₀)
    (co : HalfLineMetricConvergenceData (I := I) Φ₀ R bf hsrc htgt)
    (hsol : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I 1 mc.limit.M :=
          IsManifold.of_le (I := I) (M := mc.limit.M) (n := ∞)
            (by decide : (1 : WithTop ℕ∞) ≤ ∞)
        letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) mc.limit.M := by
          change IsManifold I ∞ mc.limit.M
          infer_instance
        DifferentialGeometry.PDE.RicciFlow.IsSolutionOn (I := I)
          ({ base := { metric := co.gInf } } :
            DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := I) (M := mc.limit.M) Y.D))
    (hzero : co.gInf 0 = mc.limit.metric)
    (hR : MetricComplete (I := I)
      ({ mc.limit with metric := R } : PointedRiemannianManifold (I := I)))
    (cLow : Nat → Real) (hcLow : ∀ n, 0 < cLow n)
    (hbound : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      ∀ n k : Nat, ∀ t : Real, t ∈ Set.Icc (-(n : Real)) 0 →
        ∀ (y : SourceDomain (I := I) Φ₀ k)
          (v : letI : TopologicalSpace (SourceDomain (I := I) Φ₀ k) :=
                sourceDomTop (I := I) Φ₀ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ₀ k) :=
                sourceDomCharted (I := I) Φ₀ k
            TangentSpace I y),
          cLow n * R.inner (y : mc.limit.M) v v ≤
            letI : TopologicalSpace (SourceDomain (I := I) Φ₀ k) :=
              sourceDomTop (I := I) Φ₀ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ₀ k) :=
              sourceDomCharted (I := I) Φ₀ k
            letI : IsManifold I ∞ (SourceDomain (I := I) Φ₀ k) :=
              sourceDomSmooth (I := I) Φ₀ k
            (sourceMetric (I := I) Φ₀ hsrc htgt k t).inner y v v)
    (hcovTail : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      ∀ n q : Nat, ∃ C : Real, ∀ (k : Nat) (t : Real), t ∈ Set.Icc (-(n : Real)) 0 →
        ∀ z : mc.limit.M, z ∈ bf.grow k →
          metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Φ₀ R bf hsrc htgt k t) R z ≤ C)
    (hcarrier : Y.D.carrier ⊆ Set.Iic 0) :
    ∃ d : SmoothFlowLimitSubsequence (I := I) Y mc,
      ∀ t ∈ Y.D.carrier, MetricComplete (I := I) (d.limit.L.atTime (I := I) t) := by
  let : TopologicalSpace mc.limit.M := mc.limit.topology
  let : ChartedSpace H mc.limit.M := mc.limit.charted
  let : T2Space mc.limit.M := mc.limit.t2
  let : IsManifold I ∞ mc.limit.M := mc.limit.smooth
  let : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
  let : IsManifold I 1 mc.limit.M :=
    IsManifold.of_le (I := I) (M := mc.limit.M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) mc.limit.M := by
    change IsManifold I ∞ mc.limit.M
    infer_instance
  let L := flowOfMetric (I := I) Y.D mc.limit co.gInf hsol
  have hL0 : L.atTime (I := I) 0 = mc.limit :=
    flowOfMetric_atTime (I := I) Y.D mc.limit co.gInf hsol 0 hzero
  have hseq : ∀ (n k : Nat) (t : Real), t ∈ Set.Icc (-(n : Real)) 0 →
      ∀ (x : mc.limit.M) (v : TangentSpace I x),
        min (cLow n) 1 * R.inner x v v ≤
          (gSeqExt (I := I) Φ₀ R bf hsrc htgt (co.φ k) t).inner x v v := by
    intro n k t ht x v
    exact gSeqExt_lower (I := I) Φ₀ R bf hsrc htgt (cLow n) (-(n : Real)) 0 (hcLow n)
      (fun j u hu => hbound n j u hu) (co.φ k) t ht x v
  have map_cast {P Q : PointedRiemannianManifold (I := I)}
      {s : Nat → Nat} (h : P = Q) (maps : PointedCGHMaps (I := I) Y Q s)
      (k : Nat) (x : P.M) :
      HEq ((h.symm ▸ maps : PointedCGHMaps (I := I) Y P s).map k x)
        (maps.map k (h ▸ x)) := by
    cases h
    rfl
  have hmap (k : Nat) (x : mc.limit.M) :
      (hL0.symm ▸ (Φ₀.compSubseq co.φ co.strictMono) : PointedCGHMaps (I := I) Y
        (L.atTime (I := I) 0) (mc.subseq ∘ co.φ)).map k x =
        (Φ₀.compSubseq co.φ co.strictMono).map k x := by
    have hx : hL0 ▸ x = x :=
      eq_of_heq ((eqRec_heq
        (φ := fun Q : PointedRiemannianManifold (I := I) => Q.M) hL0) x)
    exact (eq_of_heq (map_cast hL0 (Φ₀.compSubseq co.φ co.strictMono) k x)).trans
      (congrArg (fun y => (Φ₀.compSubseq co.φ co.strictMono).map k y) hx)
  have hscalarRaw := HalfLineMetricConvergenceData.scalar_convergence (I := I) Φ₀
    cLow hcLow hbound hcovTail co hcarrier
  have hricciRaw := HalfLineMetricConvergenceData.ricci_convergence (I := I) Φ₀
    cLow hcLow hbound hcovTail co hcarrier
  have hricRaw := HalfLineMetricConvergenceData.ricNorm_convergence (I := I) Φ₀
    cLow hcLow hbound hcovTail co hcarrier
  have scalar : ScalarPullbackTendsto (I := I)
      (hL0.symm ▸ (Φ₀.compSubseq co.φ co.strictMono) : PointedCGHMaps (I := I) Y
        (L.atTime (I := I) 0) (mc.subseq ∘ co.φ)) := by
    unfold ScalarPullbackTendsto FunctionPullbackTendsto
    intro t ht x
    change mc.limit.M at x
    change Filter.Tendsto _ Filter.atTop
      (nhds (metricScalarAt (I := I) (co.gInf t) x))
    refine Filter.Tendsto.congr' (Filter.Eventually.of_forall (fun k => ?_))
      (hscalarRaw t ht x)
    let : TopologicalSpace (Y.term ((mc.subseq ∘ co.φ) k)).M :=
      (Y.term ((mc.subseq ∘ co.φ) k)).topology
    let : ChartedSpace H (Y.term ((mc.subseq ∘ co.φ) k)).M :=
      (Y.term ((mc.subseq ∘ co.φ) k)).charted
    let : IsManifold I ∞ (Y.term ((mc.subseq ∘ co.φ) k)).M :=
      (Y.term ((mc.subseq ∘ co.φ) k)).smooth
    let : SigmaCompactSpace (Y.term ((mc.subseq ∘ co.φ) k)).M :=
      (Y.term ((mc.subseq ∘ co.φ) k)).sigmaCompact
    let : T2Space (Y.term ((mc.subseq ∘ co.φ) k)).M :=
      (Y.term ((mc.subseq ∘ co.φ) k)).t2
    let : IsManifold I 1 (Y.term ((mc.subseq ∘ co.φ) k)).M :=
      IsManifold.of_le (n := ∞)
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    let : IsManifold I ((∞ : WithTop ℕ∞) + 1)
        (Y.term ((mc.subseq ∘ co.φ) k)).M := by
      change IsManifold I ∞ (Y.term ((mc.subseq ∘ co.φ) k)).M
      infer_instance
    exact congrArg
      (fun y => (Y.term ((mc.subseq ∘ co.φ) k)).S.scalar t y) (hmap k x).symm
  have ricciNorm : RicNormPullback (I := I)
      (hL0.symm ▸ (Φ₀.compSubseq co.φ co.strictMono) : PointedCGHMaps (I := I) Y
        (L.atTime (I := I) 0) (mc.subseq ∘ co.φ)) := by
    unfold RicNormPullback FunctionPullbackTendsto
    intro t ht x
    change mc.limit.M at x
    change Filter.Tendsto _ Filter.atTop
      (nhds (normSq0S (I := I) (co.gInf t) x 2
        (metricRicci (I := I) (co.gInf t) x)))
    refine Filter.Tendsto.congr' (Filter.Eventually.of_forall (fun k => ?_))
      (hricRaw t ht x)
    let : TopologicalSpace (Y.term ((mc.subseq ∘ co.φ) k)).M :=
      (Y.term ((mc.subseq ∘ co.φ) k)).topology
    let : ChartedSpace H (Y.term ((mc.subseq ∘ co.φ) k)).M :=
      (Y.term ((mc.subseq ∘ co.φ) k)).charted
    let : IsManifold I ∞ (Y.term ((mc.subseq ∘ co.φ) k)).M :=
      (Y.term ((mc.subseq ∘ co.φ) k)).smooth
    let : SigmaCompactSpace (Y.term ((mc.subseq ∘ co.φ) k)).M :=
      (Y.term ((mc.subseq ∘ co.φ) k)).sigmaCompact
    let : T2Space (Y.term ((mc.subseq ∘ co.φ) k)).M :=
      (Y.term ((mc.subseq ∘ co.φ) k)).t2
    let : IsManifold I 1 (Y.term ((mc.subseq ∘ co.φ) k)).M :=
      IsManifold.of_le (n := ∞)
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    let : IsManifold I ((∞ : WithTop ℕ∞) + 1)
        (Y.term ((mc.subseq ∘ co.φ) k)).M := by
      change IsManifold I ∞ (Y.term ((mc.subseq ∘ co.φ) k)).M
      infer_instance
    exact congrArg
      (fun y => DifferentialGeometry.PDE.RicciFlow.ricciNorm (I := I)
        (Y.term ((mc.subseq ∘ co.φ) k)).S t y) (hmap k x).symm
  refine ⟨smoothFlowLimitSubsequenceOfHalfLineMetricData (I := I) mc L mc.limit rfl hL0 Φ₀ R
    bf hsrc htgt co hcarrier (fun _ _ => HEq.rfl) scalar hricciRaw ricciNorm, ?_⟩
  intro t ht
  rw [smoothFlowLimitSubsequenceOfHalfLineMetricData_limit (I := I) mc L mc.limit rfl hL0 Φ₀ R
    bf hsrc htgt co hcarrier (fun _ _ => HEq.rfl) scalar hricciRaw ricciNorm]
  change MetricComplete (I := I)
    ({ mc.limit with metric := co.gInf t } : PointedRiemannianManifold (I := I))
  exact HalfLineMetricConvergenceData.metricComplete (I := I) Φ₀ co hR hcarrier
    (fun n => min (cLow n) 1) (fun n => lt_min (hcLow n) one_pos) hseq ht

theorem exists_complete_smooth_flow_limit_subsequence_of_halfLine_regularity
    (mc : MetricCompactLimit (I := I) (Y.atZero (I := I)))
    (Φ₀ : PointedCGHMaps (I := I) Y mc.limit mc.subseq)
    (R : letI : TopologicalSpace mc.limit.M := mc.limit.topology
      letI : ChartedSpace H mc.limit.M := mc.limit.charted
      letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      SmoothRiemannianMetric I mc.limit.M)
    (bf : BumpFamily (I := I) Φ₀) (hsrc : SourceIsSigmaCompact (I := I) Φ₀)
    (htgt : TargetIsSigmaCompact (I := I) Φ₀)
    (co : HalfLineMetricConvergenceData (I := I) Φ₀ R bf hsrc htgt)
    (hzero : co.gInf 0 = mc.limit.metric)
    (hR : MetricComplete (I := I)
      ({ mc.limit with metric := R } : PointedRiemannianManifold (I := I)))
    (cLow : Nat → Real) (hcLow : ∀ n, 0 < cLow n)
    (hbound : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      ∀ n k : Nat, ∀ t : Real, t ∈ Set.Icc (-(n : Real)) 0 →
        ∀ (y : SourceDomain (I := I) Φ₀ k)
          (v : letI : TopologicalSpace (SourceDomain (I := I) Φ₀ k) :=
                sourceDomTop (I := I) Φ₀ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ₀ k) :=
                sourceDomCharted (I := I) Φ₀ k
            TangentSpace I y),
          cLow n * R.inner (y : mc.limit.M) v v ≤
            letI : TopologicalSpace (SourceDomain (I := I) Φ₀ k) :=
              sourceDomTop (I := I) Φ₀ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ₀ k) :=
              sourceDomCharted (I := I) Φ₀ k
            letI : IsManifold I ∞ (SourceDomain (I := I) Φ₀ k) :=
              sourceDomSmooth (I := I) Φ₀ k
            (sourceMetric (I := I) Φ₀ hsrc htgt k t).inner y v v)
    (hcovTail : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      ∀ n q : Nat, ∃ C : Real, ∀ (k : Nat) (t : Real), t ∈ Set.Icc (-(n : Real)) 0 →
        ∀ z : mc.limit.M, z ∈ bf.grow k →
          metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Φ₀ R bf hsrc htgt k t) R z ≤ C)
    (hcarrier : Y.D.carrier ⊆ Set.Iic 0)
    (hregular : Y.D.regular = Set.Iio 0)
    (hsmooth : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I 1 mc.limit.M :=
          IsManifold.of_le (I := I) (M := mc.limit.M) (n := ∞)
            (by decide : (1 : WithTop ℕ∞) ≤ ∞)
        letI : IsManifold I ((∞ : WithTop ℕ∞) + 1) mc.limit.M := by
          change IsManifold I ∞ mc.limit.M
          infer_instance
        MetricFamilySmoothOn (I := I) (M := mc.limit.M) Y.D
          ({ base := { metric := co.gInf } } :
            DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := I)
              (M := mc.limit.M) Y.D).family.metric)
    (hscalarCont : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      ContinuousOn
        (fun q : Real × mc.limit.M => metricScalarAt (I := I) (co.gInf q.1) q.2)
        (Y.D.carrier ×ˢ (Set.univ : Set mc.limit.M)))
    (hscalarTime : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      ∀ t ∈ Y.D.carrier, ∀ x : mc.limit.M,
        DifferentiableWithinAt Real
          (fun s : Real => metricScalarAt (I := I) (co.gInf s) x) Y.D.carrier t)
    (hricciCont : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      tensor0SFamilyContinuousOnSet (I := I) (M := mc.limit.M) 2 Y.D.carrier
        (fun t x => metricRicciAt (I := I) (co.gInf t) x))
    (hrm04Cont : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      tensor0SFamilyContinuousOnSet (I := I) (M := mc.limit.M) 4 Y.D.carrier
        (fun t x => metricRm04At (I := I) (co.gInf t) x)) :
    ∃ d : SmoothFlowLimitSubsequence (I := I) Y mc,
      ∀ t ∈ Y.D.carrier, MetricComplete (I := I) (d.limit.L.atTime (I := I) t) := by
  let : TopologicalSpace mc.limit.M := mc.limit.topology
  let : ChartedSpace H mc.limit.M := mc.limit.charted
  let : T2Space mc.limit.M := mc.limit.t2
  let : IsManifold I ∞ mc.limit.M := mc.limit.smooth
  let : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
  let : IsManifold I 1 mc.limit.M :=
    IsManifold.of_le (I := I) (M := mc.limit.M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) mc.limit.M := by
    change IsManifold I ∞ mc.limit.M
    infer_instance
  have hpde : ∀ t ∈ Y.D.regular, ∀ (x : mc.limit.M) (v w : TangentSpace I x),
      HasDerivAt (fun s : Real => (co.gInf s).inner x v w)
        ((-2 : Real) * ricciTensor (I := I) (co.gInf t) x v w) t := by
    intro t ht x v w
    have htneg : t < 0 := by
      simpa only [hregular, Set.mem_Iio] using ht
    exact HalfLineMetricConvergenceData.gInf_pde (I := I) Φ₀ co cLow hcLow hbound hcovTail
      (fun s hs => by simpa only [hregular] using hs) ht htneg x v w
  have hsol : DifferentialGeometry.PDE.RicciFlow.IsSolutionOn (I := I)
      ({ base := { metric := co.gInf } } :
        DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := I) (M := mc.limit.M) Y.D) :=
    DifferentialGeometry.PDE.RicciFlow.isSolutionOn_of_regularity (I := I) co.gInf hsmooth hpde
      hscalarCont hscalarTime hricciCont hrm04Cont
  exact exists_complete_smooth_flow_limit_subsequence_of_halfLine_metric_bounds (I := I) mc Φ₀ R
    bf hsrc htgt co hsol hzero hR cLow hcLow hbound hcovTail hcarrier

end HalfLineFlowLimit

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/HalfLineFlowLimit.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/ScalarConvergence.lean ======
section


open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set Bundle Manifold Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {X : PointedFlowSeq (I := I)}
variable {P : PointedRiemannianManifold (I := I)}
variable {subseq : ℕ → ℕ}
variable (Φ : PointedCGHMaps (I := I) X P subseq)

theorem FlowMetricConvergenceData.tendstoUniformlyOn_scalar
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (beta psi : ℝ) (cLow : ℝ) (hcLow : 0 < cLow)
    (hbound : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : IsManifold I ∞ P.M := P.smooth
      ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc beta psi →
        ∀ (y : SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
              sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
              sourceDomCharted (I := I) Φ k
            TangentSpace I y),
          cLow * R.inner (y : P.M) v v ≤
            letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
              sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
              sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) :=
              sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ hsrc htgt k t).inner y v v)
    (hcovTail : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : T2Space P.M := P.t2
        letI : IsManifold I ∞ P.M := P.smooth
        letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ q : ℕ, q ≤ 2 → ∃ C : ℝ, ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc beta psi →
        ∀ z : P.M, z ∈ bf.grow k →
          metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Φ R bf hsrc htgt k t) R z ≤ C)
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc htgt beta psi)
    (K : Set P.M)
    (hK : letI : TopologicalSpace P.M := P.topology; IsCompact K) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    TendstoUniformlyOn
      (fun k (q : ℝ × P.M) ↦
        letI : TopologicalSpace (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).topology
        letI : ChartedSpace H (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).charted
        letI : IsManifold I ∞ (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).smooth
        letI : SigmaCompactSpace (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).sigmaCompact
        letI : T2Space (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).t2
        (X.term ((subseq ∘ co.φ) k)).S.scalar q.1 (Φ.map (co.φ k) q.2))
      (fun q ↦ metricScalarAt (I := I) (co.gInf q.1) q.2)
      atTop (Icc beta psi ×ˢ K) := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let lam : ℝ := min cLow 1
  have hlam : 0 < lam := by
    simpa only [lam] using lt_min hcLow one_pos
  have hlowSeq : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc beta psi →
      ∀ (x : P.M) (v : TangentSpace I x),
        lam * R.inner x v v ≤
          (gSeqExt (I := I) Φ R bf hsrc htgt (co.φ k) t).inner x v v := by
    intro k t ht x v
    simpa only [lam] using
      gSeqExt_lower (I := I) Φ R bf hsrc htgt cLow beta psi hcLow hbound
        (co.φ k) t ht x v
  have hlowInf : ∀ (t : ℝ), t ∈ Set.Icc beta psi →
      ∀ (x : P.M) (v : TangentSpace I x),
        lam * R.inner x v v ≤ (co.gInf t).inner x v v :=
    FlowMetricConvergenceData.lower_of (I := I) (Φ := Φ) co hlowSeq
  choose C hC using hcovTail
  let Cmax : ℝ := max (C 0 (by omega)) (max (C 1 (by omega)) (C 2 le_rfl))
  let B0 : ℝ := max 0 (Cmax + 1)
  have hCmax : ∀ (a : ℕ) (ha : a ≤ 2), C a ha ≤ Cmax := by
    intro a ha
    interval_cases a <;> simp only [Cmax, le_max_iff] <;> aesop
  obtain ⟨kgrow, hkgrow⟩ := bf.grow_cover K hK
  have hbddSeqC : ∀ (k : ℕ), kgrow ≤ k → ∀ (t : ℝ),
      t ∈ Set.Icc beta psi → ∀ (x : P.M), x ∈ K →
        ∀ (a : ℕ) (ha : a ≤ 2),
          metricCovDerivNorm (I := I) a
            (gSeqExt (I := I) Φ R bf hsrc htgt (co.φ k) t) R x ≤ C a ha := by
    intro k hk t ht x hx a ha
    exact hC a ha (co.φ k) t ht x
      (hkgrow (co.φ k) (hk.trans (co.strictMono.id_le k)) hx)
  have hbddSeq : ∀ (k : ℕ), kgrow ≤ k → ∀ (t : ℝ),
      t ∈ Set.Icc beta psi → ∀ (x : P.M), x ∈ K →
        ∀ a : ℕ, a ≤ 2 →
          metricCovDerivNorm (I := I) a
            (gSeqExt (I := I) Φ R bf hsrc htgt (co.φ k) t) R x ≤ B0 := by
    intro k hk t ht x hx a ha
    exact (hbddSeqC k hk t ht x hx a ha).trans
      ((hCmax a ha).trans
        ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)))
  obtain ⟨kconv, hkconv⟩ := co.convergence K hK 2 1 one_pos
  let kbase : ℕ := max kgrow kconv
  have hkbaseGrow : kgrow ≤ kbase := le_max_left _ _
  have hkbaseConv : kconv ≤ kbase := le_max_right _ _
  have hbddInf : ∀ (t : ℝ), t ∈ Set.Icc beta psi →
      ∀ (x : P.M), x ∈ K → ∀ a : ℕ, a ≤ 2 →
        metricCovDerivNorm (I := I) a (co.gInf t) R x ≤ B0 := by
    intro t ht x hx a ha
    have hdiff : metricDerivNorm (I := I) a (co.gInf t)
        (gSeqExt (I := I) Φ R bf hsrc htgt (co.φ kbase) t) R x < 1 := by
      rw [metricDerivNorm_symm (I := I) a (co.gInf t)
        (gSeqExt (I := I) Φ R bf hsrc htgt (co.φ kbase) t) R x]
      exact (derivNorm_le_sup (I := I) hK ha
        (gSeqExt (I := I) Φ R bf hsrc htgt (co.φ kbase) t) (co.gInf t) R hx).trans_lt
          (hkconv kbase hkbaseConv t ht)
    have htri := covNorm_le_add (I := I) a (co.gInf t)
      (gSeqExt (I := I) Φ R bf hsrc htgt (co.φ kbase) t) R x
    calc
      metricCovDerivNorm (I := I) a (co.gInf t) R x
          ≤ metricCovDerivNorm (I := I) a
              (gSeqExt (I := I) Φ R bf hsrc htgt (co.φ kbase) t) R x +
            metricDerivNorm (I := I) a (co.gInf t)
              (gSeqExt (I := I) Φ R bf hsrc htgt (co.φ kbase) t) R x := htri
      _ ≤ Cmax + 1 := add_le_add
        ((hbddSeqC kbase hkbaseGrow t ht x hx a ha).trans (hCmax a ha)) hdiff.le
      _ ≤ B0 := le_max_right _ _
  obtain ⟨Csc, hCsc, hscalar⟩ :=
    exists_abs_metricScalarAt_sub_le (I := I) R hK lam B0 hlam
  rw [Metric.tendstoUniformlyOn_iff]
  intro epsilon hepsilon
  let den : ℝ := 3 * Csc + 1
  have hden : 0 < den := by
    dsimp only [den]
    nlinarith
  let delta : ℝ := epsilon / den
  have hdelta : 0 < delta := div_pos hepsilon hden
  obtain ⟨kdelta, hkdelta⟩ := co.convergence K hK 2 delta hdelta
  filter_upwards [eventually_ge_atTop (max kgrow kdelta)] with k hk
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have hkGrow : kgrow ≤ k := (le_max_left _ _).trans hk
  have hkDelta : kdelta ≤ k := (le_max_right _ _).trans hk
  let u := gSeqExt (I := I) Φ R bf hsrc htgt (co.φ k) t
  let rho := metricDerivNormSupOn (I := I) K 2 u (co.gInf t) R
  have hrho : rho < delta := by
    simpa only [rho, u] using hkdelta k hkDelta t ht
  have hsum :
      (∑ q ∈ Finset.range 3, metricDerivNorm (I := I) q u (co.gInf t) R x) ≤
        3 * rho := by
    calc
      (∑ q ∈ Finset.range 3, metricDerivNorm (I := I) q u (co.gInf t) R x)
          ≤ ∑ _q ∈ Finset.range 3, rho := by
            exact Finset.sum_le_sum fun q hq ↦
              derivNorm_le_sup (I := I) hK
                (Nat.le_of_lt_succ (Finset.mem_range.1 hq)) u (co.gInf t) R hx
      _ = 3 * rho := by norm_num
  have hlocal := hscalar u (co.gInf t)
    (fun y _hy xi ↦ hlowSeq k t ht y xi)
    (fun y _hy xi ↦ hlowInf t ht y xi)
    (fun y hy a ha ↦ hbddSeq k hkGrow t ht y hy a ha)
    (fun y hy a ha ↦ hbddInf t ht y hy a ha) x hx
  have hdeltaEq : delta * den = epsilon := by
    dsimp only [delta]
    exact div_mul_cancel₀ epsilon (ne_of_gt hden)
  have hprod : Csc * (3 * rho) < epsilon := by
    have hmul : 3 * Csc * rho < 3 * Csc * delta :=
      mul_lt_mul_of_pos_left hrho (mul_pos (by norm_num) hCsc)
    dsimp only [den] at hdeltaEq
    nlinarith
  have hmetric :
      |metricScalarAt (I := I) u x - metricScalarAt (I := I) (co.gInf t) x| < epsilon :=
    (hlocal.trans (mul_le_mul_of_nonneg_left hsum hCsc.le)).trans_lt hprod
  have hxgrow : x ∈ bf.grow (co.φ k) :=
    hkgrow (co.φ k) (hkGrow.trans (co.strictMono.id_le k)) hx
  dsimp only [u] at hmetric
  rw [gSeqExt_scalar (I := I) Φ R bf hsrc htgt (co.φ k) t x hxgrow] at hmetric
  simpa only [Function.comp_apply, Real.dist_eq, abs_sub_comm] using hmetric

theorem FlowMetricConvergenceData.continuousOn_scalar
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (beta psi : ℝ) (cLow : ℝ) (hcLow : 0 < cLow)
    (hbound : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : IsManifold I ∞ P.M := P.smooth
      ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc beta psi →
        ∀ (y : SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
              sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
              sourceDomCharted (I := I) Φ k
            TangentSpace I y),
          cLow * R.inner (y : P.M) v v ≤
            letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
              sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
              sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) :=
              sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ hsrc htgt k t).inner y v v)
    (hcovTail : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : T2Space P.M := P.t2
        letI : IsManifold I ∞ P.M := P.smooth
        letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ q : ℕ, q ≤ 2 → ∃ C : ℝ, ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc beta psi →
        ∀ z : P.M, z ∈ bf.grow k →
          metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Φ R bf hsrc htgt k t) R z ≤ C)
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc htgt beta psi)
    (K : Set P.M)
    (hK : letI : TopologicalSpace P.M := P.topology; IsCompact K)
    (htime : Icc beta psi ⊆ X.D.carrier) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    ContinuousOn
      (fun q : ℝ × P.M => metricScalarAt (I := I) (co.gInf q.1) q.2)
      (Icc beta psi ×ˢ K) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let scalarSeq : ℕ → ℝ × P.M → ℝ := fun k q ↦
    let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).topology
    let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).charted
    let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).smooth
    let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).sigmaCompact
    let : T2Space (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).t2
    (X.term (subseq (co.φ k))).S.scalar q.1 (Φ.map (co.φ k) q.2)
  let scalarLim : ℝ × P.M → ℝ := fun q ↦
    metricScalarAt (I := I) (co.gInf q.1) q.2
  let S : Set (ℝ × P.M) := Set.Icc beta psi ×ˢ K
  have hscalar : TendstoUniformlyOn scalarSeq scalarLim atTop S :=
    co.tendstoUniformlyOn_scalar Φ R bf hsrc htgt beta psi cLow hcLow hbound hcovTail K hK
  obtain ⟨kgrow, hkgrow⟩ := bf.grow_cover K hK
  have hscalarCont : ∀ᶠ k in Filter.atTop,
      ContinuousOn (scalarSeq k) S := by
    filter_upwards [Filter.eventually_ge_atTop kgrow] with k hk
    let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).topology
    let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).charted
    let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).smooth
    let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).sigmaCompact
    let : T2Space (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).t2
    have hKsrc : K ⊆ Φ.source (co.φ k) := fun x hx ↦
      bf.grow_subset (co.φ k)
        (hkgrow (co.φ k) (hk.trans (co.strictMono.id_le k)) hx)
    have hmap : ContinuousOn (fun x : P.M ↦ Φ.map (co.φ k) x) K := by
      simpa only [PointedCGHMaps.map] using
        (Φ.partialDiffeomorph (co.φ k)).contMDiffOn_toFun.continuousOn.mono hKsrc
    have hpair : ContinuousOn
        (fun q : ℝ × P.M ↦ (q.1, Φ.map (co.φ k) q.2)) S :=
      continuousOn_fst.prodMk
        (hmap.comp continuousOn_snd (fun _ hq ↦ hq.2))
    have hmaps : MapsTo
        (fun q : ℝ × P.M ↦ (q.1, Φ.map (co.φ k) q.2)) S
        (X.D.carrier ×ˢ (Set.univ : Set (X.term (subseq (co.φ k))).M)) :=
      fun _ hq ↦ ⟨htime hq.1, Set.mem_univ _⟩
    simpa only [scalarSeq, Function.comp_def] using
      (X.term (subseq (co.φ k))).isSolution.scalarCont.comp hpair hmaps
  exact hscalar.continuousOn hscalarCont.frequently

theorem FlowMetricConvergenceData.tendstoUniformly_scalar
    (R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M)
    (bf : BumpFamily (I := I) Φ) (hsrc : SourceIsSigmaCompact Φ) (htgt : TargetIsSigmaCompact Φ)
    (beta psi : ℝ) (cLow : ℝ) (hcLow : 0 < cLow)
    (hbound : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : IsManifold I ∞ P.M := P.smooth
      ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc beta psi →
        ∀ (y : SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
              sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
              sourceDomCharted (I := I) Φ k
            TangentSpace I y),
          cLow * R.inner (y : P.M) v v ≤
            letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
              sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
              sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) :=
              sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ hsrc htgt k t).inner y v v)
    (hcovTail : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : T2Space P.M := P.t2
        letI : IsManifold I ∞ P.M := P.smooth
        letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ q : ℕ, q ≤ 2 → ∃ C : ℝ, ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc beta psi →
        ∀ z : P.M, z ∈ bf.grow k →
          metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Φ R bf hsrc htgt k t) R z ≤ C)
    (co : FlowMetricConvergenceData (I := I) Φ R bf hsrc htgt beta psi)
    {Q : Type*} (tau : Q → ℝ)
    (alpha : ℕ → Q → P.M)
    (alphaLim : Q → P.M)
    (uP : UniformSpace P.M)
    (htop : uP.toTopologicalSpace = P.topology)
    (halpha : letI : UniformSpace P.M := uP
      TendstoUniformly alpha alphaLim Filter.atTop)
    (K : Set P.M)
    (hK : letI : TopologicalSpace P.M := P.topology; IsCompact K)
    (hseqK : letI : TopologicalSpace P.M := P.topology
      ∀ᶠ k in Filter.atTop, ∀ s, alpha k s ∈ K)
    (hlimK : ∀ s, alphaLim s ∈ K)
    (htau : ∀ s : Q, tau s ∈ Set.Icc beta psi)
    (htime : Set.Icc beta psi ⊆ X.D.carrier) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    TendstoUniformly
      (fun k s ↦
        letI : TopologicalSpace (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).topology
        letI : ChartedSpace H (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).charted
        letI : IsManifold I ∞ (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).smooth
        letI : SigmaCompactSpace (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).sigmaCompact
        letI : T2Space (X.term ((subseq ∘ co.φ) k)).M :=
          (X.term ((subseq ∘ co.φ) k)).t2
        (X.term ((subseq ∘ co.φ) k)).S.scalar (tau s)
          (Φ.map (co.φ k) (alpha k s)))
      (fun s ↦ metricScalarAt (I := I) (co.gInf (tau s)) (alphaLim s))
      Filter.atTop := by
  classical
  let : TopologicalSpace P.M := P.topology
  let : UniformSpace P.M := uP.replaceTopology htop.symm
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let scalarSeq : ℕ → ℝ × P.M → ℝ := fun k q ↦
    let : TopologicalSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).topology
    let : ChartedSpace H (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).charted
    let : IsManifold I ∞ (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).smooth
    let : SigmaCompactSpace (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).sigmaCompact
    let : T2Space (X.term (subseq (co.φ k))).M :=
      (X.term (subseq (co.φ k))).t2
    (X.term (subseq (co.φ k))).S.scalar q.1 (Φ.map (co.φ k) q.2)
  let scalarLim : ℝ × P.M → ℝ := fun q ↦
    metricScalarAt (I := I) (co.gInf q.1) q.2
  let S : Set (ℝ × P.M) := Set.Icc beta psi ×ˢ K
  have hscalar : TendstoUniformlyOn scalarSeq scalarLim atTop S :=
    co.tendstoUniformlyOn_scalar Φ R bf hsrc htgt beta psi cLow hcLow hbound hcovTail K hK
  have hlimCont : ContinuousOn scalarLim S :=
    co.continuousOn_scalar Φ R bf hsrc htgt beta psi cLow hcLow hbound hcovTail K hK htime
  have hQ : IsCompact S := isCompact_Icc.prod hK
  have huc : UniformContinuousOn scalarLim S :=
    hQ.uniformContinuousOn_of_continuous hlimCont
  have htauSelf : TendstoUniformly (fun _ : ℕ ↦ tau) tau Filter.atTop := by
    rw [tendstoUniformly_iff_tendsto]
    exact tendsto_diag_uniformity (tau ∘ Prod.snd) (Filter.atTop ×ˢ ⊤)
  have halpha' : TendstoUniformly alpha alphaLim atTop := halpha
  have hpairTwo := htauSelf.prodMk halpha'
  have hpair : TendstoUniformly
      (fun k s ↦ (tau s, alpha k s)) (fun s ↦ (tau s, alphaLim s))
      Filter.atTop := by
    rw [tendstoUniformly_iff_tendsto] at hpairTwo ⊢
    have hdiag : Tendsto (fun k : ℕ ↦ (k, k)) Filter.atTop
        (Filter.atTop ×ˢ Filter.atTop) := tendsto_id.prodMk tendsto_id
    have hpull : Tendsto
        (fun q : ℕ × Q ↦ ((q.1, q.1), q.2))
        (Filter.atTop ×ˢ ⊤) ((Filter.atTop ×ˢ Filter.atTop) ×ˢ ⊤) :=
      (hdiag.comp tendsto_fst).prodMk tendsto_snd
    exact hpairTwo.comp hpull
  have h := hscalar.comp_tendstoUniformly huc hpair
    (by
      filter_upwards [hseqK] with k hk
      exact fun q => ⟨htau q, hk q⟩)
    (fun q => ⟨htau q, hlimK q⟩)
  simpa only [scalarSeq, scalarLim, Function.comp_apply] using h

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/ScalarConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/HalfLineRegularity.lean ======
section


set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle Manifold
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedFlowSeq (I := I)}
variable {P : PointedRiemannianManifold (I := I)}
variable {subseq : Nat → Nat}
variable (Φ : PointedCGHMaps (I := I) X P subseq)

namespace HalfLineMetricConvergenceData

omit [NeZero (Module.finrank ℝ E)] in
theorem gramSmooth
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    (co : HalfLineMetricConvergenceData (I := I) Φ R bf hsrc htgt)
    (hreg : Set.Iio 0 ⊆ X.D.regular) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    ∀ (x₀ : P.M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × P.M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (co.gInf p.1) x₀ p.2 i j)
        (Set.Iio 0 ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  intro x₀ i j p hp
  have hp1 : p.1 < 0 := hp.1
  obtain ⟨n, hn⟩ := exists_nat_gt (-p.1)
  have hmemI : p.1 < p.1 / 2 := by linarith
  have hhalf : p.1 / 2 < 0 := by linarith
  have hβ : -(n : ℝ) < p.1 := by linarith
  have hwin : Set.Icc (-(n : ℝ)) (p.1 / 2) ⊆ X.D.regular :=
    fun s hs => hreg (lt_of_le_of_lt hs.2 hhalf)
  have hsub : Set.Icc (-(n : ℝ)) (p.1 / 2) ⊆ Set.Icc (-(n : ℝ)) 0 :=
    fun s hs => ⟨hs.1, le_of_lt (lt_of_le_of_lt hs.2 hhalf)⟩
  have hlocal := FlowMetricConvergenceData.gramSmooth (I := I) (Φ := Φ) hwin
    (FlowMetricConvergenceData.restrict (Φ := Φ)
      (HalfLineMetricConvergenceData.atWindow Φ co n) hsub) x₀ i j p
    ⟨⟨hβ, hmemI⟩, hp.2⟩
  have hnhds : Set.Ioo (-(n : ℝ)) (p.1 / 2) ×ˢ
      (trivializationAt E (TangentSpace I) x₀).baseSet ∈ 𝓝 p :=
    prod_mem_nhds (Ioo_mem_nhds hβ hmemI)
      ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hp.2)
  exact (hlocal.contMDiffAt hnhds).contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] in
theorem metricCLMSection_smooth
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    (co : HalfLineMetricConvergenceData (I := I) Φ R bf hsrc htgt)
    (hreg : Set.Iio 0 ⊆ X.D.regular) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × P.M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2
        ((co.gInf q.1).inner q.2))
      (Set.Iio 0 ×ˢ (Set.univ : Set P.M)) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  intro q hq
  have hq1 : q.1 < 0 := hq.1
  obtain ⟨n, hn⟩ := exists_nat_gt (-q.1)
  have hmemI : q.1 < q.1 / 2 := by linarith
  have hhalf : q.1 / 2 < 0 := by linarith
  have hβ : -(n : ℝ) < q.1 := by linarith
  have hgram : ∀ (x₀ : P.M) (i j : Fin (Module.finrank Real E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × P.M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (co.gInf p.1) x₀ p.2 i j)
        (Set.Ioo (-(n : ℝ)) (q.1 / 2) ×ˢ
          (trivializationAt E (TangentSpace I) x₀).baseSet) :=
    fun x₀ i j => (gramSmooth (I := I) (Φ := Φ) co hreg x₀ i j).mono
      (Set.prod_mono (fun s hs => lt_of_lt_of_le hs.2 hhalf.le) Set.Subset.rfl)
  have hlocal := metricCLMSection_jointContMDiffOn_of_chartGram_Ioo (I := I) co.gInf
    (-(n : ℝ)) (q.1 / 2) hgram
  have hnhds : Set.Ioo (-(n : ℝ)) (q.1 / 2) ×ˢ (Set.univ : Set P.M) ∈ 𝓝 q :=
    prod_mem_nhds (Ioo_mem_nhds hβ hmemI) Filter.univ_mem
  exact (hlocal.contMDiffAt hnhds).contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] in
theorem metric_cont
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    (co : HalfLineMetricConvergenceData (I := I) Φ R bf hsrc htgt)
    (hcarrier : Set.Iic 0 ⊆ X.D.carrier) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 (Set.Iic 0)
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (co.gInf t) x) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  refine tensor0SFamilyContinuousOnSet.of_locally (I := I) (M := P.M) (s := 2)
    (K := Set.Iic 0) (A := fun t x => Tensor0SBundle.metricTensorField (I := I) (co.gInf t) x) ?_
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (-t)
  have hβ : -(n : ℝ) < t := by linarith
  have ht0 : t ≤ (0 : ℝ) := ht
  refine ⟨Set.Ioo ((t - (n : ℝ)) / 2) 1, isOpen_Ioo, ⟨by linarith, by linarith⟩, ?_⟩
  have hwin : Set.Icc (-(n : ℝ)) 0 ⊆ X.D.carrier :=
    fun s hs => hcarrier hs.2
  have hper := FlowMetricConvergenceData.metric_cont (I := I) (Φ := Φ) hwin
    (HalfLineMetricConvergenceData.atWindow Φ co n)
  have hsub : Set.Iic 0 ∩ Set.Ioo ((t - (n : ℝ)) / 2) 1 ⊆ Set.Icc (-(n : ℝ)) 0 := by
    intro s hs
    exact ⟨by linarith [hs.2.1, hβ], hs.1⟩
  exact hper.mono hsub

omit [NeZero (Module.finrank ℝ E)] in
theorem metricSmooth
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    (co : HalfLineMetricConvergenceData (I := I) Φ R bf hsrc htgt)
    (hcarrier : X.D.carrier = Set.Iic 0)
    (hreg : Set.Iio 0 ⊆ X.D.regular) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    MetricFamilySmoothOn (I := I) (M := P.M) X.D co.gInf := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  have hreg_le : X.D.regular ⊆ Set.Iio 0 := by
    have hsub : X.D.regular ⊆ Set.Iic 0 := by
      intro s hs
      rw [← hcarrier]
      exact X.D.regular_subset hs
    have h : X.D.regular ⊆ interior (Set.Iic (0 : ℝ)) := by
      rw [← X.D.regular_isOpen.interior_eq]
      exact interior_mono hsub
    rwa [interior_Iic] at h
  have hsec := metricCLMSection_smooth (I := I) (Φ := Φ) co hreg
  have hcontTensor : tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 X.D.carrier
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (co.gInf t) x) :=
    (metric_cont (I := I) (Φ := Φ) co (le_of_eq hcarrier.symm)).mono
      (le_of_eq hcarrier)
  refine ⟨?_, ?_, hcontTensor, ?_⟩
  · intro x v w
    have hψ' : ContMDiffOn 𝓘(ℝ, ℝ)
        (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun t : ℝ => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x
          ((co.gInf t).inner x)) X.D.regular :=
      hsec.comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun t ht => ⟨hreg_le ht, Set.mem_univ x⟩)
    have hv : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
        (fun _ : ℝ => TotalSpace.mk' E
          (E := fun y => TangentSpace I y) x v) X.D.regular :=
      contMDiffOn_const
    have hw : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
        (fun _ : ℝ => TotalSpace.mk' E
          (E := fun y => TangentSpace I y) x w) X.D.regular :=
      contMDiffOn_const
    have happ := ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₁ := TangentSpace I (M := P.M)) (E₂ := TangentSpace I (M := P.M))
      (E₃ := Bundle.Trivial P.M ℝ) (b := fun _ : ℝ => x)
      (ψ := fun t : ℝ => (co.gInf t).inner x)
      (v := fun _ : ℝ => v) (w := fun _ : ℝ => w) hψ' hv hw
    have hscalar : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (fun t : ℝ => (co.gInf t).inner x v w) X.D.regular := by
      intro t ht
      have hpt := happ t ht
      rw [Bundle.contMDiffWithinAt_totalSpace] at hpt
      exact hpt.2
    exact hscalar.contDiffOn
  · intro x v w
    have hbase : ContinuousOn
        (fun s : ℝ => Tensor0SBundle.metricTensorField (I := I) (co.gInf s) x (vec2 v w))
        X.D.carrier := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hcontTensor.eval_continuous
        (P := {s : ℝ // s ∈ X.D.carrier})
        (τ := Subtype.val) (b := fun _ => x) continuous_subtype_val
        (fun p => p.2) continuous_const
        (v := fun i _ => vec2 v w i) (fun _ => continuous_const)
    refine hbase.congr (fun s _ => ?_)
    simp [metricTensorField_apply, vec2]
  · intro Idx _ frame u hframe i j
    refine contMDiffOn_of_locally_contMDiffOn (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ))
      (n := ∞) (s := X.D.regular ×ˢ u)
      (f := fun p : ℝ × P.M => (co.gInf p.1).inner p.2 (frame i p.2) (frame j p.2)) ?_
    intro p hp
    have hp1 : p.1 < 0 := hreg_le hp.1
    have hmemI : p.1 < p.1 / 2 := by linarith
    have hhalf : p.1 / 2 < 0 := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (-p.1)
    have hβ : -(n : ℝ) < p.1 := by linarith
    refine ⟨Set.Ioo (-(n : ℝ)) (p.1 / 2) ×ˢ (Set.univ : Set P.M),
      isOpen_Ioo.prod isOpen_univ, ⟨⟨hβ, hmemI⟩, Set.mem_univ _⟩, ?_⟩
    have hgram : ∀ (x₀ : P.M) (i j : Fin (Module.finrank Real E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
          (fun q : ℝ × P.M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I)
              (co.gInf q.1) x₀ q.2 i j)
          (Set.Ioo (-(n : ℝ)) (p.1 / 2) ×ˢ
            (trivializationAt E (TangentSpace I) x₀).baseSet) :=
      fun x₀ i j => (gramSmooth (I := I) (Φ := Φ) co hreg x₀ i j).mono
        (Set.prod_mono (fun s hs => lt_of_lt_of_le hs.2 hhalf.le) Set.Subset.rfl)
    refine (metricFrameComp_jointContMDiffOn_of_chartGram (I := I) co.gInf
      (-(n : ℝ)) (p.1 / 2) hgram frame hframe i j).mono ?_
    rintro ⟨t, x⟩ ⟨⟨htR, hxu⟩, htI, _⟩
    exact ⟨htI, hxu⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem regular_subset_Iio
    (hcarrier : X.D.carrier = Set.Iic 0) :
    X.D.regular ⊆ Set.Iio 0 := by
  have hsub : X.D.regular ⊆ Set.Iic 0 := by
    intro s hs
    rw [← hcarrier]
    exact X.D.regular_subset hs
  have h : X.D.regular ⊆ interior (Set.Iic (0 : ℝ)) := by
    rw [← X.D.regular_isOpen.interior_eq]
    exact interior_mono hsub
  rwa [interior_Iic] at h

omit [NeZero (Module.finrank ℝ E)] in
theorem ricciCont_regular
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    (co : HalfLineMetricConvergenceData (I := I) Φ R bf hsrc htgt)
    (hcarrier : X.D.carrier = Set.Iic 0)
    (hreg : Set.Iio 0 ⊆ X.D.regular) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 2 X.D.regular
      (fun t x => metricRicciAt (I := I) (co.gInf t) x) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  exact (ricciCont_of_joint (I := I) co.gInf (Set.Iio 0) isOpen_Iio.uniqueDiffOn
    (gramSmooth (I := I) (Φ := Φ) co hreg)).mono
    (regular_subset_Iio (I := I) (X := X) hcarrier)

omit [NeZero (Module.finrank ℝ E)] in
theorem rm04Cont_regular
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    (co : HalfLineMetricConvergenceData (I := I) Φ R bf hsrc htgt)
    (hcarrier : X.D.carrier = Set.Iic 0)
    (hreg : Set.Iio 0 ⊆ X.D.regular) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    tensor0SFamilyContinuousOnSet (I := I) (M := P.M) 4 X.D.regular
      (fun t x => metricRm04At (I := I) (co.gInf t) x) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  exact (rm04Cont_of_joint (I := I) co.gInf (Set.Iio 0) isOpen_Iio.uniqueDiffOn
    (gramSmooth (I := I) (Φ := Φ) co hreg)).mono
    (regular_subset_Iio (I := I) (X := X) hcarrier)

omit [NeZero (Module.finrank ℝ E)] in
theorem scalarCont_regular
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    (co : HalfLineMetricConvergenceData (I := I) Φ R bf hsrc htgt)
    (hcarrier : X.D.carrier = Set.Iic 0)
    (hreg : Set.Iio 0 ⊆ X.D.regular) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    ContinuousOn (fun q : ℝ × P.M => metricScalarAt (I := I) (co.gInf q.1) q.2)
      (X.D.regular ×ˢ (Set.univ : Set P.M)) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  exact (scalarCont_of_joint (I := I) co.gInf (Set.Iio 0) isOpen_Iio.uniqueDiffOn
    (gramSmooth (I := I) (Φ := Φ) co hreg)).mono
    (Set.prod_mono (regular_subset_Iio (I := I) (X := X) hcarrier) Set.Subset.rfl)

omit [NeZero (Module.finrank ℝ E)] in
theorem scalarTime_regular
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    (co : HalfLineMetricConvergenceData (I := I) Φ R bf hsrc htgt)
    (hcarrier : X.D.carrier = Set.Iic 0)
    (hreg : Set.Iio 0 ⊆ X.D.regular) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    letI : SigmaCompactSpace P.M := P.sigmaCompact
    ∀ t ∈ X.D.regular, ∀ x : P.M,
      DifferentiableWithinAt Real
        (fun s : Real => metricScalarAt (I := I) (co.gInf s) x) X.D.regular t := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  intro t ht x
  exact (scalarTime_of_joint (I := I) co.gInf (Set.Iio 0) isOpen_Iio.uniqueDiffOn
    (gramSmooth (I := I) (Φ := Φ) co hreg) t
    (regular_subset_Iio (I := I) (X := X) hcarrier ht) x).mono
    (regular_subset_Iio (I := I) (X := X) hcarrier)

omit [NeZero (Module.finrank ℝ E)] in
theorem scalarCont_carrier
    {R : letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : IsManifold I ∞ P.M := P.smooth
      SmoothRiemannianMetric I P.M}
    {bf : BumpFamily (I := I) Φ} {hsrc : SourceIsSigmaCompact Φ} {htgt : TargetIsSigmaCompact Φ}
    (co : HalfLineMetricConvergenceData (I := I) Φ R bf hsrc htgt)
    (hcarrier : Set.Iic 0 ⊆ X.D.carrier)
    (cLow : Nat → ℝ) (hcLow : ∀ n, 0 < cLow n)
    (hbound : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : IsManifold I ∞ P.M := P.smooth
      ∀ n k : Nat, ∀ t : Real, t ∈ Set.Icc (-(n : Real)) 0 →
        ∀ (y : SourceDomain (I := I) Φ k)
          (v : letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
                sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
                sourceDomCharted (I := I) Φ k
            TangentSpace I y),
          cLow n * R.inner (y : P.M) v v ≤
            letI : TopologicalSpace (SourceDomain (I := I) Φ k) :=
              sourceDomTop (I := I) Φ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ k) :=
              sourceDomCharted (I := I) Φ k
            letI : IsManifold I ∞ (SourceDomain (I := I) Φ k) :=
              sourceDomSmooth (I := I) Φ k
            (sourceMetric (I := I) Φ hsrc htgt k t).inner y v v)
    (hcovTail : letI : TopologicalSpace P.M := P.topology
        letI : ChartedSpace H P.M := P.charted
        letI : T2Space P.M := P.t2
        letI : IsManifold I ∞ P.M := P.smooth
        letI : SigmaCompactSpace P.M := P.sigmaCompact
      ∀ n q : Nat, ∃ C : Real, ∀ (k : Nat) (t : Real), t ∈ Set.Icc (-(n : Real)) 0 →
        ∀ z : P.M, z ∈ bf.grow k →
          metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Φ R bf hsrc htgt k t) R z ≤ C) :
    letI : TopologicalSpace P.M := P.topology
    letI : ChartedSpace H P.M := P.charted
    letI : T2Space P.M := P.t2
    letI : IsManifold I ∞ P.M := P.smooth
    ContinuousOn (fun q : ℝ × P.M => metricScalarAt (I := I) (co.gInf q.1) q.2)
      (Set.Iic 0 ×ˢ (Set.univ : Set P.M)) := by
  let : TopologicalSpace P.M := P.topology
  let : ChartedSpace H P.M := P.charted
  let : T2Space P.M := P.t2
  let : IsManifold I ∞ P.M := P.smooth
  let : SigmaCompactSpace P.M := P.sigmaCompact
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace H P.M
  refine continuousOn_of_locally_continuousOn (s := Set.Iic 0 ×ˢ (Set.univ : Set P.M))
    (f := fun q : ℝ × P.M => metricScalarAt (I := I) (co.gInf q.1) q.2) ?_
  intro p hp
  have hp1 : p.1 ≤ (0 : ℝ) := hp.1
  obtain ⟨n, hn⟩ := exists_nat_gt (-p.1)
  have hβ : -(n : ℝ) < p.1 := by linarith
  obtain ⟨K, hKc, hpKint, _⟩ :=
    exists_compact_subset (x := p.2) isOpen_univ (Set.mem_univ p.2)
  refine ⟨Set.Ioo (-(n : ℝ)) 1 ×ˢ interior K,
    isOpen_Ioo.prod isOpen_interior, ⟨⟨hβ, by linarith⟩, hpKint⟩, ?_⟩
  have hwin : Set.Icc (-(n : ℝ)) 0 ⊆ X.D.carrier := fun s hs => hcarrier hs.2
  have hsc := FlowMetricConvergenceData.continuousOn_scalar (I := I) (Φ := Φ) R bf hsrc htgt
    (-(n : ℝ)) 0 (cLow n) (hcLow n)
    (fun k t ht y v => hbound n k t ht y v)
    (fun q _ => hcovTail n q) (HalfLineMetricConvergenceData.atWindow Φ co n) K hKc hwin
  refine hsc.mono ?_
  rintro ⟨t, x⟩ ⟨⟨ht0, _⟩, ⟨htI, hxK⟩⟩
  exact ⟨⟨le_of_lt htI.1, ht0⟩, interior_subset hxK⟩

end HalfLineMetricConvergenceData

section HalfLineFlowLimitData

variable {Y : PointedFlowSeq (I := I)}

theorem exists_complete_smooth_flow_limit_subsequence_of_halfLine_metric_data
    (mc : MetricCompactLimit (I := I) (Y.atZero (I := I)))
    (Φ₀ : PointedCGHMaps (I := I) Y mc.limit mc.subseq)
    (R : letI : TopologicalSpace mc.limit.M := mc.limit.topology
      letI : ChartedSpace H mc.limit.M := mc.limit.charted
      letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      SmoothRiemannianMetric I mc.limit.M)
    (bf : BumpFamily (I := I) Φ₀) (hsrc : SourceIsSigmaCompact (I := I) Φ₀)
    (htgt : TargetIsSigmaCompact (I := I) Φ₀)
    (co : HalfLineMetricConvergenceData (I := I) Φ₀ R bf hsrc htgt)
    (hzero : co.gInf 0 = mc.limit.metric)
    (hR : MetricComplete (I := I)
      ({ mc.limit with metric := R } : PointedRiemannianManifold (I := I)))
    (cLow : Nat → Real) (hcLow : ∀ n, 0 < cLow n)
    (hbound : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
      ∀ n k : Nat, ∀ t : Real, t ∈ Set.Icc (-(n : Real)) 0 →
        ∀ (y : SourceDomain (I := I) Φ₀ k)
          (v : letI : TopologicalSpace (SourceDomain (I := I) Φ₀ k) :=
                sourceDomTop (I := I) Φ₀ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ₀ k) :=
                sourceDomCharted (I := I) Φ₀ k
            TangentSpace I y),
          cLow n * R.inner (y : mc.limit.M) v v ≤
            letI : TopologicalSpace (SourceDomain (I := I) Φ₀ k) :=
              sourceDomTop (I := I) Φ₀ k
            letI : ChartedSpace H (SourceDomain (I := I) Φ₀ k) :=
              sourceDomCharted (I := I) Φ₀ k
            letI : IsManifold I ∞ (SourceDomain (I := I) Φ₀ k) :=
              sourceDomSmooth (I := I) Φ₀ k
            (sourceMetric (I := I) Φ₀ hsrc htgt k t).inner y v v)
    (hcovTail : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      ∀ n q : Nat, ∃ C : Real, ∀ (k : Nat) (t : Real), t ∈ Set.Icc (-(n : Real)) 0 →
        ∀ z : mc.limit.M, z ∈ bf.grow k →
          metricCovDerivNorm (I := I) q
            (gSeqExt (I := I) Φ₀ R bf hsrc htgt k t) R z ≤ C)
    (hcarrier : Y.D.carrier = Set.Iic 0)
    (hregular : Y.D.regular = Set.Iio 0)
    (hscalarTime : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      ∀ t ∈ Y.D.carrier, ∀ x : mc.limit.M,
        DifferentiableWithinAt Real
          (fun s : Real => metricScalarAt (I := I) (co.gInf s) x) Y.D.carrier t)
    (hricciCont : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      tensor0SFamilyContinuousOnSet (I := I) (M := mc.limit.M) 2 Y.D.carrier
        (fun t x => metricRicciAt (I := I) (co.gInf t) x))
    (hrm04Cont : letI : TopologicalSpace mc.limit.M := mc.limit.topology
        letI : ChartedSpace H mc.limit.M := mc.limit.charted
        letI : T2Space mc.limit.M := mc.limit.t2
        letI : IsManifold I ∞ mc.limit.M := mc.limit.smooth
        letI : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
      tensor0SFamilyContinuousOnSet (I := I) (M := mc.limit.M) 4 Y.D.carrier
        (fun t x => metricRm04At (I := I) (co.gInf t) x)) :
    ∃ d : SmoothFlowLimitSubsequence (I := I) Y mc,
      ∀ t ∈ Y.D.carrier, MetricComplete (I := I) (d.limit.L.atTime (I := I) t) := by
  let : TopologicalSpace mc.limit.M := mc.limit.topology
  let : ChartedSpace H mc.limit.M := mc.limit.charted
  let : T2Space mc.limit.M := mc.limit.t2
  let : IsManifold I ∞ mc.limit.M := mc.limit.smooth
  let : SigmaCompactSpace mc.limit.M := mc.limit.sigmaCompact
  have hsmooth : MetricFamilySmoothOn (I := I) (M := mc.limit.M) Y.D
      ({ base := { metric := co.gInf } } :
        SolutionOn (I := I) (M := mc.limit.M) Y.D).family.metric :=
    HalfLineMetricConvergenceData.metricSmooth (I := I) (Φ := Φ₀) co hcarrier
      (le_of_eq hregular.symm)
  have hscalarCont : ContinuousOn
      (fun q : Real × mc.limit.M => metricScalarAt (I := I) (co.gInf q.1) q.2)
      (Y.D.carrier ×ˢ (Set.univ : Set mc.limit.M)) := by
    have h := HalfLineMetricConvergenceData.scalarCont_carrier (I := I) (Φ := Φ₀) co
      (le_of_eq hcarrier.symm) cLow hcLow hbound hcovTail
    simpa only [hcarrier] using h
  exact exists_complete_smooth_flow_limit_subsequence_of_halfLine_regularity (I := I) mc Φ₀ R
    bf hsrc htgt co hzero hR cLow hcLow hbound hcovTail (le_of_eq hcarrier) hregular hsmooth
    hscalarCont hscalarTime hricciCont hrm04Cont

end HalfLineFlowLimitData

end CheegerGromovCompactness
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Compactness/Fields/Open/HalfLineRegularity.lean ======
