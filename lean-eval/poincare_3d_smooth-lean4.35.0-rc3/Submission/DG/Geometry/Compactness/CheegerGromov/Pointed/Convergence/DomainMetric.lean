-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Convergence/Naturality/FixedDomain.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/DomainMetric.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.Convergence.Naturality.PullbackCrossConvergence
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Flat
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.DomainEmbedding
import Submission.DG.Geometry.Metric.Construction.Immersion
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Convergence/Naturality/FixedDomain.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Set TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Manifold _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private def fixedDomainImage (e : M ≃ₘ⟮I, J⟯ N) (U : Opens M) : Opens N :=
  ⟨e '' (U : Set M), e.toHomeomorph.isOpenMap U U.isOpen⟩

private def fixedDomainDiffeomorph (e : M ≃ₘ⟮I, J⟯ N) (U : Opens M) :
    U ≃ₘ⟮I, J⟯ fixedDomainImage e U :=
  DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo e.toPartialDiffeomorph
    (Set.subset_univ (U : Set M))

def fixedDomainPullbackMetric (e : M ≃ₘ⟮I, J⟯ N) (U : Opens M) (W : Opens N)
    (hU : e '' (U : Set M) ⊆ W) (g : SmoothRiemannianMetric J W) :
    SmoothRiemannianMetric I U :=
  Diffeomorph.pullbackMetricCross
    (g.restrictOpenOfSubset (I := J) (V := fixedDomainImage e U) hU)
    (fixedDomainDiffeomorph e U)

omit [CompleteSpace E] [SigmaCompactSpace M] [CompleteSpace F] [SigmaCompactSpace N] in
theorem fixedDomainPullbackMetric_inner
    (e : M ≃ₘ⟮I, J⟯ N) (U : Opens M) (W : Opens N)
    (hU : e '' (U : Set M) ⊆ W) (g : SmoothRiemannianMetric J W)
    (x : U) (v w : TangentSpace I x) :
    (fixedDomainPullbackMetric e U W hU g).inner x v w =
      g.inner ⟨e x, hU ⟨x, x.2, rfl⟩⟩
        (mfderiv I J e (x : M) v) (mfderiv I J e (x : M) w) := by
  have hd (a : TangentSpace I x) :
      mfderiv I J (fixedDomainDiffeomorph e U) x a = mfderiv I J e (x : M) a :=
    DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo
      e.toPartialDiffeomorph (Set.subset_univ (U : Set M)) x a
  have hpull := Diffeomorph.pullbackMetricCross_inner
    (g.restrictOpenOfSubset (I := J) (V := fixedDomainImage e U) hU)
    (fixedDomainDiffeomorph e U) x v w
  have hrestrict := SmoothRiemannianMetric.restrictSubset_inner g hU
    (fixedDomainDiffeomorph e U x)
    (mfderiv I J (fixedDomainDiffeomorph e U) x v)
    (mfderiv I J (fixedDomainDiffeomorph e U) x w)
  exact (hpull.trans hrestrict).trans (congrArg₂
    (fun V Z : F => g.inner ⟨e x, hU ⟨x, x.2, rfl⟩⟩ V Z) (hd v) (hd w))

omit [CompleteSpace E] [SigmaCompactSpace M] [CompleteSpace F] [SigmaCompactSpace N] in
theorem fixedDomainPullbackMetric_restrict
    (e : M ≃ₘ⟮I, J⟯ N) (U : Opens M) (W : Opens N)
    (hU : e '' (U : Set M) ⊆ W) (g : SmoothRiemannianMetric J N) :
    fixedDomainPullbackMetric e U W hU (g.restrictOpen (I := J) W) =
      (Diffeomorph.pullbackMetricCross g e).restrictOpen (I := I) U := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hleft := (fixedDomainPullbackMetric_inner e U W hU
    (g.restrictOpen (I := J) W) x v w).trans
      (SmoothRiemannianMetric.restrictOpen_inner g W ⟨e x, hU ⟨x, x.2, rfl⟩⟩
        (mfderiv I J e (x : M) v) (mfderiv I J e (x : M) w))
  have hright := (SmoothRiemannianMetric.restrictOpen_inner
    (Diffeomorph.pullbackMetricCross g e) U x v w).trans
      (Diffeomorph.pullbackMetricCross_inner g e (x : M) v w)
  exact hleft.trans hright.symm

theorem metricDerivNorm_fixedDomainPullback
    (e : M ≃ₘ⟮I, J⟯ N) (U : Opens M) (W : Opens N)
    (hU : e '' (U : Set M) ⊆ W) (gk gInf gRef : SmoothRiemannianMetric J W)
    (a : ℕ) (x : U) :
    metricDerivNorm (I := I) a (fixedDomainPullbackMetric e U W hU gk)
        (fixedDomainPullbackMetric e U W hU gInf)
        (fixedDomainPullbackMetric e U W hU gRef) x =
      metricDerivNorm (I := J) a gk gInf gRef ⟨e x, hU ⟨x, x.2, rfl⟩⟩ := by
  let V := fixedDomainImage e U
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let _ : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen J W.isOpen)
  let _ : IsManifold I 1 U := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold I 2 U := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) U := by
    simpa using (inferInstance : IsManifold I ∞ U)
  let _ : IsManifold J 1 V := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold J 2 V := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold J ((∞ : WithTop ℕ∞) + 1) V := by
    simpa using (inferInstance : IsManifold J ∞ V)
  change metricDerivNorm (I := I) a
      (Diffeomorph.pullbackMetricCross (gk.restrictOpenOfSubset (I := J) hU)
        (fixedDomainDiffeomorph e U))
      (Diffeomorph.pullbackMetricCross (gInf.restrictOpenOfSubset (I := J) hU)
        (fixedDomainDiffeomorph e U))
      (Diffeomorph.pullbackMetricCross (gRef.restrictOpenOfSubset (I := J) hU)
        (fixedDomainDiffeomorph e U)) x = _
  rw [metricDerivNorm_pullbackCross]
  exact metricDerivNorm_flat (I := J) (U := W) (V := V) hU
    gk gInf gRef a (fixedDomainDiffeomorph e U x)

theorem metricDerivNormSupOn_fixedDomainPullback
    (e : M ≃ₘ⟮I, J⟯ N) (U : Opens M) (W : Opens N)
    (hU : e '' (U : Set M) ⊆ W) (gk gInf gRef : SmoothRiemannianMetric J W)
    (K : Set U) (p : ℕ) :
    metricDerivNormSupOn (I := I) K p (fixedDomainPullbackMetric e U W hU gk)
        (fixedDomainPullbackMetric e U W hU gInf)
        (fixedDomainPullbackMetric e U W hU gRef) =
      metricDerivNormSupOn (I := J)
        ((fun x : U => (⟨e x, hU ⟨x, x.2, rfl⟩⟩ : W)) '' K) p gk gInf gRef := by
  unfold metricDerivNormSupOn
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨a, ha, x, hx, hr⟩
    refine ⟨a, ha, ⟨e x, hU ⟨x, x.2, rfl⟩⟩, ⟨x, hx, rfl⟩, ?_⟩
    rw [← metricDerivNorm_fixedDomainPullback e U W hU gk gInf gRef a x]
    exact hr
  · rintro ⟨a, ha, y, ⟨x, hx, rfl⟩, hr⟩
    refine ⟨a, ha, x, hx, ?_⟩
    rw [metricDerivNorm_fixedDomainPullback]
    exact hr

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Convergence/Naturality/FixedDomain.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/DomainMetric.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Set
open DifferentialGeometry.CheegerGromovCompactness
open CanonicalMetricCompactness
open scoped ContDiff Manifold _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  (Phi : PointedRiemannianConvergenceMaps (I := I) X L subseq)

private local instance fixedMetricLimitTopology : TopologicalSpace L.M := L.topology
private local instance fixedMetricLimitCharted : ChartedSpace H L.M := L.charted
private local instance fixedMetricLimitSmooth : IsManifold I ∞ L.M := L.smooth
private local instance fixedMetricLimitT2 : T2Space L.M := L.t2
private local instance fixedMetricLimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

private local instance fixedMetricApproxTopology (k : ℕ) :
    TopologicalSpace (X.obj k).M := (X.obj k).topology
private local instance fixedMetricApproxCharted (k : ℕ) :
    ChartedSpace H (X.obj k).M := (X.obj k).charted
private local instance fixedMetricApproxSmooth (k : ℕ) :
    IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
private local instance fixedMetricApproxT2 (k : ℕ) : T2Space (X.obj k).M := (X.obj k).t2
private local instance fixedMetricApproxSigma (k : ℕ) :
    SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact

private local instance fixedMetricSourceTopology (k : ℕ) :
    TopologicalSpace (MetricSourceDomain (I := I) Phi k) := metricSourceDomainTopology Phi k
private local instance fixedMetricSourceCharted (k : ℕ) :
    ChartedSpace H (MetricSourceDomain (I := I) Phi k) := metricSourceDomainChartedSpace Phi k
private local instance fixedMetricSourceSmooth (k : ℕ) :
    IsManifold I ∞ (MetricSourceDomain (I := I) Phi k) := metric_source_domain_smooth Phi k
private local instance fixedMetricSourceT2 (k : ℕ) :
    T2Space (MetricSourceDomain (I := I) Phi k) := metric_source_domain_t2 Phi k
private local instance fixedMetricSourceSigma (k : ℕ) :
    SigmaCompactSpace (MetricSourceDomain (I := I) Phi k) :=
  metric_source_domain_sigma_compact Phi k (PointedRiemannianConvergenceMaps.isSigmaCompact_source Phi k)

private local instance fixedMetricTargetTopology (k : ℕ) :
    TopologicalSpace (MetricTargetDomain (I := I) Phi k) := metricTargetDomainTopology Phi k
private local instance fixedMetricTargetCharted (k : ℕ) :
    ChartedSpace H (MetricTargetDomain (I := I) Phi k) := metricTargetDomainChartedSpace Phi k
private local instance fixedMetricTargetSmooth (k : ℕ) :
    IsManifold I ∞ (MetricTargetDomain (I := I) Phi k) := metric_target_domain_smooth Phi k
private local instance fixedMetricTargetT2 (k : ℕ) :
    T2Space (MetricTargetDomain (I := I) Phi k) := metric_target_domain_t2 Phi k

omit [CompleteSpace E] [I.Boundaryless] in
private theorem fixedMetric_canonical_inner (k : ℕ)
    (x : MetricSourceDomain (I := I) Phi k) (v w : TangentSpace I x) :
    (Diffeomorph.pullbackMetric (I := I)
      ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
      (metricSourceTargetDiffeomorph Phi k)).inner x v w =
      (X.obj (subseq k)).metric.inner (Phi.map k (x : L.M))
        (mfderiv I I (Phi.map k) (x : L.M) v)
        (mfderiv I I (Phi.map k) (x : L.M) w) := by
  have hpull := Diffeomorph.pullbackMetric_inner
    ((X.obj (subseq k)).metric.restrictOpen (I := I) (metricTargetOpenSubset Phi k))
    (metricSourceTargetDiffeomorph Phi k) x v w
  have hrestrict := SmoothRiemannianMetric.restrictOpen_inner
    (X.obj (subseq k)).metric (metricTargetOpenSubset Phi k) (metricSourceTargetDiffeomorph Phi k x)
    (mfderiv I I (metricSourceTargetDiffeomorph Phi k) x v)
    (mfderiv I I (metricSourceTargetDiffeomorph Phi k) x w)
  exact (hpull.trans hrestrict).trans (congrArg₂
    (fun V Z : E => (X.obj (subseq k)).metric.inner (Phi.map k (x : L.M)) V Z)
    (metric_source_target_diffeomorph_mfderiv Phi k x v)
    (metric_source_target_diffeomorph_mfderiv Phi k x w))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace G S] [IsManifold J ∞ S]
  [T2Space S] [SigmaCompactSpace S]

omit [CompleteSpace E] [CompleteSpace F] [SigmaCompactSpace S] in
theorem canonicalSource_fixedDomain_pullback_eq_induced
    (e : S ≃ₘ⟮J, I⟯ L.M) (U : TopologicalSpace.Opens S) (k : ℕ)
    (hU : e '' (U : Set S) ⊆ Phi.source k) :
    fixedDomainPullbackMetric e U (metricSourceOpenSubset Phi k) hU
        (canonicalSourceData Phi k).pullbackMetric =
      immersionInducedMetric (X.obj (subseq k)).metric
        (pointedMaps_restrict_isSmoothEmbedding Phi e U k hU).isImmersion := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have he : MDifferentiableAt J I e (x : S) := e.mdifferentiable (by decide) x
  have hval : MDifferentiableAt J J (Subtype.val : U → S) x :=
    (contMDiff_subtype_val (I := J) (U := U) (n := ∞)).mdifferentiable (by decide) x
  have hmap : MDifferentiableAt I I (Phi.map k) (e x) :=
    (Phi.partialDiffeomorph k).mdifferentiableAt (by decide) (hU ⟨x, x.2, rfl⟩)
  have hd (a : TangentSpace J x) :
      mfderiv J I (fun y : U => Phi.map k (e y)) x a =
        mfderiv I I (Phi.map k) (e x) (mfderiv J I e (x : S) a) := by
    have hcomp := mfderiv_comp x hmap (he.comp x hval)
    rw [mfderiv_comp x he hval, mfderiv_subtype_val] at hcomp
    exact DFunLike.congr_fun hcomp a
  have hleft := (fixedDomainPullbackMetric_inner e U (metricSourceOpenSubset Phi k) hU
    (canonicalSourceData Phi k).pullbackMetric x v w).trans
      (fixedMetric_canonical_inner Phi k ⟨e x, hU ⟨x, x.2, rfl⟩⟩
        (mfderiv J I e (x : S) v) (mfderiv J I e (x : S) w))
  have hright := (immersionInducedMetric_inner (X.obj (subseq k)).metric
    (pointedMaps_restrict_isSmoothEmbedding Phi e U k hU).isImmersion x v w).trans
      (congrArg₂ (fun V Z : E => (X.obj (subseq k)).metric.inner
        (Phi.map k (e x)) V Z) (hd v) (hd w))
  exact hleft.trans hright.symm

theorem canonicalSource_fixedDomain_sup_eq
    (e : S ≃ₘ⟮J, I⟯ L.M) (U : TopologicalSpace.Opens S) (k : ℕ)
    (hU : e '' (U : Set S) ⊆ Phi.source k) (K : Set U) (p : ℕ) :
    metricDerivNormSupOn (I := J) K p
        (immersionInducedMetric (X.obj (subseq k)).metric
          (pointedMaps_restrict_isSmoothEmbedding Phi e U k hU).isImmersion)
        ((Diffeomorph.pullbackMetricCross L.metric e).restrictOpen (I := J) U)
        ((Diffeomorph.pullbackMetricCross L.metric e).restrictOpen (I := J) U) =
      (canonicalSourceData Phi k).derivNormSupOn (I := I)
        (e '' ((Subtype.val : U → S) '' K)) p := by
  let W := metricSourceOpenSubset Phi k
  have hlimit : fixedDomainPullbackMetric e U W hU
        (canonicalSourceData Phi k).limitMetric =
      (Diffeomorph.pullbackMetricCross L.metric e).restrictOpen (I := J) U :=
    fixedDomainPullbackMetric_restrict e U W hU L.metric
  have href : fixedDomainPullbackMetric e U W hU
        (canonicalSourceData Phi k).referenceMetric =
      (Diffeomorph.pullbackMetricCross L.metric e).restrictOpen (I := J) U :=
    fixedDomainPullbackMetric_restrict e U W hU L.metric
  have himage : ((fun x : U => (⟨e x, hU ⟨x, x.2, rfl⟩⟩ : W)) '' K) =
      metricSourceCompactSet (I := I) Phi k (e '' ((Subtype.val : U → S) '' K)) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, hx, Subtype.ext hy⟩
  have hsup := metricDerivNormSupOn_fixedDomainPullback e U W hU
    (canonicalSourceData Phi k).pullbackMetric (canonicalSourceData Phi k).limitMetric
    (canonicalSourceData Phi k).referenceMetric K p
  rw [himage] at hsup
  have hnorm := congrArg
    (fun gs : SmoothRiemannianMetric J U ×
        (SmoothRiemannianMetric J U × SmoothRiemannianMetric J U) =>
      metricDerivNormSupOn (I := J) K p gs.1 gs.2.1 gs.2.2)
    (congrArg₂ Prod.mk (canonicalSource_fixedDomain_pullback_eq_induced Phi e U k hU)
      (congrArg₂ Prod.mk hlimit href))
  exact hnorm.symm.trans hsup

theorem pointedMaps_eventually_fixedDomain_metric_close
    (C : MetricConvergenceData (I := I) Phi)
    (hcanonical : ∀ k : ℕ, C.domain k = canonicalSourceData Phi k)
    (e : S ≃ₘ⟮J, I⟯ L.M) (U : TopologicalSpace.Opens S)
    (Kbuffer : Set S) (hbuffer : IsCompact Kbuffer) (hUbuffer : (U : Set S) ⊆ Kbuffer)
    (K : Set U) (hK : IsCompact K) (p : ℕ) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      ∃ f : C(U, (X.obj (subseq k)).M), ∃ hf : IsSmoothEmbedding J I ∞ f,
        (∀ x : U, f x = Phi.map k (e x)) ∧
        metricDerivNormSupOn (I := J) K p
          (immersionInducedMetric (X.obj (subseq k)).metric hf.isImmersion)
          ((Diffeomorph.pullbackMetricCross L.metric e).restrictOpen (I := J) U)
          ((Diffeomorph.pullbackMetricCross L.metric e).restrictOpen (I := J) U) < epsilon := by
  obtain ⟨kb, hkb⟩ := Phi.source_subset (hbuffer.image e.continuous)
  have hKimage : IsCompact (e '' ((Subtype.val : U → S) '' K)) :=
    (hK.image continuous_subtype_val).image e.continuous
  obtain ⟨kc, hkc⟩ := C.converges _ hKimage p epsilon hepsilon
  refine ⟨max kb kc, fun k hk => ?_⟩
  have hU : e '' (U : Set S) ⊆ Phi.source k :=
    (image_mono hUbuffer).trans (hkb k ((le_max_left kb kc).trans hk))
  let f := pointedDomainEmbedding Phi e U k hU
  have hf : IsSmoothEmbedding J I ∞ f :=
    pointedMaps_restrict_isSmoothEmbedding Phi e U k hU
  refine ⟨f, hf, fun _ => rfl, ?_⟩
  have hclose := (hkc k ((le_max_right kb kc).trans hk)).2
  rw [hcanonical k] at hclose
  exact (canonicalSource_fixedDomain_sup_eq Phi e U k hU K p).trans_lt hclose

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/DomainMetric.lean ======
