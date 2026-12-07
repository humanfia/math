-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/LocalExponential.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/Injectivity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardParabolicNoncollapse.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Geodesic.Naturality.LocalIsometry.Geodesic
import Submission.DG.Geometry.Exponential.Intrinsic.Geodesic.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.InitialVolumeHorizon
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.Distance
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.EndTranslations
import Submission.DG.Geometry.Exponential.MinimizingGeodesic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompleteNoncollapse
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.DerivativeBounds
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/LocalExponential.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NeZero (Module.finrank ℝ F)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N] [BoundarylessManifold J N]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem geoEq_restrictOpen_iff (g : SmoothRiemannianMetric I M)
    (U : Opens M) (γ : ℝ → U) (t : ℝ) :
    HasGeodesicEquationAt (g.restrictOpen U) γ t ↔
      HasGeodesicEquationAt g (fun s => (γ s : M)) t := by
  simpa only [IsGeodesicOn, mem_singleton_iff, forall_eq] using
    (geodesicOn_open_iff g U γ ({t} : Set ℝ))

omit [NeZero (Module.finrank ℝ F)] in
private theorem geoEq_map_partialIso (g : SmoothRiemannianMetric I M)
    (g' : SmoothRiemannianMetric J N) (Φ : PartialDiffeomorph I J M N ∞)
    (U : Opens M) (hU : (U : Set M) ⊆ Φ.source)
    (hpres : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      g.inner x v w = g'.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {γ : ℝ → M} {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (hγt : γ t ∈ U) (hgeo : HasGeodesicEquationAt g γ t) :
    HasGeodesicEquationAt g' (fun s => Φ (γ s)) t := by
  classical
  let V : Opens N := ⟨(Φ : M → N) '' (U : Set M), image_opens_isOpen Φ hU⟩
  let Ψ : Diffeomorph I J U V ∞ := PartialDiffeomorph.toOpensDiffeo Φ hU
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen J V.isOpen)
  let γU : ℝ → U := fun s => if hs : γ s ∈ U then ⟨γ s, hs⟩ else ⟨γ t, hγt⟩
  have hmem : ∀ᶠ s in 𝓝 t, γ s ∈ U :=
    hγ.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds hγt)
  have hval : (fun s => (γU s : M)) =ᶠ[𝓝 t] γ := by
    filter_upwards [hmem] with s hs
    simp only [γU, dite_eq_left hs]
  have hγU : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γU t := by
    have h := codRestr_contMDiffAt (V := U) (fun s => (γU s).property)
      (hγ.congr_of_eventuallyEq hval)
    simpa only [Subtype.coe_eta] using h
  have hgeoU : HasGeodesicEquationAt (g.restrictOpen U) γU t :=
    (geoEq_restrictOpen_iff g U γU t).mpr
      (HasGeodesicEquationAt.congr_of_eventuallyEq_at hval.eq_of_nhds hval hgeo)
  have hpresΨ : ∀ (x : U) (v w : TangentSpace I x),
      (g.restrictOpen U).inner x v w = (g'.restrictOpen V).inner (Ψ x)
        (mfderiv I J Ψ x v) (mfderiv I J Ψ x w) := by
    intro x v w
    rw [SmoothRiemannianMetric.restrictOpen_inner,
      SmoothRiemannianMetric.restrictOpen_inner,
      PartialDiffeomorph.mfderiv_toOpensDiffeo,
      PartialDiffeomorph.mfderiv_toOpensDiffeo]
    exact hpres x x.property v w
  have hV := geoEq_map_localIso (g.restrictOpen U) (g'.restrictOpen V)
    Ψ.isLocalDiffeomorph hpresΨ γU t hγU hgeoU
  have hN := (geoEq_restrictOpen_iff g' V (fun s => Ψ (γU s)) t).mp hV
  have heq : (fun s => Φ (γ s)) =ᶠ[𝓝 t] (fun s => (Ψ (γU s) : N)) := by
    filter_upwards [hval] with s hs
    change Φ (γ s) = Φ (γU s : M)
    exact congrArg (Φ : M → N) hs.symm
  exact HasGeodesicEquationAt.congr_of_eventuallyEq_at heq.eq_of_nhds heq hN

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : N => TangentSpace J x)]
  [PseudoEMetricSpace N] [IsRiemannianManifold J N] [CompleteSpace N]
  [IsContinuousRiemannianBundle F (fun x : N => TangentSpace J x)]

theorem map_geodesic_end_eq_expMapIntrinsic (g : SmoothRiemannianMetric I M)
    (g' : SmoothRiemannianMetric J N) (hnorm' : IsMetricNorm g')
    (Φ : PartialDiffeomorph I J M N ∞) (U : Opens M) (hU : (U : Set M) ⊆ Φ.source)
    (hpres : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      g.inner x v w = g'.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {γ : ℝ → M} (hcont : ContinuousOn γ (Icc (-1 : ℝ) 1))
    (hgeo : IsGeodesicOn g γ (Ioo (-1 : ℝ) 1))
    (hstay : MapsTo γ (Icc (-1 : ℝ) 1) U) :
    Φ (γ 1) = expMapIntrinsic g' hnorm' (Φ (γ 0))
      (mfderiv I J Φ (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ))) := by
  have hcontMap : ContinuousOn (fun t => Φ (γ t)) (Icc (-1 : ℝ) 1) :=
    Φ.contMDiffOn_toFun.continuousOn.comp hcont (fun t ht => hU (hstay ht))
  have hgeoMap : IsGeodesicOn g' (fun t => Φ (γ t)) (Ioo (-1 : ℝ) 1) := by
    intro t ht
    exact geoEq_map_partialIso g g' Φ U hU hpres
      (isGeodesicOn_contMDiffAt_infty g isOpen_Ioo ht hgeo
        (hcont.mono Ioo_subset_Icc_self))
      (hstay (Ioo_subset_Icc_self ht)) (hgeo t ht)
  apply geo_end_eq_intr g' hnorm' (Φ (γ 0)) _ hcontMap hgeoMap rfl
  have hγ0 := (isGeodesicOn_contMDiffAt_infty g isOpen_Ioo
    (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1) hgeo
    (hcont.mono Ioo_subset_Icc_self)).mdifferentiableAt (by decide)
  have hΦ0 := Φ.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    (hU (hstay (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)))
  exact congrArg (fun D => D (1 : ℝ)) (mfderiv_comp 0 hΦ0 hγ0)

variable [NeZero (Module.finrank ℝ E)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem expMapIntrinsic_map_partialIso (g : SmoothRiemannianMetric I M)
    (g' : SmoothRiemannianMetric J N) (hnorm : IsMetricNorm g) (hnorm' : IsMetricNorm g')
    (Φ : PartialDiffeomorph I J M N ∞) (U : Opens M) (hU : (U : Set M) ⊆ Φ.source)
    (hpres : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      g.inner x v w = g'.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    (p : M) (v : TangentSpace I p)
    (hstay : MapsTo (intrinsicGeodesic g hnorm p v) (Icc (-1 : ℝ) 1) U) :
    Φ (expMapIntrinsic g hnorm p v) =
      expMapIntrinsic g' hnorm' (Φ p) (mfderiv I J Φ p v) := by
  have h := map_geodesic_end_eq_expMapIntrinsic g g' hnorm' Φ U hU hpres
    (intrinsicGeodesic_continuous g hnorm p v).continuousOn
    ((intrinsicGeodesic_isGeodesic g hnorm p v).isGeodesicOn _) hstay
  let endpoint : M → E → N := fun q w =>
    expMapIntrinsic g' hnorm' (Φ q) (mfderiv I J Φ q (show TangentSpace I q from w))
  have hfinish := congrArg₂ endpoint (intrinsicGeodesic_zero g hnorm p v)
    (intrinsicGeodesic_mfderiv_zero g hnorm p v)
  exact h.trans hfinish

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/LocalExponential.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/Injectivity.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.StandardCap

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance capBundle : RiemannianBundle (fun x : E3 => TangentSpace (𝓡 3) x) :=
  ⟨metric.toRiemannianMetric⟩

private local instance capContinuous :
    IsContinuousRiemannianBundle E3 (fun x : E3 => TangentSpace (𝓡 3) x) :=
  ⟨metric.inner, metric.contMDiff.continuous, fun _ _ _ => rfl⟩

private abbrev capSpace : EMetricSpace E3 := EMetricSpace.ofRiemannianMetric (𝓡 3) E3

private local instance capPseudo : PseudoEMetricSpace E3 := capSpace.toPseudoEMetricSpace

private local instance capComplete : @CompleteSpace E3 capSpace.toUniformSpace :=
  metric_complete.complete

private theorem cap_enorm (p : E3) (v : TangentSpace (𝓡 3) p) :
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (metric.inner p v v)) := by
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

private theorem intrinsicGeodesic_radial_bound (p z : E3) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    |‖intrinsicGeodesic metric cap_enorm p (normalFrame metric p z) t‖ - ‖p‖| ≤ ‖z‖ := by
  have hdist : riemannianEDistOf metric p
      (intrinsicGeodesic metric cap_enorm p (normalFrame metric p z) t) ≤
      ENNReal.ofReal ‖z‖ := by
    by_cases ht0 : 0 ≤ t
    · have h := intrinsicGeodesic_riemannianEDist_le metric cap_enorm p
        (normalFrame metric p z) ht0
      rw [intrinsicGeodesic_zero metric cap_enorm p (normalFrame metric p z),
        normalFrame_sqrt metric p z, sub_zero] at h
      exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg z) ht.2))
    · have h := intrinsicGeodesic_riemannianEDist_le metric cap_enorm p
        (normalFrame metric p z) (le_of_lt (lt_of_not_ge ht0))
      rw [intrinsicGeodesic_zero metric cap_enorm p (normalFrame metric p z),
        normalFrame_sqrt metric p z, zero_sub] at h
      rw [riemannianEDist_comm] at h
      exact h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right (norm_nonneg z) (by linarith [ht.1])))
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg z)).mp
    ((radial_difference_le_edist p _).trans hdist)

private theorem injectivityRadius_le_of_partialIso
    (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (U : Opens E3) (hU : (U : Set E3) ⊆ Φ.source)
    (hpres : ∀ x ∈ U, ∀ v w : TangentSpace (𝓡 3) x,
      metric.inner x v w = metric.inner (Φ x)
        (mfderiv (𝓡 3) (𝓡 3) Φ x v) (mfderiv (𝓡 3) (𝓡 3) Φ x w))
    (p : E3) (hp : p ∈ U) (ρ : ℝ)
    (hρ : ENNReal.ofReal ρ < intrinsicInjRadius metric cap_enorm (Φ p))
    (hstay : ∀ z : E3, ‖z‖ < ρ →
      MapsTo (intrinsicGeodesic metric cap_enorm p (normalFrame metric p z))
        (Icc (-1 : ℝ) 1) U) :
    ENNReal.ofReal ρ ≤ intrinsicInjRadius metric cap_enorm p := by
  let D := (Φ.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (hU hp)).mfderivToContinuousLinearEquiv
    (by decide : (∞ : WithTop ℕ∞) ≠ 0)
  let T : E3 ≃L[ℝ] E3 :=
    ((normalFrame metric p).trans D).trans (normalFrame metric (Φ p)).symm
  have hT (z : E3) : normalFrame metric (Φ p) (T z) =
      mfderiv (𝓡 3) (𝓡 3) Φ p (normalFrame metric p z) := by
    exact (normalFrame metric (Φ p)).apply_symm_apply _
  have hnorm (z : E3) : ‖T z‖ = ‖z‖ := by
    have hsq : ‖T z‖ ^ 2 = ‖z‖ ^ 2 := calc
      ‖T z‖ ^ 2 = metric.inner (Φ p)
          (normalFrame metric (Φ p) (T z)) (normalFrame metric (Φ p) (T z)) :=
        (normalFrame_normSq metric (Φ p) (T z)).symm
      _ = metric.inner (Φ p) (mfderiv (𝓡 3) (𝓡 3) Φ p (normalFrame metric p z))
          (mfderiv (𝓡 3) (𝓡 3) Φ p (normalFrame metric p z)) := by rw [hT]
      _ = metric.inner p (normalFrame metric p z) (normalFrame metric p z) :=
        (hpres p hp _ _).symm
      _ = ‖z‖ ^ 2 := normalFrame_normSq metric p z
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  apply le_intrInjRadius metric cap_enorm p
  change Set.InjOn (intrinsicFramedExp metric cap_enorm p) _
  rw [Metric.eball_ofReal]
  intro v hv w hw heq
  have hvnorm : ‖v‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hwnorm : ‖w‖ < ρ := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  have hmap (z : E3) (hz : ‖z‖ < ρ) :
      Φ (intrinsicFramedExp metric cap_enorm p z) =
        intrinsicFramedExp metric cap_enorm (Φ p) (T z) := by
    rw [intrinsicFrame_apply, intrinsicFrame_apply, hT]
    exact expMapIntrinsic_map_partialIso metric metric cap_enorm cap_enorm Φ U hU hpres
      p (normalFrame metric p z) (hstay z hz)
  apply T.injective
  apply intrinsicInjOn_ball metric cap_enorm (Φ p) hρ
  · simpa only [Metric.mem_ball, dist_zero_right, hnorm] using hvnorm
  · simpa only [Metric.mem_ball, dist_zero_right, hnorm] using hwnorm
  · exact (hmap v hvnorm).symm.trans ((congrArg (Φ : E3 → E3) heq).trans (hmap w hwnorm))

theorem exists_pos_le_intrinsicInjectivityRadius :
    ∃ ι : ℝ, 0 < ι ∧ ∀ p : E3,
      ENNReal.ofReal ι ≤ intrinsicInjectivityRadius metric metric_complete p := by
  obtain ⟨σ, hσ, hcompact⟩ := exists_pos_le_intrinsicInjectivityRadius_on_compact
    metric metric_complete (isCompact_closedBall (0 : E3) (transitionEnd + 2))
  let ι : ℝ := min (σ / 2) (1 / 2)
  have hι : 0 < ι := lt_min (half_pos hσ) (by norm_num)
  have hισ : ι < σ := (min_le_left _ _).trans_lt (half_lt_self hσ)
  have hιhalf : ι ≤ 1 / 2 := min_le_right _ _
  have hbound (q : E3) (hq : ‖q‖ ≤ transitionEnd + 2) :
      ENNReal.ofReal σ ≤ intrinsicInjectivityRadius metric metric_complete q :=
    hcompact q (by simpa only [Metric.mem_closedBall, dist_zero_right] using hq)
  refine ⟨ι, hι, fun p => ?_⟩
  by_cases hp : ‖p‖ ≤ transitionEnd + 1
  · exact (ENNReal.ofReal_le_ofReal hισ.le).trans (hbound p (by linarith))
  · have hpend : transitionEnd < ‖p‖ := by linarith [lt_of_not_ge hp]
    let s : ℝ := transitionEnd + 2 - ‖p‖
    have hpin : p ∈ endTranslationDomain s := mem_endTranslationDomain_to_fixed_radius hpend
    have href : ‖radialTranslationDiffeomorph s p‖ = transitionEnd + 2 :=
      endTranslationDiffeomorph_norm_to_fixed_radius hpend
    have hrefInj : ENNReal.ofReal ι <
        intrinsicInjRadius metric cap_enorm (radialTranslationDiffeomorph s p) :=
      ((ENNReal.ofReal_lt_ofReal_iff hσ).mpr hισ).trans_le (hbound _ href.le)
    change ENNReal.ofReal ι ≤ intrinsicInjRadius metric cap_enorm p
    apply injectivityRadius_le_of_partialIso (radialTranslationDiffeomorph s)
      (endTranslationDomain s) (endTranslationDomain_subset_source s)
      (endTranslationDiffeomorph_metric_inner s) p hpin ι hrefInj
    intro z hz t ht
    have hrad := intrinsicGeodesic_radial_bound p z ht
    have hlower := (abs_le.mp hrad).1
    change transitionEnd < ‖intrinsicGeodesic metric cap_enorm p (normalFrame metric p z) t‖ ∧
      transitionEnd < ‖intrinsicGeodesic metric cap_enorm p (normalFrame metric p z) t‖ + s
    constructor
    · linarith [lt_of_not_ge hp]
    · dsimp only [s]
      linarith

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/Injectivity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardParabolicNoncollapse.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Riemannian
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.PDE.RicciFlow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def parabolicCapCurvatureBound : ℝ :=
  Classical.choose (DifferentialGeometry.PDE.RicciFlow.StandardCap.exists_pos_bound_iterCov_metricRm04 0)

private def parabolicCapInjectivityBound : ℝ :=
  Classical.choose DifferentialGeometry.PDE.RicciFlow.StandardCap.exists_pos_le_intrinsicInjectivityRadius

def standardParabolicNoncollapseCoeff : ℝ :=
  boundedGeometryNoncollapseCoeff 3 1 parabolicCapCurvatureBound parabolicCapInjectivityBound

theorem standardParabolicNoncollapseCoeff_pos : 0 < standardParabolicNoncollapseCoeff := by
  have hK : 0 < parabolicCapCurvatureBound :=
    (Classical.choose_spec
      (DifferentialGeometry.PDE.RicciFlow.StandardCap.exists_pos_bound_iterCov_metricRm04 0)).1
  have hc : 0 < parabolicCapInjectivityBound :=
    (Classical.choose_spec
      DifferentialGeometry.PDE.RicciFlow.StandardCap.exists_pos_le_intrinsicInjectivityRadius).1
  exact boundedGeometryNoncollapseCoeff_pos 3 1 _ _ zero_lt_one hK hc

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem standard_uniform_parabolic_noncollapse :
    Nonempty StandardSolution ∧ 0 < standardParabolicNoncollapseCoeff ∧
      ∀ S : PartialStandardSolution,
        ∀ time : RealTimeInterval.FlowTime (lifetimeInterval S.lifetime S.lifetime_pos),
          (time : ℝ) < 1 → ∀ B : FlowMetricBall S.toSolutionOn time,
            B.radius ≤ 1 →
            Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ S.domain →
            (∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ z ∈ B.set,
              Real.sqrt (FlowMetricBall.rmNormSq S.toSolutionOn t z) ≤ (B.radius ^ 2)⁻¹) →
            B.IsKappaNoncollapsed standardParabolicNoncollapseCoeff := by
  let : NeZero (Module.finrank ℝ E3) := ⟨by simp⟩
  have hK : 0 < parabolicCapCurvatureBound :=
    (Classical.choose_spec
      (DifferentialGeometry.PDE.RicciFlow.StandardCap.exists_pos_bound_iterCov_metricRm04 0)).1
  have hc : 0 < parabolicCapInjectivityBound :=
    (Classical.choose_spec
      DifferentialGeometry.PDE.RicciFlow.StandardCap.exists_pos_le_intrinsicInjectivityRadius).1
  refine ⟨standard_solution_nonempty, standardParabolicNoncollapseCoeff_pos, ?_⟩
  intro S time htimeOne B _hradius hslab hRm
  have htime := (mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos (time : ℝ)).mp
    time.property
  have hnonneg : (lifetimeInterval S.lifetime S.lifetime_pos).carrier ⊆ Ici (0 : ℝ) := by
    intro t ht
    exact ((mem_lifetimeInterval_carrier S.lifetime S.lifetime_pos t).mp ht).1
  have hleft : 0 ≤ (time : ℝ) - B.radius ^ 2 :=
    hnonneg (hslab ⟨le_rfl, sub_le_self _ (sq_nonneg _)⟩)
  have htimePos : 0 < (time : ℝ) := by
    have hr2 : 0 < B.radius ^ 2 := sq_pos_of_pos B.radius_pos
    linarith only [hleft, hr2]
  have hfull : Icc (0 : ℝ) (time : ℝ) ⊆ S.domain :=
    (Icc_subset_lifetimeInterval_iff S.lifetime S.lifetime_pos (time : ℝ) htime.1).mpr htime.2
  have hregular : Ioc (0 : ℝ) (time : ℝ) ⊆
      (lifetimeInterval S.lifetime S.lifetime_pos).regular := by
    intro t ht
    exact (mem_lifetimeInterval_regular S.lifetime S.lifetime_pos t).mpr
      ⟨ht.1, (ENNReal.ofReal_le_ofReal ht.2).trans_lt htime.2⟩
  have hcomplete : ∀ t ∈ Icc (0 : ℝ) (time : ℝ),
      RiemannianMetricComplete (I := 𝓡 3) (S.toSolutionOn.base.metric t) :=
    fun t ht ↦ S.complete t (hfull ht)
  obtain ⟨Q, _hQ, hbound⟩ := S.curvature_bound (time : ℝ) htime.1 htime.2
  have hbounded : ∃ Q' : ℝ, ∀ t ∈ Icc (0 : ℝ) (time : ℝ), ∀ z : E3,
      normSq0S (I := 𝓡 3) (S.toSolutionOn.base.metric t) z 4
        (S.toSolutionOn.base.rm04 t z) ≤ Q' :=
    ⟨Q ^ 2, fun t ht z ↦ (Real.sqrt_le_iff.mp (hbound t ht z)).2⟩
  have hinit : ∀ z : E3, Real.sqrt (normSq0S (I := 𝓡 3)
      (S.toSolutionOn.base.metric 0) z 4 (S.toSolutionOn.base.rm04 0 z)) ≤
        parabolicCapCurvatureBound := by
    intro z
    change Real.sqrt (normSq0S (S.metric 0) z 4 (metricRm04 (S.metric 0) z)) ≤ _
    rw [S.initial]
    exact (Classical.choose_spec
      (DifferentialGeometry.PDE.RicciFlow.StandardCap.exists_pos_bound_iterCov_metricRm04 0)).2 z
  have hInj : ∀ p : E3, ENNReal.ofReal parabolicCapInjectivityBound ≤
      intrinsicInjectivityRadiusOf (S.toSolutionOn.base.metric 0)
        (hcomplete 0 ⟨le_rfl, htimePos.le⟩) p := by
    intro p
    simpa only [parabolicCapInjectivityBound, intrinsicInjectivityRadiusOf_model_eq,
      PartialStandardSolution.toSolutionOn_metric, S.initial] using
        (Classical.choose_spec
          DifferentialGeometry.PDE.RicciFlow.StandardCap.exists_pos_le_intrinsicInjectivityRadius).2 p
  have hRmSq : ∀ t ∈ Icc ((time : ℝ) - B.radius ^ 2) (time : ℝ), ∀ z ∈ B.set,
      B.radius ^ 4 * FlowMetricBall.rmNormSq S.toSolutionOn t z ≤ 1 := by
    intro t ht z hz
    have hsquare := (Real.sqrt_le_iff.mp (hRm t ht z hz)).2
    calc
      _ ≤ B.radius ^ 4 * ((B.radius ^ 2)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left hsquare (pow_nonneg B.radius_pos.le _)
      _ = 1 := by
        rw [inv_pow, ← div_eq_mul_inv, ← pow_mul]
        norm_num [B.radius_pos.ne']
  have h := fixed_terminal_ball_noncollapsed_complete 1
    parabolicCapCurvatureBound parabolicCapInjectivityBound zero_lt_one hK hc
    S.toSolutionOn S.isSolutionOn time htimePos htimeOne.le
    hnonneg hfull hregular hcomplete hbounded hinit hInj B hslab hRmSq
  simpa only [finrank_euclideanSpace, Fintype.card_fin, standardParabolicNoncollapseCoeff] using h

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/StandardParabolicNoncollapse.lean ======
