-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Measure/PullbackPartial.lean, DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/Volume.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientReducedVolumeTightness.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowReducedVolume.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowDensityFlux.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Measure.OpenSubtypeVolume
import Submission.DG.Analysis.Integration.Measure.PullbackCross
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Opens
import Submission.DG.Topology.SigmaCompactOpen
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
import Submission.DG.Analysis.Integration.Measure.Riemannian.MetricConvergence
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Compactness.MetricExtension
import Submission.DG.Geometry.Metric.Pullback.PartialDiffeomorph.CompactExtension
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Continuity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostTwoPoint
import Submission.DG.Analysis.Integration.Measure.Riemannian.GaussianTail
import Submission.DG.Analysis.Integration.Integral.CutoffProfile
import Submission.DG.Analysis.Integration.Measure.VolumeDensityIntegrability
import Submission.DG.Analysis.Integration.Measure.VolumeDensityContinuity
import Submission.DG.Geometry.Metric.Family.Continuity
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientAsymptoticReducedVolume
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardFlowReducedLength
import Submission.DG.Analysis.Integration.Integral.GradientCutoff
import Submission.DG.Geometry.Compactness.CheegerGromov.Pointed.Convergence.AmbientQuadraticControl

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/PullbackPartial.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Integral.Measure

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : Opens M) : MeasurableSpace U := borel U
private local instance (U : Opens M) : BorelSpace U := ⟨rfl⟩
private local instance (V : Opens N) : MeasurableSpace V := borel V
private local instance (V : Opens N) : BorelSpace V := ⟨rfl⟩

theorem setLIntegral_image_partialDiffeomorph
    (Phi : PartialDiffeomorph I J M N ∞)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (U : Opens M) (hU : (U : Set M) ⊆ Phi.source)
    (hmetric : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (Phi x) (mfderiv I J Phi x v) (mfderiv I J Phi x w))
    {A : Set M} (hA : MeasurableSet A) (hAU : A ⊆ U) (f : N → ℝ≥0∞) :
    ∫⁻ y in Phi '' A, f y ∂riemannianVolumeMeasure (I := J) (M := N) h =
      ∫⁻ x in A, f (Phi x) ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let V : Opens N := ⟨Phi '' (U : Set M), image_opens_isOpen Phi hU⟩
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen J V.isOpen)
  let e : U ≃ₘ⟮I, J⟯ V := PartialDiffeomorph.toOpensDiffeo Phi hU
  have hpull : g.restrictOpen U = Diffeomorph.pullbackMetricCross (h.restrictOpen V) e := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner]
    change g.inner (x : M) v w = h.inner (Phi x) (mfderiv I J e x v) (mfderiv I J e x w)
    rw [PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU,
      PartialDiffeomorph.mfderiv_toOpensDiffeo Phi hU]
    exact hmetric x x.property v w
  have himage : MeasurableSet (Phi '' A) := by
    have hv : MeasurableEmbedding (Subtype.val : V → N) :=
      V.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel V)
    have he : MeasurableEmbedding (e : U → V) := e.toHomeomorph.measurableEmbedding
    have hm := hv.measurableSet_image.mpr
      (he.measurableSet_image.mpr ((continuous_subtype_val : Continuous (Subtype.val : U → M)).measurable hA))
    have hset : (Subtype.val : V → N) '' (e '' ((Subtype.val : U → M) ⁻¹' A)) = Phi '' A := by
      ext y
      constructor
      · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨e ⟨x, hAU hx⟩, ⟨⟨x, hAU hx⟩, hx, rfl⟩, rfl⟩
    rwa [hset] at hm
  have hpre : e.symm ⁻¹' (Subtype.val ⁻¹' A) = (Subtype.val : V → N) ⁻¹' (Phi '' A) := by
    ext y
    constructor
    · intro hy
      exact ⟨(e.symm y : M), hy, congrArg Subtype.val (e.apply_symm_apply y)⟩
    · rintro ⟨x, hx, heq⟩
      have hxy : e (⟨x, hAU hx⟩ : U) = y := Subtype.ext heq
      have hxy' : e.symm y = (⟨x, hAU hx⟩ : U) := by
        rw [← hxy, e.symm_apply_apply]
      change (e.symm y : M) ∈ A
      rw [hxy']
      exact hx
  have he : MeasurableEmbedding (e.symm : V → U) := e.symm.toHomeomorph.measurableEmbedding
  have hchange := he.lintegral_map
    (μ := (riemannianVolumeMeasure (I := J) (M := V) (h.restrictOpen V)).restrict
      (e.symm ⁻¹' (Subtype.val ⁻¹' A)))
    (fun x : U => f (Phi (x : M)))
  rw [← he.restrict_map,
    ← riemannianVolumeMeasure_pullback_cross (h.restrictOpen V) e, ← hpull, hpre] at hchange
  have hfun (y : V) : f (Phi (e.symm y : M)) = f (y : N) :=
    congrArg f (congrArg Subtype.val (e.apply_symm_apply y))
  simp only [hfun] at hchange
  rw [Geometry.Measure.setLIntegral_restrictOpen g U hA hAU (fun x => f (Phi x))] at hchange
  rw [Geometry.Measure.setLIntegral_restrictOpen h V himage (image_mono hAU) f] at hchange
  exact hchange.symm

end DifferentialGeometry.Integral.Measure
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/PullbackPartial.lean ======

-- ====== begin DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/Volume.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.CheegerGromovCompactness

open Integral.Measure

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    BorelSpace P.M := ⟨rfl⟩

theorem PointedRiemannianConvergenceMaps.tendsto_setLIntegral_image
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {phi : ℕ → ℕ} (Phi : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    {K : Set P.M} (hK : IsCompact K)
    (fs : ∀ i, (X.obj i).M → ℝ≥0∞) (hmeas : ∀ i, Measurable (fs i))
    {f : P.M → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hbound : ∀ᶠ i in atTop, ∀ x ∈ K, fs (phi i) (Phi.map i x) ≤ B)
    (hlim : ∀ x ∈ K, Tendsto (fun i => fs (phi i) (Phi.map i x)) atTop (𝓝 (f x))) :
    Tendsto (fun i => ∫⁻ y in Phi.map i '' K, fs (phi i) y
      ∂riemannianVolumeMeasure (I := I) (M := (X.obj (phi i)).M) (X.obj (phi i)).metric)
      atTop (𝓝 (∫⁻ x in K, f x ∂riemannianVolumeMeasure (I := I) (M := P.M) P.metric)) := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : IsManifold I 1 P.M := IsManifold.of_le (n := ∞) (by decide)
  let _ : LocallyCompactSpace P.M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨N, hN⟩ := Phi.source_subset hK'
  have hsrc (i : ℕ) : K' ⊆ (Phi.partialDiffeomorph (i + N)).source := hN (i + N) (by omega)
  choose gs hgs using fun i => exists_smooth_riemannian_metric_eq_pullback_on_compact
    (Phi.partialDiffeomorph (i + N)) hK' (hsrc i) (X.obj (phi (i + N))).metric P.metric
  let U : Opens P.M := ⟨interior K', isOpen_interior⟩
  have hU (i : ℕ) : (U : Set P.M) ⊆ (Phi.partialDiffeomorph (i + N)).source :=
    interior_subset.trans (hsrc i)
  have hmetric : TendstoUniformlyOn (fun i x => metricDerivNorm (I := I) 0 (gs i) P.metric P.metric x)
      (fun _ => 0) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := C.converges K hK 0 ε hε
    filter_upwards [eventually_ge_atTop k] with i hi
    have hb := (hk (i + N) (by omega)).2
    rw [hcanonical (i + N), canonicalSourceData_derivNormSupOn_eq_of_pullback
      Phi (i + N) (gs i) K U 0 U.isOpen hKK' (hU i)
      (fun x hx v w => hgs i x (interior_subset hx) v w)] at hb
    intro x hx
    have hn : 0 ≤ metricDerivNorm (I := I) 0 (gs i) P.metric P.metric x := Real.sqrt_nonneg _
    have hp := derivNorm_le_sup (I := I) hK (a := 0) (p := 0) le_rfl
      (gs i) P.metric P.metric (x := x) hx
    simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hn] using hp.trans_lt hb
  let μ := riemannianVolumeMeasure (I := I) (M := P.M) P.metric
  let _ : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts P.metric
  have hfs : ∀ᶠ i in atTop, AEMeasurable
      (fun x => fs (phi (i + N)) (Phi.map (i + N) x)) (μ.restrict K) := by
    apply Eventually.of_forall
    intro i
    apply (hmeas _).comp_aemeasurable
    exact ((Phi.partialDiffeomorph (i + N)).contMDiffOn_toFun.continuousOn.mono
      (hKK'.trans (hU i))).aemeasurable hK.measurableSet
  have hb : ∀ᶠ i in atTop, ∀ᵐ x ∂μ.restrict K,
      fs (phi (i + N)) (Phi.map (i + N) x) ≤ B := by
    filter_upwards [(tendsto_add_atTop_nat N).eventually hbound] with i hi
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hi x hx
  have hfin : ∫⁻ _ in K, B ∂μ ≠ ⊤ := by
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top hB hK.measure_lt_top.ne
  have hl : ∀ᵐ x ∂μ.restrict K,
      Tendsto (fun i => fs (phi (i + N)) (Phi.map (i + N) x)) atTop (𝓝 (f x)) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (hlim x hx).comp (tendsto_add_atTop_nat N)
  have hd := tendsto_setLIntegral_of_dominated_convergence_of_metricDerivNorm gs P.metric
    hK.measurableSet hmetric (fun _ => B) hfs hb hfin hl
  rw [← tendsto_add_atTop_iff_nat N]
  apply hd.congr'
  apply Eventually.of_forall
  intro i
  dsimp only
  exact (setLIntegral_image_partialDiffeomorph (Phi.partialDiffeomorph (i + N))
    (gs i) (X.obj (phi (i + N))).metric U (hU i)
    (fun x hx v w => hgs i x (interior_subset hx) v w)
    hK.measurableSet hKK' (fs (phi (i + N)))).symm

theorem PointedRiemannianConvergenceMaps.lintegral_eq_of_tendsto_of_tightness
    [NeZero (Module.finrank ℝ E)]
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {phi : ℕ → ℕ} (Phi : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hcomplete : MetricComplete P)
    (fs : ∀ i, (X.obj i).M → ℝ≥0∞) (hmeas : ∀ i, Measurable (fs i))
    {f : P.M → ℝ≥0∞}
    (hbound : ∀ K : Set P.M, IsCompact K → ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ᶠ i in atTop, ∀ x ∈ K, fs (phi i) (Phi.map i x) ≤ B)
    (hlim : ∀ x, Tendsto (fun i => fs (phi i) (Phi.map i x)) atTop (𝓝 (f x)))
    {b : ℝ≥0∞}
    (htotal : Tendsto (fun i => ∫⁻ x, fs (phi i) x
      ∂riemannianVolumeMeasure (I := I) (M := (X.obj (phi i)).M) (X.obj (phi i)).metric)
      atTop (𝓝 b))
    (htight : ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ᶠ i in atTop,
      ∫⁻ x in (riemannianBallOf (X.obj (phi i)).metric (X.obj (phi i)).basepoint R)ᶜ,
        fs (phi i) x
        ∂riemannianVolumeMeasure (I := I) (M := (X.obj (phi i)).M) (X.obj (phi i)).metric ≤ ε) :
    ∫⁻ x, f x ∂riemannianVolumeMeasure (I := I) (M := P.M) P.metric = b := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let ν := riemannianVolumeMeasure (I := I) (M := P.M) P.metric
  let μ (i : ℕ) :=
    riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
  have hlocal (K : Set P.M) (hK : IsCompact K) :
      Tendsto (fun i => ∫⁻ x in Phi.map i '' K, fs (phi i) x ∂μ (phi i)) atTop
        (𝓝 (∫⁻ x in K, f x ∂ν)) := by
    obtain ⟨B, hB, hb⟩ := hbound K hK
    exact Phi.tendsto_setLIntegral_image C hcanonical hK fs hmeas hB hb (fun x _ => hlim x)
  have hlocalBound (K : Set P.M) (hK : IsCompact K) : ∫⁻ x in K, f x ∂ν ≤ b := by
    apply le_of_tendsto_of_tendsto (hlocal K hK) htotal
    exact Eventually.of_forall fun i => setLIntegral_le_lintegral _ _
  apply le_antisymm
  · calc
      _ = ∫⁻ x in ⋃ n, compactCovering P.M n, f x ∂ν := by
        rw [iUnion_compactCovering, setLIntegral_univ]
      _ = ⨆ n, ∫⁻ x in compactCovering P.M n, f x ∂ν :=
        setLIntegral_iUnion_of_directed f (fun m n => ⟨max m n,
          compactCovering_subset P.M (le_max_left _ _),
          compactCovering_subset P.M (le_max_right _ _)⟩)
      _ ≤ _ := iSup_le fun n => hlocalBound _ (isCompact_compactCovering P.M n)
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    obtain ⟨R, hR⟩ := htight ε (ENNReal.coe_pos.mpr hε)
    let K := riemannianClosedBallOf P.metric P.basepoint (2 * R + 1)
    have hK : IsCompact K := by
      let _ : T2Space (TangentBundle I P.M) := P.t2TangentBundle
      have hcomp : RiemannianMetricComplete P.metric := ⟨MetricComplete.complete P hcomplete⟩
      exact hcomp.closedEBall_isCompact _ _
    have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
      intro i
      rw [hcanonical]
      rfl
    have hcapture := Phi.eventually_ball_subset_image_closed_ball C href hcomplete P.basepoint
      (A := R) (L := 2) (R := 2 * R + 1) (by norm_num) (by linarith)
    have happrox : ∀ᶠ i in atTop,
        (∫⁻ x, fs (phi i) x ∂μ (phi i)) ≤
          (∫⁻ x in Phi.map i '' K, fs (phi i) x ∂μ (phi i)) + ε := by
      filter_upwards [hcapture, hR] with i hi hRi
      have hcompactImage : IsCompact (Phi.map i '' K) :=
        hK.image_of_continuousOn ((Phi.partialDiffeomorph i).contMDiffOn_toFun.continuousOn.mono hi.1)
      rw [← lintegral_add_compl _ hcompactImage.measurableSet]
      apply add_le_add le_rfl
      have hball : riemannianBallOf (X.obj (phi i)).metric (X.obj (phi i)).basepoint R ⊆
          Phi.map i '' K := by
        simpa only [PointedRiemannianConvergenceMaps.map, Phi.basepoint_map] using hi.2
      exact (lintegral_mono_set (compl_subset_compl.mpr hball)).trans hRi
    have hb := le_of_tendsto_of_tendsto htotal ((hlocal K hK).add tendsto_const_nhds) happrox
    exact hb.trans (add_le_add (setLIntegral_le_lintegral _ _) le_rfl)

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Compactness/CheegerGromov/Pointed/Convergence/Volume.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientReducedVolumeTightness.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Measure
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped ContDiff ENNReal _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private local instance : TopologicalSpace F.M := F.topology
private local instance : ChartedSpace H F.M := F.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

theorem ancient_redLength_ge_rescaled_distance_sq
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q x : F.M) {tau A : ℝ}
    (htau : 0 < tau) (hbase : redLength F.S 0 p q tau ≤ A) :
    let g := scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.base.metric (-tau))
    (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)⁻¹ * (riemannianEDistOf g q x).toReal ^ 2 - 1 - A ≤
      redLength F.S 0 p x tau := by
  have h := ancient_reducedCost_two_point_between F hF p q x htau
  simp only [one_div] at h
  change (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)⁻¹ *
    (riemannianEDistOf (I := I) (F.S.base.metric (-tau)) q x).toReal ^ 2 / tau - 1 -
    redLength F.S 0 p q tau ≤ redLength F.S 0 p x tau at h
  dsimp only
  rw [edistOf_scale, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_inv, mul_pow, inv_pow,
    Real.sq_sqrt htau.le]
  have heq : (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)⁻¹ *
      (tau⁻¹ * (riemannianEDistOf (F.S.base.metric (-tau)) q x).toReal ^ 2) =
      (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)⁻¹ * (riemannianEDistOf (F.S.base.metric (-tau)) q x).toReal ^ 2 / tau := by
    ring
  rw [heq]
  linarith

private theorem rescaled_ricci_nonnegative
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {tau : ℝ} (htau : 0 < tau) :
    RicciBoundedBelow (I := I)
      (scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.base.metric (-tau))) 0 := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro x v
  rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
  apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
  rw [metricAlgebraicCurvatureTensorAt_scaleMetric]
  apply algebraicCurvatureOperatorNonnegativeCone.smul_mem ?_ (inv_pos.mpr htau).le
  apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
    (F.S.base.metric (-tau)) x).mpr
  intro n c a b
  simpa only [SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
    hF.nonnegativeCurvatureOperator (-tau) (neg_nonpos.mpr htau.le) x n c a b

theorem ancient_lintegral_exp_neg_redLength_tail_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {tau A : ℝ}
    (htau : 0 < tau) (hbase : redLength F.S 0 p q tau ≤ A) (N : ℕ) :
    let g := scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.base.metric (-tau))
    ∫⁻ x in {x : F.M | (N : ℝ) ≤ (riemannianEDistOf g q x).toReal},
        ENNReal.ofReal (Real.exp (-redLength F.S 0 p x tau)) ∂riemannianVolumeMeasure (I := I) (M := F.M) g ≤
      ENNReal.ofReal (Real.exp (1 + A)) *
        (((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ) *
          ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)) * gaussianTail (Module.finrank ℝ E) (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)⁻¹ N := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    obtain ⟨t, ht, x, hx⟩ := hF.notFlat
    exact Tensor0SBundle.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.base.metric t) x (by norm_num : 0 < 4) (F.S.base.rm04 t x) hx⟩
  let _ : ConnectedSpace F.M := hF.connected
  let g := scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.base.metric (-tau))
  have hc : RiemannianMetricComplete (I := I) (F.S.base.metric (-tau)) :=
    ⟨hF.complete (-tau) (neg_nonpos.mpr htau.le)⟩
  have hcomplete : RiemannianMetricComplete (I := I) g :=
    hc.of_lower (inv_pos.mpr htau) (fun _ _ => le_rfl)
  have hchi : 0 < (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)⁻¹ := by positivity
  have hg := lintegral_gaussian_riemannianEDistOf_le g hcomplete q hchi
    (rescaled_ricci_nonnegative F hF htau) N
  calc
    _ ≤ ∫⁻ x in {x : F.M | (N : ℝ) ≤ (riemannianEDistOf g q x).toReal},
        ENNReal.ofReal (Real.exp (1 + A)) * ENNReal.ofReal
          (Real.exp (-(576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)⁻¹ * (riemannianEDistOf g q x).toReal ^ 2))
          ∂riemannianVolumeMeasure (I := I) (M := F.M) g := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h := ancient_redLength_ge_rescaled_distance_sq F hF p q x htau hbase
      change (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)⁻¹ * (riemannianEDistOf g q x).toReal ^ 2 - 1 - A ≤ _ at h
      linarith
    _ = ENNReal.ofReal (Real.exp (1 + A)) *
        ∫⁻ x in {x : F.M | (N : ℝ) ≤ (riemannianEDistOf g q x).toReal},
          ENNReal.ofReal (Real.exp (-(576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)⁻¹ *
            (riemannianEDistOf g q x).toReal ^ 2)) ∂riemannianVolumeMeasure (I := I) (M := F.M) g :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
      simpa only [mul_assoc, one_div] using mul_le_mul_of_nonneg_left hg
        (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (1 + A)))

theorem ancient_exp_neg_redLength_uniform_tightness
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (A : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (p q : F.M) (tau : ℝ) (htau : 0 < tau),
      redLength F.S 0 p q tau ≤ A →
      let g := scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.base.metric (-tau))
      ∫⁻ x in {x : F.M | (N : ℝ) ≤ (riemannianEDistOf g q x).toReal},
          ENNReal.ofReal (Real.exp (-redLength F.S 0 p x tau))
          ∂riemannianVolumeMeasure (I := I) (M := F.M) g ≤ ε := by
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (1 + A)) *
    (((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ) *
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹))
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (measure_ne_top volume.toSphere univ) ENNReal.ofReal_ne_top)
  have htail : Tendsto (fun N => C * gaussianTail (Module.finrank ℝ E) (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)⁻¹ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul
        (tendsto_gaussianTail (Module.finrank ℝ E) (by positivity)) (Or.inr hC)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htail.eventually (gt_mem_nhds hε))
  refine ⟨N, fun p q tau htau hbase => ?_⟩
  exact (ancient_lintegral_exp_neg_redLength_tail_le F hF p q htau hbase N).trans
    (hN N le_rfl).le

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/AncientReducedVolumeTightness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowReducedVolume.lean ======
section


set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Filter Set MeasureTheory
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    BorelSpace P.M := ⟨rfl⟩

theorem lintegral_perelmanDensity_eq_asymptoticReducedVolume_of_backward_flow_limit
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {theta : ℝ} (htheta : 0 < theta)
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) {phi : ℕ → ℕ}
    (hescape : Tendsto (tau ∘ phi) atTop atTop)
    (Phi : PointedRiemannianConvergenceMaps
      ((backwardFlowSequence F tau htau q).atTime (1 - theta)) P phi)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hcomplete : MetricComplete P) (ell : P.M → ℝ)
    (hlim : ∀ x, Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (phi i) * theta))
      atTop (𝓝 (ell x))) :
    (∫⁻ x, ENNReal.ofReal (perelmanDensity (Module.finrank ℝ E) theta ell x)
      ∂riemannianVolumeMeasure (I := I) (M := P.M) P.metric) =
        asymptoticReducedVolume F.S 0 p := by
  let _ : NeZero (Module.finrank ℝ E) := neZero_finrank_of_isAncientKappaSolution F hF
  let _ : ConnectedSpace F.M := hF.connected
  let X := (backwardFlowSequence F tau htau q).atTime (1 - theta)
  let sigma : ℕ → ℝ := fun i => tau i * theta
  have hsigma (i : ℕ) : 0 < sigma i := mul_pos (htau i) htheta
  let gs := fun i => scaleMetric (sigma i)⁻¹ (inv_pos.mpr (hsigma i))
    (F.S.base.metric (-sigma i))
  have hmetric0 (i : ℕ) : (X.obj i).metric =
      scaleMetric (tau i)⁻¹ (inv_pos.mpr (htau i)) (F.S.base.metric (-sigma i)) := by
    change ((backwardFlowSequence F tau htau q).term i).S.base.metric (1 - theta) = _
    rw [backwardFlowSequence_metric]
    congr 2
    dsimp only [sigma]
    ring
  have hmetric (i : ℕ) : (X.obj i).metric = scaleMetric theta htheta (gs i) := by
    rw [hmetric0]
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [gs, sigma, scaleMetric_inner]
    field_simp
  let fs : ∀ i, (X.obj i).M → ℝ≥0∞ := fun i x => ENNReal.ofReal
    (perelmanDensity (Module.finrank ℝ E) theta (fun y => redLength F.S 0 p y (sigma i)) x)
  let μ : ℕ → Measure F.M := fun i =>
    riemannianVolumeMeasure (I := I) (M := F.M) (X.obj i).metric
  have hnonneg (i : ℕ) (x : F.M) : 0 ≤ redLength F.S 0 p x (sigma i) := by
    obtain ⟨B, hB⟩ := hF.globalScalarBound
    apply div_nonneg _ (by positivity)
    apply lCost_nonneg_of_scalar_nonneg F.S 0 (hsigma i).le
    intro t ht y
    simpa only [zero_sub] using (hB (-t) (neg_nonpos.mpr ht.1) y).1
  have hmeas (i : ℕ) : Measurable (fs i) :=
    ENNReal.measurable_ofReal.comp
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_redLength_of_ancient F hF p (hsigma i)).neg)).measurable
  have hbound (i : ℕ) (x : F.M) : fs i x ≤
      ENNReal.ofReal (perelmanDensityPrefactor (Module.finrank ℝ E) theta) := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hnonneg i x))
  have htotal : Tendsto (fun i => ∫⁻ x, fs (phi i) x ∂μ (phi i)) atTop
      (𝓝 (asymptoticReducedVolume F.S 0 p)) := by
    have ht := ancient_reducedVolume_tendsto_rescaled F hF p hescape htheta
    apply ht.congr'
    apply Eventually.of_forall
    intro i
    dsimp only [Function.comp_apply]
    rw [intrinsicReducedVolume_eq_lintegral_perelmanDensity_scaled F.S 0 p (htau (phi i)) htheta]
    simp only [zero_sub]
    change _ = ∫⁻ x, fs (phi i) x ∂riemannianVolumeMeasure (I := I) (M := F.M) (X.obj (phi i)).metric
    rw [hmetric0]
  apply Phi.lintegral_eq_of_tendsto_of_tightness C hcanonical hcomplete fs hmeas
    (fun K _ => ⟨_, ENNReal.ofReal_ne_top,
      Eventually.of_forall (fun i x _ => hbound (phi i) (Phi.map i x))⟩)
    (fun x => ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp (hlim x).neg))) htotal
  intro ε hε
  obtain ⟨N, hN⟩ := ancient_exp_neg_redLength_uniform_tightness F hF
    (ell P.basepoint + 1) hε
  refine ⟨Real.sqrt theta * N, ?_⟩
  have hbase : ∀ᶠ i in atTop,
      redLength F.S 0 p (q (phi i)) (sigma (phi i)) ≤ ell P.basepoint + 1 := by
    filter_upwards [(hlim P.basepoint).eventually
      (gt_mem_nhds (lt_add_one (ell P.basepoint)))] with i hi
    have hbp : Phi.map i P.basepoint = q (phi i) := Phi.basepoint_map i
    rw [hbp] at hi
    exact hi.le
  filter_upwards [hbase] with i hi
  let T := {x : F.M | (N : ℝ) ≤ (riemannianEDistOf (gs (phi i)) (q (phi i)) x).toReal}
  have hsubset : (riemannianBallOf (gs (phi i)) (q (phi i)) (N : ℝ))ᶜ ⊆ T := by
    intro x hx
    have hn : ENNReal.ofReal (N : ℝ) ≤
        riemannianEDistOf (gs (phi i)) (q (phi i)) x := le_of_not_gt hx
    have hd := ENNReal.toReal_mono
      (riemannianEDistOf_ne_top (gs (phi i)) (q (phi i)) x) hn
    change (N : ℝ) ≤ (riemannianEDistOf (gs (phi i)) (q (phi i)) x).toReal
    simpa only [ENNReal.toReal_ofReal (Nat.cast_nonneg N)] using hd
  have hpref : perelmanDensityPrefactor (Module.finrank ℝ E) 1 ≤ 1 := by
    change (4 * Real.pi * 1) ^ (-(Module.finrank ℝ E : ℝ) / 2) ≤ 1
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)
  change (∫⁻ x in (riemannianBallOf (I := I) (M := F.M) (X.obj (phi i)).metric (q (phi i))
      (Real.sqrt theta * N))ᶜ, fs (phi i) x ∂μ (phi i)) ≤ ε
  dsimp only [μ, fs]
  rw [hmetric, riemannianBallOf_scaleMetric]
  have hscale := setLIntegral_perelmanDensity_scaleMetric (gs (phi i)) htheta zero_lt_one
    (fun y => redLength F.S 0 p y (sigma (phi i)))
    (riemannianBallOf (gs (phi i)) (q (phi i)) (N : ℝ))ᶜ
  rw [mul_one] at hscale
  rw [hscale]
  calc
    _ ≤ ∫⁻ x in T, ENNReal.ofReal (perelmanDensity (Module.finrank ℝ E) 1
        (fun y => redLength F.S 0 p y (sigma (phi i))) x)
        ∂riemannianVolumeMeasure (I := I) (M := F.M) (gs (phi i)) := lintegral_mono_set hsubset
    _ ≤ ∫⁻ x in T, ENNReal.ofReal (Real.exp (-redLength F.S 0 p x (sigma (phi i))))
        ∂riemannianVolumeMeasure (I := I) (M := F.M) (gs (phi i)) := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_left (Real.exp_pos _).le hpref
    _ ≤ ε := hN p (q (phi i)) (sigma (phi i)) (hsigma (phi i)) hi

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open Filter Set MeasureTheory
open DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open scoped _root_.Manifold ContDiff NNReal _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

theorem exists_backward_flow_reducedLength_limit_with_mass
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i)
    (hescape : Tendsto tau atTop atTop) (q : ℕ → F.M)
    {A : ℝ} (hbase : ∀ i, redLength F.S 0 p (q i) (tau i) ≤ A)
    {T : ℝ} (hT : 1 ≤ T) :
    let X := backwardFlowSequence F tau htau q
    ∃ (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) (phi : ℕ → ℕ),
      StrictMono phi ∧ ∃ Phi : PointedCGHMaps (I := I) X (L.atTime 0) phi,
        ConnectedSpace L.M ∧ (∀ t : ℝ, t ≤ 0 → MetricComplete (L.atTime t)) ∧
        (∀ t : ℝ, t ≤ 0 → ∃ C : MetricConvergenceData (I := I) (Phi.atTime (I := I) (X := X) (L := L) t),
          (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData (I := I)
            (Phi.atTime (I := I) (X := X) (L := L) t) k) ∧
          (∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)) ∧
        ∃ (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M),
          (∀ K : Set L.M, IsCompact K → ∀ᶠ i in atTop,
            ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source i ∧
              ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
                (G i t).inner x v w = ((X.term (phi i)).S.base.metric t).inner
                  (Phi.map i x) (mfderiv I I (Phi.map i) x v) (mfderiv I I (Phi.map i) x w)) ∧
          (∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
            ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ i ≥ N,
              ∀ t ∈ Icc a b,
                metricDerivNormSupOn K r (G i t) (L.S.base.metric t) R < epsilon) ∧
        ∃ ell : C(L.M × Icc (1 : ℝ) T, ℝ),
          (∀ z, 0 ≤ ell z) ∧ ell (L.basepoint, ⟨1, le_rfl, hT⟩) ≤ A ∧
          (∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0,
            ∀ x ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint R,
            ∀ y ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint R,
            ∀ s t : Icc (1 : ℝ) T, |ell (x, s) - ell (y, t)| ≤
              (K : ℝ) * ((riemannianEDistOf (L.S.base.metric 0) x y).toReal + |(s : ℝ) - t|)) ∧
          (∀ S : Set (L.M × Icc (1 : ℝ) T), IsCompact S → TendstoUniformlyOn
            (fun i z => redLength F.S 0 p (Phi.map i z.1) (tau (phi i) * z.2)) ell atTop S) ∧
          ∀ theta : Icc (1 : ℝ) T,
            (∫⁻ x, ENNReal.ofReal (perelmanDensity (Module.finrank ℝ E) theta
              (fun y => ell (y, theta)) x)
              ∂riemannianVolumeMeasure (I := I) (M := L.M) (L.S.base.metric (1 - theta))) =
                asymptoticReducedVolume F.S 0 p := by
  let _ : NeZero (Module.finrank ℝ E) := neZero_finrank_of_isAncientKappaSolution F hF
  obtain ⟨L, phi, hphi, Phi, hconnected, hcomplete, hconv,
      R, G, hG, hmetric, ell, hnonneg, hbaseLimit, hLip, hpotential⟩ :=
    exists_backward_flow_reducedLength_limit_with_uniform_metric_convergence F hF p tau htau q hbase hT
  refine ⟨L, phi, hphi, Phi, hconnected, hcomplete, hconv,
    R, G, hG, hmetric, ell, hnonneg, hbaseLimit, hLip, hpotential, ?_⟩
  intro theta
  have htheta : 0 < (theta : ℝ) := zero_lt_one.trans_le theta.property.1
  have ht : 1 - (theta : ℝ) ≤ 0 := sub_nonpos.mpr theta.property.1
  obtain ⟨C, hcanonical, _⟩ := hconv (1 - theta) ht
  apply lintegral_perelmanDensity_eq_asymptoticReducedVolume_of_backward_flow_limit F hF
    p tau htau q htheta (L.atTime (1 - theta)) (hescape.comp hphi.tendsto_atTop)
    (Phi.atTime (I := I) (X := backwardFlowSequence F tau htau q) (L := L) (1 - theta))
    C hcanonical (hcomplete (1 - theta) ht) (fun y => ell (y, theta))
  intro x
  change Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (phi i) * (theta : ℝ)))
    atTop (𝓝 (ell (x, theta)))
  have hh := (hpotential {(x, theta)} isCompact_singleton).tendsto_at (mem_singleton (x, theta))
  exact hh

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open Filter Set MeasureTheory
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
private local instance (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    MeasurableSpace L.M := borel L.M
private local instance (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    BorelSpace L.M := ⟨rfl⟩

theorem integrable_backward_flow_limit_perelmanDensity
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {subseq : ℕ → ℕ} (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    {T : ℝ}
    (hconv : ∀ theta : Icc (1 : ℝ) T,
      ∃ C : MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) (1 - theta)),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) (1 - theta)) i)
    (hcomplete : ∀ theta : Icc (1 : ℝ) T, MetricComplete (L.atTime (1 - theta)))
    (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hlim : ∀ theta : Icc (1 : ℝ) T, ∀ x : L.M,
      Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (subseq i) * theta))
        atTop (𝓝 (ell (x, theta))))
    (μ : MeasureTheory.Measure (Icc (1 : ℝ) T)) [IsFiniteMeasure μ]
    (R : SmoothRiemannianMetric I L.M) :
    Integrable (fun z : Icc (1 : ℝ) T × L.M =>
      riemannianVolumeDensity R (L.S.base.metric (1 - z.1)) z.2 *
        perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1)) z.2)
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) R)) := by
  have hρ := riemannianVolumeDensity_family_continuousOn R L.S.base.metric
    L.isSolution.smoothMetric.chartGramMatrix_continuousOn_carrier
  have hρc : Continuous (fun z : Icc (1 : ℝ) T × L.M =>
      riemannianVolumeDensity R (L.S.base.metric (1 - z.1)) z.2) :=
    hρ.comp_continuous (f := fun z : Icc (1 : ℝ) T × L.M => (1 - (z.1 : ℝ), z.2))
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
      (fun z => ⟨show 1 - (z.1 : ℝ) ≤ 0 from sub_nonpos.mpr z.1.property.1, mem_univ _⟩)
  have hu : Continuous (fun z : Icc (1 : ℝ) T × L.M =>
      perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1)) z.2) := by
    unfold perelmanDensity perelmanDensityPrefactor
    apply Continuous.fun_mul
    · apply Continuous.rpow_const
        (continuous_const.fun_mul (continuous_subtype_val.comp continuous_fst))
      intro z
      exact Or.inl (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (ne_of_gt (zero_lt_one.trans_le z.1.property.1)))
    · exact Real.continuous_exp.comp (ell.continuous.comp continuous_swap).neg
  have hw := (hρc.mul hu).aestronglyMeasurable
    (μ := μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) R))
  apply integrable_prod_volumeDensity_smul_of_lintegral_norm_le μ R
    (fun theta => L.S.base.metric (1 - theta))
    (fun z => perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1)) z.2) hw
    (C := 1) ENNReal.one_ne_top
  filter_upwards [] with theta
  have htheta : 0 < (theta : ℝ) := zero_lt_one.trans_le theta.property.1
  have hnonneg (x : L.M) : 0 ≤ perelmanDensity (Module.finrank ℝ E) theta
      (fun y => ell (y, theta)) x := by
    exact (mul_pos (prefactor_pos _ htheta) (Real.exp_pos _)).le
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
  obtain ⟨C, hcanonical⟩ := hconv theta
  have hmass := lintegral_perelmanDensity_eq_asymptoticReducedVolume_of_backward_flow_limit F hF
    p tau htau q htheta (L.atTime (1 - theta)) hescape
    (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) (1 - theta))
    C hcanonical (hcomplete theta) (fun y => ell (y, theta)) (hlim theta)
  exact hmass.le.trans (ancient_asymptoticReducedVolume_le_one F hF p)
theorem tendsto_integral_backward_flow_limit_perelmanDensity_cutoff
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ} (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    {T : ℝ}
    (hconv : ∀ theta : Icc (1 : ℝ) T,
      ∃ C : MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) (1 - theta)),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) (1 - theta)) i)
    (hcomplete : ∀ theta : Icc (1 : ℝ) T, MetricComplete (L.atTime (1 - theta)))
    (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hlim : ∀ theta : Icc (1 : ℝ) T, ∀ x : L.M,
      Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (subseq i) * theta))
        atTop (𝓝 (ell (x, theta))))
    (μ : MeasureTheory.Measure (Icc (1 : ℝ) T)) [IsFiniteMeasure μ]
    (R : SmoothRiemannianMetric I L.M)
    (ψ : C(Icc (1 : ℝ) T, ℝ))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (a : ι → NNReal) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => ∫ z : Icc (1 : ℝ) T × L.M,
      Analysis.CutoffProfile.evalue
        ((a i : ℝ≥0∞) * riemannianEDistOf (L.S.base.metric 0) L.basepoint z.2) *
      (ψ z.1 * (riemannianVolumeDensity R (L.S.base.metric (1 - z.1)) z.2 *
        perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1)) z.2))
      ∂μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) R)) l
      (𝓝 ((∫ theta, ψ theta ∂μ) * (asymptoticReducedVolume F.S 0 p).toReal)) := by
  let _ := riemannianVolumeMeasure_sigmaFinite R
  let g : Icc (1 : ℝ) T → SmoothRiemannianMetric I L.M := fun theta => L.S.base.metric (1 - theta)
  let ρ : Icc (1 : ℝ) T × L.M → ℝ := fun z => riemannianVolumeDensity R (g z.1) z.2
  let u : Icc (1 : ℝ) T → L.M → ℝ := fun theta =>
    perelmanDensity (Module.finrank ℝ E) theta (fun y => ell (y, theta))
  have hm : Integrable (fun z => ρ z * u z.1 z.2)
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) R)) :=
    integrable_backward_flow_limit_perelmanDensity F hF p tau htau q L hescape Phi
      hconv hcomplete ell hlim μ R
  have hw : Integrable (fun z => ψ z.1 * (ρ z * u z.1 z.2))
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) R)) :=
    hm.bdd_mul (c := ‖ψ‖) (ψ.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => ψ.norm_coe_le_norm z.1)
  have hmass (theta : Icc (1 : ℝ) T) :
      (∫ x, ρ (theta, x) * u theta x
        ∂riemannianVolumeMeasure (I := I) (M := L.M) R) =
        (asymptoticReducedVolume F.S 0 p).toReal := by
    have he := integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul R (g theta) (u theta)
    change (∫ x, u theta x ∂riemannianVolumeMeasure (I := I) (M := L.M) (g theta)) =
      (∫ x, ρ (theta, x) * u theta x ∂riemannianVolumeMeasure (I := I) (M := L.M) R) at he
    rw [← he]
    have hu : Continuous (u theta) := by
      unfold u perelmanDensity
      exact continuous_const.mul (Real.continuous_exp.comp
        (ell.continuous.comp (continuous_id.prodMk continuous_const)).neg)
    have hu0 (x : L.M) : 0 ≤ u theta x :=
      (mul_pos (prefactor_pos _ (zero_lt_one.trans_le theta.property.1)) (Real.exp_pos _)).le
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hu0) hu.aestronglyMeasurable]
    obtain ⟨C, hC⟩ := hconv theta
    exact congrArg ENNReal.toReal
      (lintegral_perelmanDensity_eq_asymptoticReducedVolume_of_backward_flow_limit F hF
        p tau htau q (zero_lt_one.trans_le theta.property.1) (L.atTime (1 - theta)) hescape
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) (1 - theta))
        C hC (hcomplete theta) (fun y => ell (y, theta)) (hlim theta))
  have htotal : (∫ z, ψ z.1 * (ρ z * u z.1 z.2)
      ∂μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) R)) =
      (∫ theta, ψ theta ∂μ) * (asymptoticReducedVolume F.S 0 p).toReal := by
    rw [integral_prod _ hw]
    simp_rw [integral_const_mul, hmass]
    exact integral_mul_const _ _
  have h := Analysis.CutoffProfile.tendsto_integral_evalue_smul
    ((DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (L.S.base.metric 0) L.basepoint).comp continuous_snd).aemeasurable
    (Eventually.of_forall fun z => riemannianEDistOf_ne_top (L.S.base.metric 0) L.basepoint z.2)
    hw a ha
  rw [htotal] at h
  exact h

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowReducedVolume.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowDensityFlux.lean ======
section



noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open Filter Set MeasureTheory Bundle
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open scoped _root_.Manifold ContDiff ENNReal NNReal _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
private local instance (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    MeasurableSpace L.M := borel L.M
private local instance (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    BorelSpace L.M := ⟨rfl⟩

private theorem backward_flow_limit_cutoff_flux_integrable_and_tendsto
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ} (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    {T : ℝ} (hT : 1 ≤ T)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), MetricComplete (L.atTime t))
    (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hlim : ∀ theta : Icc (1 : ℝ) T, ∀ x : L.M,
      Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (subseq i) * theta))
        atTop (𝓝 (ell (x, theta))))
    (μ : MeasureTheory.Measure (Icc (1 : ℝ) T)) [IsFiniteMeasure μ]
    (ψ : C(Icc (1 : ℝ) T, ℝ)) :
    let f : NNReal → Icc (1 : ℝ) T × L.M → ℝ := fun b z =>
      riemannianVolumeDensity (L.S.base.metric 0) (L.S.base.metric (1 - z.1)) z.2 * ψ z.1 *
        (L.S.base.metric (1 - z.1)).inner z.2
          (gradFun (L.S.base.metric (1 - z.1))
            (perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1))) z.2)
          (gradFun (L.S.base.metric (1 - z.1)) (fun y => Analysis.CutoffProfile.evalue
            ((b : ℝ≥0∞) * riemannianEDistOf (L.S.base.metric 0) L.basepoint y)) z.2);
    (∀ b, Integrable (f b)
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.base.metric 0)))) ∧
      ∀ {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
        (a : ι → NNReal), Tendsto a l (𝓝 0) →
          Tendsto (fun i => ∫ z, |f (a i) z|
            ∂(μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.base.metric 0)))) l (𝓝 0) := by
  intro f
  let _ : NeZero (Module.finrank ℝ E) := neZero_finrank_of_isAncientKappaSolution F hF
  let _ : SecondCountableTopology H := I.secondCountableTopology
  let _ : SecondCountableTopology L.M := ChartedSpace.secondCountable_of_sigmaCompact H L.M
  let g := L.S.base.metric 0
  let h : Icc (1 : ℝ) T → SmoothRiemannianMetric I L.M := fun theta => L.S.base.metric (1 - theta)
  let ρ : Icc (1 : ℝ) T × L.M → ℝ := fun z => riemannianVolumeDensity g (h z.1) z.2
  let u : Icc (1 : ℝ) T → L.M → ℝ := fun theta =>
    perelmanDensity (Module.finrank ℝ E) theta (fun y => ell (y, theta))
  have ht (theta : Icc (1 : ℝ) T) : 1 - (theta : ℝ) ∈ Icc (1 - T) (0 : ℝ) :=
    ⟨sub_le_sub_left theta.property.2 1, sub_nonpos.mpr theta.property.1⟩
  have hconv' (theta : Icc (1 : ℝ) T) := hconv (1 - theta) (ht theta)
  have href (t : ℝ) (ht : t ∈ Icc (1 - T) (0 : ℝ)) :
      ∃ C : MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
        ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    obtain ⟨C, hC⟩ := hconv t ht
    refine ⟨C, fun i => ?_⟩
    rw [hC i]
    exact canonicalSourceData_referenceMetric_eq_limitMetric _ i
  have hm : Integrable (fun z => ρ z * u z.1 z.2)
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) g)) :=
    integrable_backward_flow_limit_perelmanDensity F hF p tau htau q L hescape Phi
      hconv' (fun theta => hcomplete (1 - theta) (ht theta)) ell hlim μ g
  have hw : Integrable (fun z => |ψ z.1| * (ρ z * u z.1 z.2))
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) g)) :=
    hm.bdd_mul (c := ‖ψ‖) (ψ.continuous.comp continuous_fst).abs.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs, abs_abs] using ψ.norm_coe_le_norm z.1)
  have hu0 (theta : Icc (1 : ℝ) T) (x : L.M) : 0 ≤ u theta x :=
    (mul_pos (prefactor_pos _ (zero_lt_one.trans_le theta.property.1)) (Real.exp_pos _)).le
  have hρ0 (z : Icc (1 : ℝ) T × L.M) : 0 ≤ ρ z := (riemannianVolumeDensity_pos _ _ _).le
  have hmc (t : ℝ) (ht : t ∈ Icc (1 - T) (0 : ℝ)) (x : L.M) (v : TangentSpace I x) :
      Tendsto (fun n => (((backwardFlowSequence F tau htau q).term (subseq n)).S.base.metric t).inner
        (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x v))
        atTop (𝓝 ((L.S.base.metric t).inner x v v)) := by
    obtain ⟨C, hC⟩ := href t ht
    exact C.tendsto_pullback_inner hC x v v
  have hgh (theta : Icc (1 : ℝ) T) (x : L.M) (v : TangentSpace I x) :
      g.inner x v v ≤ (h theta).inner x v v :=
    backward_flow_limit_metric_inner_antitoneOn F hF tau htau q L Phi
      (J := Icc (1 - T) (0 : ℝ))
      (fun _ ht => ht.2) hmc x v (ht theta) ⟨sub_nonpos.mpr hT, le_rfl⟩ (ht theta).2
  obtain ⟨C, hC⟩ := exists_backward_flow_limit_perelmanDensity_gradient_le_linear_distance
    F hF p tau htau q L Phi hT href
      hcomplete ell (fun w => hlim w.2 w.1)
  have hρc : Continuous ρ :=
    (riemannianVolumeDensity_family_continuousOn g L.S.base.metric
      L.isSolution.smoothMetric.chartGramMatrix_continuousOn_carrier).comp_continuous
      (f := fun z : Icc (1 : ℝ) T × L.M => (1 - (z.1 : ℝ), z.2))
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
      (fun z => ⟨show 1 - (z.1 : ℝ) ≤ 0 from sub_nonpos.mpr z.1.property.1, mem_univ _⟩)
  have huc : Continuous u.uncurry := by
    unfold u perelmanDensity perelmanDensityPrefactor Function.uncurry
    apply Continuous.fun_mul
    · apply Continuous.rpow_const
        (continuous_const.fun_mul (continuous_subtype_val.comp continuous_fst))
      intro z
      exact Or.inl (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (ne_of_gt (zero_lt_one.trans_le z.1.property.1)))
    · exact Real.continuous_exp.comp (ell.continuous.comp continuous_swap).neg
  have hhc : Continuous (fun z : Icc (1 : ℝ) T × L.M => (⟨z.2, (h z.1).inner z.2⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) :=
    L.isSolution.smoothMetric.metricCLMSection_continuousOn_carrier.comp_continuous
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
      (fun z => ⟨show 1 - (z.1 : ℝ) ≤ 0 from sub_nonpos.mpr z.1.property.1, mem_univ _⟩)
  have hw' : Integrable (fun z => |ρ z * ψ z.1| * u z.1 z.2)
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) g)) := by
    apply hw.congr
    filter_upwards [] with z
    rw [abs_mul, abs_of_nonneg (hρ0 z)]
    ring
  have hv := (hρc.mul (ψ.continuous.comp continuous_fst)).measurable
  constructor
  · intro b
    exact Analysis.integrable_mul_inner_grad_distance_cutoff
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) g)) b g h hhc
      (Eventually.of_forall fun z => hgh z.1) huc (Eventually.of_forall fun z => hu0 z.1 z.2)
      hv hw' L.basepoint C (Eventually.of_forall fun z => hC z.1 z.2)
  · intro ι l _ a ha
    exact Analysis.tendsto_integral_abs_mul_inner_grad_distance_cutoff
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) g)) a ha g h hhc
      (Eventually.of_forall fun z => hgh z.1) huc (Eventually.of_forall fun z => hu0 z.1 z.2)
      hv hw' L.basepoint C (Eventually.of_forall fun z => hC z.1 z.2)

theorem integrable_backward_flow_limit_perelmanDensity_cutoff_flux
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ} (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    {T : ℝ} (hT : 1 ≤ T)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), MetricComplete (L.atTime t))
    (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hlim : ∀ theta : Icc (1 : ℝ) T, ∀ x : L.M,
      Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (subseq i) * theta))
        atTop (𝓝 (ell (x, theta))))
    (μ : MeasureTheory.Measure (Icc (1 : ℝ) T)) [IsFiniteMeasure μ]
    (ψ : C(Icc (1 : ℝ) T, ℝ))
    (b : NNReal) :
    Integrable (fun z : Icc (1 : ℝ) T × L.M =>
      riemannianVolumeDensity (L.S.base.metric 0) (L.S.base.metric (1 - z.1)) z.2 * ψ z.1 *
        (L.S.base.metric (1 - z.1)).inner z.2
          (gradFun (L.S.base.metric (1 - z.1))
            (perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1))) z.2)
          (gradFun (L.S.base.metric (1 - z.1)) (fun y => Analysis.CutoffProfile.evalue
            ((b : ℝ≥0∞) * riemannianEDistOf (L.S.base.metric 0) L.basepoint y)) z.2))
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.base.metric 0))) := by
  exact (backward_flow_limit_cutoff_flux_integrable_and_tendsto.{u, uE, uH, 0}
    F hF p tau htau q L hescape Phi hT hconv hcomplete ell hlim μ ψ).1 b

theorem tendsto_integral_abs_backward_flow_limit_perelmanDensity_cutoff_flux
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ} (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    {T : ℝ} (hT : 1 ≤ T)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), MetricComplete (L.atTime t))
    (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hlim : ∀ theta : Icc (1 : ℝ) T, ∀ x : L.M,
      Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (subseq i) * theta))
        atTop (𝓝 (ell (x, theta))))
    (μ : MeasureTheory.Measure (Icc (1 : ℝ) T)) [IsFiniteMeasure μ]
    (ψ : C(Icc (1 : ℝ) T, ℝ))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (a : ι → ℝ≥0) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => ∫ z : Icc (1 : ℝ) T × L.M,
      |riemannianVolumeDensity (L.S.base.metric 0) (L.S.base.metric (1 - z.1)) z.2 * ψ z.1 *
        (L.S.base.metric (1 - z.1)).inner z.2
          (gradFun (L.S.base.metric (1 - z.1))
            (perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1))) z.2)
          (gradFun (L.S.base.metric (1 - z.1)) (fun y => Analysis.CutoffProfile.evalue
            ((a i : ℝ≥0∞) * riemannianEDistOf (L.S.base.metric 0) L.basepoint y)) z.2)|
      ∂(μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.base.metric 0)))) l (𝓝 0) := by
  exact (backward_flow_limit_cutoff_flux_integrable_and_tendsto
    F hF p tau htau q L hescape Phi hT hconv hcomplete ell hlim μ ψ).2 a ha

theorem tendsto_integral_backward_flow_limit_perelmanDensity_cutoff_flux
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ} (hescape : Tendsto (tau ∘ subseq) atTop atTop)
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    {T : ℝ} (hT : 1 ≤ T)
    (hconv : ∀ t ∈ Icc (1 - T) (0 : ℝ),
      ∃ C : MetricConvergenceData (Phi.atTime
        (X := backwardFlowSequence F tau htau q) (L := L) t),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData
        (Phi.atTime (X := backwardFlowSequence F tau htau q) (L := L) t) i)
    (hcomplete : ∀ t ∈ Icc (1 - T) (0 : ℝ), MetricComplete (L.atTime t))
    (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hlim : ∀ theta : Icc (1 : ℝ) T, ∀ x : L.M,
      Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (subseq i) * theta))
        atTop (𝓝 (ell (x, theta))))
    (μ : MeasureTheory.Measure (Icc (1 : ℝ) T)) [IsFiniteMeasure μ]
    (ψ : C(Icc (1 : ℝ) T, ℝ))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (a : ι → ℝ≥0) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => ∫ theta : Icc (1 : ℝ) T, ψ theta *
      ∫ x : L.M, (L.S.base.metric (1 - theta)).inner x
        (gradFun (L.S.base.metric (1 - theta))
          (perelmanDensity (Module.finrank ℝ E) theta (fun y => ell (y, theta))) x)
        (gradFun (L.S.base.metric (1 - theta)) (fun y => Analysis.CutoffProfile.evalue
          ((a i : ℝ≥0∞) * riemannianEDistOf (L.S.base.metric 0) L.basepoint y)) x)
        ∂riemannianVolumeMeasure (I := I) (M := L.M) (L.S.base.metric (1 - theta)) ∂μ)
      l (𝓝 0) := by
  let g : Icc (1 : ℝ) T → SmoothRiemannianMetric I L.M := fun theta => L.S.base.metric (1 - theta)
  let V : ι → Icc (1 : ℝ) T × L.M → ℝ := fun i z =>
    (g z.1).inner z.2
      (gradFun (g z.1) (perelmanDensity (Module.finrank ℝ E) z.1 (fun y => ell (y, z.1))) z.2)
      (gradFun (g z.1) (fun y => Analysis.CutoffProfile.evalue
        ((a i : ℝ≥0∞) * riemannianEDistOf (L.S.base.metric 0) L.basepoint y)) z.2)
  let w : ι → Icc (1 : ℝ) T × L.M → ℝ := fun i z =>
    riemannianVolumeDensity (L.S.base.metric 0) (g z.1) z.2 * ψ z.1 * V i z
  have hi (i : ι) : Integrable (w i)
      (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.base.metric 0))) :=
    integrable_backward_flow_limit_perelmanDensity_cutoff_flux F hF p tau htau q L hescape
      Phi hT hconv hcomplete ell hlim μ ψ (a i)
  have habs : Tendsto (fun i => ∫ z, |w i z|
      ∂μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.base.metric 0))) l (𝓝 0) :=
    tendsto_integral_abs_backward_flow_limit_perelmanDensity_cutoff_flux F hF p tau htau q L hescape
      Phi hT hconv hcomplete ell hlim μ ψ a ha
  have hlimw : Tendsto (fun i => ∫ z, w i z
      ∂μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.base.metric 0))) l (𝓝 0) := by
    apply squeeze_zero_norm (fun i => ?_) habs
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (w i)
  have heq (i : ι) : (∫ z, w i z
      ∂μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.base.metric 0))) =
      ∫ theta, ψ theta * ∫ x, V i (theta, x)
        ∂riemannianVolumeMeasure (I := I) (M := L.M) (g theta) ∂μ := by
    have hf : Integrable (fun z : Icc (1 : ℝ) T × L.M =>
        riemannianVolumeDensity (L.S.base.metric 0) (g z.1) z.2 • (ψ z.1 * V i z))
        (μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.base.metric 0))) := by
      convert hi i using 1
      funext z
      simp only [w, smul_eq_mul, mul_assoc]
    calc
      _ = ∫ z, riemannianVolumeDensity (L.S.base.metric 0) (g z.1) z.2 • (ψ z.1 * V i z)
          ∂μ.prod (riemannianVolumeMeasure (I := I) (M := L.M) (L.S.base.metric 0)) := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp only [w, smul_eq_mul, mul_assoc]
      _ = ∫ theta, ∫ x, ψ theta * V i (theta, x)
          ∂riemannianVolumeMeasure (I := I) (M := L.M) (g theta) ∂μ :=
        integral_prod_volumeDensity_smul μ (L.S.base.metric 0) g (fun z => ψ z.1 * V i z) hf
      _ = _ := by simp only [integral_const_mul]
  simp_rw [heq] at hlimw
  exact hlimw


end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowDensityFlux.lean ======
