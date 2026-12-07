-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SmoothBallVolumeContinuity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SmoothSmallBallBounds.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SmallBallEuclideanRatio.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/HalfEuclideanScale.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Comparison.Volume.Segment.Polar.Basic
import Submission.DG.Geometry.Comparison.Volume.Segment.Ball.Measure
import Submission.DG.Tensor.Coordinates.ModelBasis
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticVolumeRatio
import Submission.DG.Geometry.Comparison.Volume.Bishop.Ball
import Submission.DG.Geometry.Comparison.Volume.Ball.Basic
import Submission.DG.Geometry.Comparison.Convexity.Geodesic
import Submission.DG.Geometry.Exponential.GaussLemma.Pullback
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Order.IntermediateValue

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SmoothBallVolumeContinuity.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ENNReal Manifold ContDiff _root_.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem smooth_segBall_vol_cont [RiemannianBundle (fun x : M => TangentSpace I x)]
    [ConnectedSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (x : M) {R : Real} (hR : 0 < R) :
    ContinuousAt (fun r : Real =>
      riemannianVolumeMeasure (I := I) (M := M) g
        {y : M | riemannianEDist I x y < ENNReal.ofReal r}) R := by
  classical
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E)))
  let q : E → Real := fun v =>
    Real.sqrt (g.inner x (v : TangentSpace I x)
      (v : TangentSpace I x))
  let S : Set E := SegmentInt (I := I) g hEnorm x
  let A : Real → Set E := fun r => S ∩ {v | q v < r}
  let D : E → ENNReal := fun v =>
    ENNReal.ofReal (expJacobianDensity (I := I) g hEnorm x v)
  let F : Real → E → ENNReal := fun r => (A r).indicator D
  have hq_cont : Continuous q := by
    have hquad := (continuous_gInner_self (I := I) g x).comp
      (tangentSpaceModelContinuousLinearEquiv
        (I := I) x).symm.continuous
    have hsqrt := Real.continuous_sqrt.comp hquad
    have hfun :
        (Real.sqrt ∘ (fun v : TangentSpace I x ↦ g.inner x v v) ∘
          (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm) = q := by
      funext v
      rfl
    rw [hfun] at hsqrt
    exact hsqrt
  have hA_meas (r : Real) : MeasurableSet (A r) := by
    exact (measurableSet_segmentInt (I := I) g hEnorm x).inter
      (isOpen_lt hq_cont continuous_const).measurableSet
  have hD_meas : Measurable D := by
    exact ENNReal.continuous_ofReal.comp
      (expJacobianDensity_continuous (I := I) g hEnorm x) |>.measurable
  have hF_meas (r : Real) : Measurable (F r) :=
    hD_meas.indicator (hA_meas r)
  let L : E ≃L[Real] E := normalFrame (I := I) (E := E) g x
  let level : Set E := {v | q v = R}
  have hlevel_meas : MeasurableSet level :=
    (isClosed_eq hq_cont continuous_const).measurableSet
  have hlevel_eq : level = L '' sphere (0 : E) R := by
    ext v
    constructor
    · intro hv
      refine ⟨L.symm v, ?_, L.apply_symm_apply v⟩
      rw [mem_sphere_zero_iff_norm]
      have hqv : q v = R := hv
      have hsqrt : q v = ‖L.symm v‖ := by
        have hs := normalFrame_sqrt (I := I) g x (L.symm v)
        change q (L (L.symm v)) = ‖L.symm v‖ at hs
        simpa only [L.apply_symm_apply] using hs
      exact hsqrt.symm.trans hqv
    · rintro ⟨w, hw, rfl⟩
      have hnorm : ‖w‖ = R := by
        simpa only [mem_sphere_zero_iff_norm] using hw
      change q (L w) = R
      have hs := normalFrame_sqrt (I := I) g x w
      change q (L w) = ‖w‖ at hs
      exact hs.trans hnorm
  let b : Module.Basis (Fin (Module.finrank Real E)) Real E :=
    DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
  let b' : Module.Basis (Fin (Module.finrank Real E)) Real E :=
    b.map L.toLinearEquiv
  have hmap : Measure.map L (modelHaar (E := E)) = b'.addHaar := by
    simpa only [b, b', modelHaar] using Module.Basis.map_addHaar b L
  have hlevel_map : b'.addHaar level = 0 := by
    rw [← hmap, Measure.map_apply_of_aemeasurable
      L.continuous.measurable.aemeasurable hlevel_meas, hlevel_eq,
      L.injective.preimage_image]
    exact Measure.addHaar_sphere (modelHaar (E := E)) (0 : E) R
  have hlevel_zero : (modelHaar (E := E)) level = 0 := by
    change (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).addHaar level = 0
    change b.addHaar level = 0
    rw [← Module.Basis.det_smul_addHaar b b', Measure.smul_apply,
      hlevel_map, smul_zero]
  let G : E → ENNReal := (A (R + 1)).indicator D
  have hbound : ∀ᶠ r in 𝓝 R,
      ∀ᵐ v ∂modelHaar (E := E), F r v ≤ G v := by
    filter_upwards [Iio_mem_nhds (lt_add_one R)] with r hr
    apply ae_of_all
    intro v
    by_cases hv : v ∈ A r
    · change v ∈ S ∧ q v < r at hv
      have hvr : v ∈ A r := by
        change v ∈ S ∧ q v < r
        exact hv
      have hv' : v ∈ A (R + 1) := by
        change v ∈ S ∧ q v < R + 1
        exact ⟨hv.1, hv.2.trans hr⟩
      simp only [F, G, indicator_of_mem hvr, indicator_of_mem hv']
      exact le_rfl
    · simp only [F, indicator_of_notMem hv, zero_le]
  have hR1 : 0 < R + 1 := hR.trans (lt_add_one R)
  have hfin : ∫⁻ v, G v ∂modelHaar (E := E) ≠ (⊤ : ENNReal) := by
    have hindicator : (∫⁻ v, G v ∂modelHaar (E := E)) =
        ∫⁻ v in A (R + 1), D v ∂modelHaar (E := E) :=
      lintegral_indicator (hA_meas (R + 1)) D
    rw [hindicator]
    have harea := segmentBall_area_eq (I := I) g hEnorm x hR1
    have hvol_fin := segmentBall_vol_fin (I := I) g hEnorm x (R := R + 1)
    have hset : A (R + 1) =
        SegmentInt (I := I) g hEnorm x ∩ gBall (I := I) g x (R + 1) := by
      rfl
    rw [hset]
    apply ne_of_lt
    calc
      (∫⁻ v in SegmentInt (I := I) g hEnorm x ∩
          gBall (I := I) g x (R + 1), D v ∂modelHaar (E := E)) =
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I x y < ENNReal.ofReal (R + 1)} := by
        dsimp only [D]
        with_unfolding_all exact harea.symm
      _ < (⊤ : ENNReal) := hvol_fin
  have hlim : ∀ᵐ v ∂modelHaar (E := E),
      Tendsto (fun r : Real => F r v) (𝓝 R) (𝓝 (F R v)) := by
    filter_upwards [(measure_eq_zero_iff_ae_notMem.mp hlevel_zero)] with v hv
    have hq_ne : q v ≠ R := by
      simpa only [level, mem_ofPred_eq] using hv
    rcases lt_or_gt_of_ne hq_ne with hlt | hgt
    · have hev : (fun r : Real => F r v) =ᶠ[𝓝 R] fun _ => F R v := by
        filter_upwards [Ioi_mem_nhds hlt] with r hr
        by_cases hvS : v ∈ S
        · have hvr : v ∈ A r := by
            change v ∈ S ∧ q v < r
            exact ⟨hvS, hr⟩
          have hvR : v ∈ A R := by
            change v ∈ S ∧ q v < R
            exact ⟨hvS, hlt⟩
          simp only [F, indicator_of_mem hvr, indicator_of_mem hvR]
        · have hvAr : v ∉ A r := fun h => hvS h.1
          have hvAR : v ∉ A R := fun h => hvS h.1
          simp only [F, indicator_of_notMem hvAr, indicator_of_notMem hvAR]
      exact tendsto_const_nhds.congr' hev.symm
    · have hev : (fun r : Real => F r v) =ᶠ[𝓝 R] fun _ => F R v := by
        filter_upwards [Iio_mem_nhds hgt] with r hr
        have hvAr : v ∉ A r := by
          intro h
          change v ∈ S ∧ q v < r at h
          exact (not_lt_of_ge hr.le) h.2
        have hvAR : v ∉ A R := by
          intro h
          change v ∈ S ∧ q v < R at h
          exact (not_lt_of_ge hgt.le) h.2
        simp only [F, indicator_of_notMem hvAr, indicator_of_notMem hvAR]
      exact tendsto_const_nhds.congr' hev.symm
  have hDCT : Tendsto (fun r : Real =>
      ∫⁻ v, F r v ∂modelHaar (E := E)) (𝓝 R)
      (𝓝 (∫⁻ v, F R v ∂modelHaar (E := E))) :=
    tendsto_lintegral_filter_of_dominated_convergence G
      (Eventually.of_forall hF_meas) hbound hfin hlim
  have hR_integral :
      (∫⁻ v, F R v ∂modelHaar (E := E)) =
        riemannianVolumeMeasure (I := I) (M := M) g
          {y : M | riemannianEDist I x y < ENNReal.ofReal R} := by
    rw [lintegral_indicator (hA_meas R)]
    have harea := segmentBall_area_eq (I := I) g hEnorm x hR
    dsimp only [F, A, D, q, S]
    with_unfolding_all exact harea.symm
  rw [hR_integral] at hDCT
  apply hDCT.congr'
  filter_upwards [Ioi_mem_nhds hR] with r hr
  rw [lintegral_indicator (hA_meas r)]
  have harea := segmentBall_area_eq (I := I) g hEnorm x hr
  dsimp only [F, A, D, q, S]
  with_unfolding_all exact harea.symm

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SmoothBallVolumeContinuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SmoothSmallBallBounds.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Metric Set Bundle Manifold Filter MeasureTheory
open scoped ENNReal Manifold _root_.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open CanonicalNeighborhood
open scoped ContDiff

open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem smoothFramedBall_eq_small
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {R : Real} (hR : 0 < R)
    (hRexp : R < expDiffeoRadius (I := I) g hEnorm p) :
    framedExpDiffeo (I := I) g p '' ball (0 : E) R =
      smallNormalBall (I := I) p R := by
  classical
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzNorm : ‖z‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hz
    have hzExp : ‖z‖ < expDiffeoRadius (I := I) g hEnorm p :=
      hzNorm.trans hRexp
    have hvExp : Real.sqrt
        (g.inner p (normalFrame (I := I) g p z)
          (normalFrame (I := I) g p z)) <
        expDiffeoRadius (I := I) g hEnorm p := by
      simpa only [normalFrame_sqrt] using hzExp
    have hvSrc := expDiffeo_mem_of_lt (I := I) g hEnorm p hvExp
    have hvGp : Real.sqrt
        (g.inner p (normalFrame (I := I) g p z)
          (normalFrame (I := I) g p z)) < metricCoerciveExpRadius (I := I) g p :=
      hvExp.trans_le (min_le_right _ _)
    have hzFramedSrc : z ∈ (framedExpDiffeo (I := I) g p).source := by
      rw [framedExp_source]
      exact hvSrc
    rw [mem_smallNormalBall, framedExp_eq_expMap (I := I) g p hzFramedSrc,
      framedExpMap_apply,
      edist_exp_eq_radius (I := I) g p hEnorm hvGp,
      normalFrame_sqrt]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg z)).2 hzNorm
  · intro hq
    obtain ⟨v, hvExp, hvLen⟩ :=
      hopf_rinow_expMapIntrinsic_surjective_minimizing (I := I) g hEnorm p q
    have hdist : (Manifold.riemannianEDist I p q).toReal < R := by
      have hlt := (ENNReal.toReal_lt_toReal
        (riemannianEDist_ne_top (I := I) p q) ENNReal.ofReal_ne_top).2 hq
      simpa only [ENNReal.toReal_ofReal hR.le] using hlt
    have hvSmall : Real.sqrt (g.inner p (v : E) (v : E)) <
        expDiffeoRadius (I := I) g hEnorm p := by
      rw [hvLen]
      exact hdist.trans hRexp
    let z : E := (normalFrame (I := I) g p).symm v
    have hzFrame : normalFrame (I := I) g p z = v := by
      exact (normalFrame (I := I) g p).apply_symm_apply v
    have hzNorm : ‖z‖ = Real.sqrt (g.inner p (v : E) (v : E)) := by
      have h := normalFrame_sqrt (I := I) g p z
      rw [hzFrame] at h
      exact h.symm
    have hzBall : z ∈ ball (0 : E) R := by
      rw [mem_ball, dist_zero_right, hzNorm, hvLen]
      exact hdist
    refine ⟨z, hzBall, ?_⟩
    rw [framedExp_apply, hzFrame]
    calc
      expMapDiffeo (I := I) g p
          (tangentSpaceModelContinuousLinearEquiv (I := I) p v) =
          expMapIntrinsic (I := I) g hEnorm p v := by
        with_unfolding_all
          exact expDiffeo_eq_intr (I := I) g hEnorm p hvSmall
      _ = q := hvExp

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private def smoothLocalBallVolume
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [T3Space M] [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (p : M) (R : Real) : ENNReal :=
  let _ : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  riemannianVolumeMeasure (I := I) (M := M) g (ball p R)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem smoothLocalBall_eq_normal
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T3Space M] [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {R : Real} (hR : 0 < R)
    (hRexp : R < expDiffeoRadius (I := I) g hEnorm p) :
    smoothLocalBallVolume (I := I) g p R =
      riemannianVolumeMeasure (I := I) (M := M) g
        (framedExpDiffeo (I := I) g p '' ball (0 : E) R) := by
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hball : ball p R = smallNormalBall (I := I) p R :=
    Set.Subset.antisymm
      (metricBall_subset_smallNormalBall (I := I) (M := M))
      (smallNormalBall_subset_metricBall (I := I) (M := M))
  rw [smoothLocalBallVolume, hball]
  congr 1
  exact (smoothFramedBall_eq_small (I := I) g hEnorm p hR hRexp).symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem smoothExistsBallRatio
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T3Space M] [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (ε : Real) (hε : 0 < ε) :
    ∃ c : Real,
      c = paramDensity (I := I) g (framedExpDiffeo (I := I) g p) 0 ∧
      0 < c ∧ ∃ ρ : Real, 0 < ρ ∧ ∀ {r : Real}, 0 < r → r < ρ →
        ENNReal.ofReal ((1 - ε) * c) *
            (ENNReal.ofReal (r ^ Module.finrank Real E) *
              (modelHaar (E := E)) (ball (0 : E) 1)) ≤
          smoothLocalBallVolume (I := I) g p r ∧
        smoothLocalBallVolume (I := I) g p r ≤
          ENNReal.ofReal ((1 + ε) * c) *
            (ENNReal.ofReal (r ^ Module.finrank Real E) *
              (modelHaar (E := E)) (ball (0 : E) 1)) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let Ψ := framedExpDiffeo (I := I) g p
  let f : E → Real := paramDensity (I := I) g Ψ
  have hzero : (0 : E) ∈ Ψ.source := by
    simpa only [Ψ] using zero_mem_framedExp_source (I := I) g p
  have hfpos : 0 < f 0 := by
    exact paramDensity_pos (I := I) g Ψ hzero
  refine ⟨f 0, by rfl, hfpos, ?_⟩
  have hcont : ContinuousWithinAt f Ψ.source 0 := by
    exact (paramDensity_contOn (I := I) g Ψ) 0 hzero
  obtain ⟨δ, hδ, hclose⟩ :=
    (Metric.continuousWithinAt_iff.mp hcont) (ε * f 0) (mul_pos hε hfpos)
  obtain ⟨s, hs, hsource⟩ := exists_framed_ball (I := I) g p
  let e : Real := expDiffeoRadius (I := I) g hEnorm p
  let ρ : Real := min δ (min s e)
  have he : 0 < e := by
    simpa only [e] using expDiffeoRadius_pos (I := I) g hEnorm p
  have hρ : 0 < ρ := by
    simpa only [ρ] using lt_min hδ (lt_min hs he)
  refine ⟨ρ, hρ, ?_⟩
  intro r hr hrρ
  have hrδ : r < δ := hrρ.trans_le (min_le_left _ _)
  have hrs : r < s :=
    hrρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hre : r < expDiffeoRadius (I := I) g hEnorm p := by
    simpa only [e] using
      hrρ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrsource : ball (0 : E) r ⊆ Ψ.source := by
    simpa only [Ψ] using (Metric.ball_subset_ball hrs.le).trans hsource
  have hdens (z : E) (hz : z ∈ ball (0 : E) r) :
      (1 - ε) * f 0 ≤ f z ∧ f z ≤ (1 + ε) * f 0 := by
    have hzδ : dist z (0 : E) < δ :=
      (Metric.mem_ball.mp hz).trans hrδ
    have hzclose := hclose (hrsource hz) hzδ
    rw [Real.dist_eq] at hzclose
    exact ⟨by nlinarith [neg_lt_of_abs_lt hzclose],
      by nlinarith [lt_of_abs_lt hzclose]⟩
  have hlow :
      ENNReal.ofReal ((1 - ε) * f 0) *
          (modelHaar (E := E)) (ball (0 : E) r) ≤
        riemannianVolumeMeasure (I := I) (M := M) g
          (Ψ '' ball (0 : E) r) := by
    exact param_vol_ge (I := I) g Ψ measurableSet_ball hrsource
      (fun z hz => (hdens z hz).1)
  have hupp :
      riemannianVolumeMeasure (I := I) (M := M) g
          (Ψ '' ball (0 : E) r) ≤
        ENNReal.ofReal ((1 + ε) * f 0) *
          (modelHaar (E := E)) (ball (0 : E) r) := by
    rw [riemannianVolumeMeasure_image_param_eq
      (I := I) g Ψ measurableSet_ball hrsource]
    calc
      (∫⁻ z in ball (0 : E) r, ENNReal.ofReal (f z)
          ∂(modelHaar (E := E))) ≤
          ∫⁻ _z in ball (0 : E) r, ENNReal.ofReal ((1 + ε) * f 0)
            ∂(modelHaar (E := E)) := by
        refine MeasureTheory.setLIntegral_mono' measurableSet_ball ?_
        intro z hz
        exact ENNReal.ofReal_le_ofReal (hdens z hz).2
      _ = ENNReal.ofReal ((1 + ε) * f 0) *
          (modelHaar (E := E)) (ball (0 : E) r) := by
        rw [MeasureTheory.setLIntegral_const]
  have hball : smoothLocalBallVolume (I := I) g p r =
      riemannianVolumeMeasure (I := I) (M := M) g
        (Ψ '' ball (0 : E) r) := by
    exact smoothLocalBall_eq_normal (I := I) g hEnorm p hr hre
  constructor
  · rw [hball]
    simpa only [f, Ψ, modelHaar_ball (E := E) hr] using hlow
  · rw [hball]
    simpa only [f, Ψ, modelHaar_ball (E := E) hr] using hupp

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem smoothExistsEuclidRatio
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T3Space M] [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (ε : Real) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ ρ : Real, 0 < ρ ∧ ∀ {r : Real}, 0 < r → r < ρ →
      ENNReal.ofReal (1 - ε) *
          (ENNReal.ofReal (r ^ Module.finrank Real E) *
            (MeasureTheory.volume : MeasureTheory.Measure E) (ball (0 : E) 1)) ≤
        smoothLocalBallVolume (I := I) g p r ∧
      smoothLocalBallVolume (I := I) g p r ≤
        ENNReal.ofReal (1 + ε) *
          (ENNReal.ofReal (r ^ Module.finrank Real E) *
            (MeasureTheory.volume : MeasureTheory.Measure E) (ball (0 : E) 1)) := by
  obtain ⟨c, hc, _hcpos, ρ, hρ, hratio⟩ :=
    smoothExistsBallRatio (I := I) g hEnorm p ε hε
  have hhaar :
      ENNReal.ofReal c * (modelHaar (E := E)) (ball (0 : E) 1) =
        (MeasureTheory.volume : MeasureTheory.Measure E) (ball (0 : E) 1) := by
    have h := congrArg (fun μ : MeasureTheory.Measure E => μ (ball (0 : E) 1))
      (framedDens_haar (I := I) g p)
    simpa only [MeasureTheory.Measure.smul_apply, smul_eq_mul, hc] using h
  have hoflow : ENNReal.ofReal ((1 - ε) * c) =
      ENNReal.ofReal (1 - ε) * ENNReal.ofReal c :=
    ENNReal.ofReal_mul (sub_nonneg.mpr hε1.le)
  have hofupp : ENNReal.ofReal ((1 + ε) * c) =
      ENNReal.ofReal (1 + ε) * ENNReal.ofReal c :=
    ENNReal.ofReal_mul (by positivity)
  refine ⟨ρ, hρ, ?_⟩
  intro r hr hrρ
  obtain ⟨hlow, hupp⟩ := hratio hr hrρ
  constructor
  · calc
      ENNReal.ofReal (1 - ε) *
          (ENNReal.ofReal (r ^ Module.finrank Real E) *
            (MeasureTheory.volume : MeasureTheory.Measure E) (ball (0 : E) 1)) =
          ENNReal.ofReal ((1 - ε) * c) *
            (ENNReal.ofReal (r ^ Module.finrank Real E) *
              (modelHaar (E := E)) (ball (0 : E) 1)) := by
        rw [hoflow, ← hhaar]
        simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ smoothLocalBallVolume (I := I) g p r := hlow
  · calc
      smoothLocalBallVolume (I := I) g p r ≤
          ENNReal.ofReal ((1 + ε) * c) *
            (ENNReal.ofReal (r ^ Module.finrank Real E) *
              (modelHaar (E := E)) (ball (0 : E) 1)) := hupp
      _ = ENNReal.ofReal (1 + ε) *
          (ENNReal.ofReal (r ^ Module.finrank Real E) *
            (MeasureTheory.volume : MeasureTheory.Measure E) (ball (0 : E) 1)) := by
        rw [hofupp, ← hhaar]
        simp only [mul_assoc, mul_comm, mul_left_comm]

private theorem model_unitBall_volume_eq :
    (volume : Measure E) (Metric.ball (0 : E) 1) =
      euclideanUnitBallVolume (Module.finrank ℝ E) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  let : Nonempty (Fin (Module.finrank ℝ E)) :=
    Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  simp only [euclideanUnitBallVolume, InnerProductSpace.volume_ball,
    finrank_euclideanSpace, Fintype.card_fin]

variable [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianBallOf_volume_small_radius_bounds
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
      ENNReal.ofReal (1 - ε) *
          (euclideanUnitBallVolume (Module.finrank ℝ E) *
            ENNReal.ofReal (r ^ Module.finrank ℝ E)) ≤
        riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) ∧
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) ≤
        ENNReal.ofReal (1 + ε) *
          (euclideanUnitBallVolume (Module.finrank ℝ E) *
            ENNReal.ofReal (r ^ Module.finrank ℝ E)) := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) g := fun x v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hvolume (r : ℝ) : smoothLocalBallVolume (I := I) g p r =
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) := by
    let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
    change riemannianVolumeMeasure (I := I) (M := M) g (Metric.ball p r) = _
    congr 1
    ext z
    simp only [Metric.mem_ball, riemannianBallOf, Set.mem_ofPred_eq]
    rw [dist_comm, HopfRinow.riemMetric_dist_eq (I := I)]
    change (Manifold.riemannianEDist I p z).toReal < r ↔
      Manifold.riemannianEDist I p z < ENNReal.ofReal r
    exact (ENNReal.lt_ofReal_iff_toReal_lt
      (riemannianEDist_ne_top (I := I) p z)).symm
  obtain ⟨ρ, hρ, hbounds⟩ := smoothExistsEuclidRatio (I := I) g hEnorm p ε hε hε1
  refine ⟨ρ, hρ, ?_⟩
  intro r hr hrρ
  simpa only [hvolume, model_unitBall_volume_eq, mul_comm] using hbounds hr hrρ

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SmoothSmallBallBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SmallBallEuclideanRatio.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

private theorem tendsto_one_of_eventual_real_bounds
    {α : Type*} {l : Filter α} {f : α → ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ a in l,
      ENNReal.ofReal (1 - ε) ≤ f a ∧ f a ≤ ENNReal.ofReal (1 + ε)) :
    Tendsto f l (𝓝 1) := by
  have hfinite : ∀ᶠ a in l, f a ≠ ⊤ := by
    filter_upwards [h (1 / 2) (by norm_num) (by norm_num)] with a ha
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha.2
  have hreal : Tendsto (fun a => (f a).toReal) l (𝓝 (1 : ℝ)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    filter_upwards [h δ hδ hδ1, hfinite] with a ha hfin
    have hlo := ENNReal.toReal_mono hfin ha.1
    have hhi := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha.2
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1.le)] at hlo
    rw [ENNReal.toReal_ofReal (by linarith only [hδ] : 0 ≤ 1 + δ)] at hhi
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith only [hlo, hδε], by linarith only [hhi, hδε]⟩
  have hback : (fun a => ENNReal.ofReal (f a).toReal) =ᶠ[l] f := by
    filter_upwards [hfinite] with a ha
    exact ENNReal.ofReal_toReal ha
  simpa only [ENNReal.ofReal_one] using (ENNReal.tendsto_ofReal hreal).congr' hback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] [ConnectedSpace M]

private local instance smallBallModelMeasurable : MeasurableSpace E := borel E
private local instance smallBallModelBorel : BorelSpace E := ⟨rfl⟩
private local instance smallBallMeasurable : MeasurableSpace M := borel M
private local instance smallBallBorel : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem tendsto_normalizedBallVolumeRatio_nhdsGT_zero
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M) :
    Tendsto (normalizedBallVolumeRatio g p) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  apply tendsto_one_of_eventual_real_bounds
  intro ε hε hε1
  obtain ⟨ρ, hρ, hbounds⟩ := riemannianBallOf_volume_small_radius_bounds
    g hcomplete p hε hε1
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have hden0 : euclideanUnitBallVolume (Module.finrank ℝ E) *
      ENNReal.ofReal (r ^ Module.finrank ℝ E) ≠ 0 :=
    mul_ne_zero (euclideanUnitBallVolume_pos _).ne'
      (ENNReal.ofReal_pos.mpr (pow_pos hr.1 _)).ne'
  have hdent : euclideanUnitBallVolume (Module.finrank ℝ E) *
      ENNReal.ofReal (r ^ Module.finrank ℝ E) ≠ ⊤ :=
    ENNReal.mul_ne_top (euclideanUnitBallVolume_ne_top _) ENNReal.ofReal_ne_top
  obtain ⟨hlo, hhi⟩ := hbounds r hr.1 hr.2
  constructor
  · exact (ENNReal.le_div_iff_mul_le (Or.inl hden0) (Or.inl hdent)).mpr hlo
  · exact (ENNReal.div_le_iff hden0 hdent).mpr hhi

theorem tendsto_riemannianBallOf_volume_div_pow_nhdsGT_zero
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M) :
    Tendsto (fun r : ℝ =>
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) /
        ENNReal.ofReal (r ^ Module.finrank ℝ E))
      (𝓝[>] (0 : ℝ)) (𝓝 (euclideanUnitBallVolume (Module.finrank ℝ E))) := by
  have hlim := ENNReal.Tendsto.const_mul
    (a := euclideanUnitBallVolume (Module.finrank ℝ E))
    (tendsto_normalizedBallVolumeRatio_nhdsGT_zero g hcomplete p) (Or.inl one_ne_zero)
  rw [mul_one] at hlim
  apply hlim.congr'
  apply Eventually.of_forall
  intro r
  unfold normalizedBallVolumeRatio
  simpa only [mul_div_assoc] using
    (ENNReal.mul_div_mul_left
      (riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r))
      (ENNReal.ofReal (r ^ Module.finrank ℝ E))
      (euclideanUnitBallVolume_pos _).ne' (euclideanUnitBallVolume_ne_top _))

theorem tendsto_riemannianBallOf_realVolume_div_pow_nhdsGT_zero
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M) :
    Tendsto (fun r : ℝ =>
      (riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r)).toReal /
        r ^ Module.finrank ℝ E)
      (𝓝[>] (0 : ℝ)) (𝓝 (euclideanUnitBallVolume (Module.finrank ℝ E)).toReal) := by
  have hlim := (ENNReal.tendsto_toReal (euclideanUnitBallVolume_ne_top _)).comp
    (tendsto_riemannianBallOf_volume_div_pow_nhdsGT_zero g hcomplete p)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrpos : 0 < r := hr
  simp only [Function.comp_apply, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (pow_nonneg hrpos.le _)]

private theorem riemannianBallOf_volume_continuity_data
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 < R) :
    ContinuousAt (fun r : ℝ =>
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r)) R ∧
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p R) ≠ ⊤ := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) g := fun x v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  exact ⟨smooth_segBall_vol_cont (I := I) g hEnorm p hR,
    (segmentBall_vol_fin (I := I) g hEnorm p (R := R)).ne⟩

theorem continuousAt_riemannianBallOf_volume
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 < R) :
    ContinuousAt (fun r : ℝ =>
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r)) R :=
  (riemannianBallOf_volume_continuity_data g hcomplete p hR).1

theorem continuousAt_riemannianBallOf_realVolume_div_pow
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 < R) :
    ContinuousAt (fun r : ℝ =>
      (riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r)).toReal /
        r ^ Module.finrank ℝ E) R := by
  obtain ⟨hvol, hfinite⟩ := riemannianBallOf_volume_continuity_data g hcomplete p hR
  exact ((ENNReal.continuousAt_toReal hfinite).comp
    (f := fun r : ℝ =>
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r)) hvol).div
    (continuousAt_id.pow _) (pow_ne_zero _ hR.ne')

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/SmallBallEuclideanRatio.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/HalfEuclideanScale.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

universe u uE uH

section Static

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] [ConnectedSpace M]

private local instance halfScaleMeasurable : MeasurableSpace M := borel M
private local instance halfScaleBorel : BorelSpace M := ⟨rfl⟩

theorem exists_halfEuclideanScale
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete (I := I) g)
    (p : M)
    (hunit : riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p 1) <
      euclideanUnitBallVolume (Module.finrank ℝ E) / 2) :
    ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p delta) =
        (euclideanUnitBallVolume (Module.finrank ℝ E) / 2) *
          ENNReal.ofReal (delta ^ Module.finrank ℝ E) := by
  let n := Module.finrank ℝ E
  let omega := euclideanUnitBallVolume n
  let theta : ℝ → ℝ := fun r =>
    (riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r)).toReal / r ^ n
  have homega : 0 < omega.toReal :=
    ENNReal.toReal_pos (euclideanUnitBallVolume_pos n).ne' (euclideanUnitBallVolume_ne_top n)
  have hhalftop : omega / 2 ≠ ⊤ :=
    ENNReal.div_ne_top (euclideanUnitBallVolume_ne_top n) (by norm_num)
  have hunitfinite :
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p 1) ≠ ⊤ :=
    ne_top_of_le_ne_top hhalftop hunit.le
  have htheta_one : theta 1 < omega.toReal / 2 := by
    have hreal := (ENNReal.toReal_lt_toReal hunitfinite hhalftop).2 hunit
    simpa only [theta, one_pow, div_one, ENNReal.toReal_div, ENNReal.toReal_ofNat] using hreal
  have hlimit : Tendsto theta (𝓝[>] (0 : ℝ)) (𝓝 omega.toReal) :=
    tendsto_riemannianBallOf_realVolume_div_pow_nhdsGT_zero g hcomplete p
  have hnear : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), omega.toReal / 2 < theta r :=
    hlimit.eventually (Ioi_mem_nhds (half_lt_self homega))
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 1 :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  obtain ⟨a, ha, htheta_a⟩ := (hsmall.and hnear).exists
  have hcontinuous : ContinuousOn theta (Set.Icc a 1) := by
    intro r hr
    exact (continuousAt_riemannianBallOf_realVolume_div_pow g hcomplete p
      (ha.1.trans_le hr.1)).continuousWithinAt
  obtain ⟨delta, hdelta, hequal⟩ :=
    intermediate_value_Icc' ha.2.le hcontinuous ⟨htheta_one.le, htheta_a.le⟩
  have hdelta_pos : 0 < delta := ha.1.trans_le hdelta.1
  have hdelta_lt : delta < 1 := by
    by_contra hn
    have hdelta_one : delta = 1 := le_antisymm hdelta.2 (le_of_not_gt hn)
    rw [hdelta_one] at hequal
    exact htheta_one.ne hequal
  have hdeltafinite :
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p delta) ≠ ⊤ :=
    ne_top_of_le_ne_top hunitfinite
      (measure_mono (riemannianBallOf_mono (I := I) g p hdelta.2))
  have hrealEqual :
      (riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p delta)).toReal =
        (omega.toReal / 2) * delta ^ n :=
    (div_eq_iff (pow_ne_zero _ hdelta_pos.ne')).1 hequal
  refine ⟨delta, hdelta_pos, hdelta_lt, ?_⟩
  apply (ENNReal.toReal_eq_toReal_iff' hdeltafinite
    (ENNReal.mul_ne_top hhalftop ENNReal.ofReal_ne_top)).1
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (pow_nonneg hdelta_pos.le _)] using hrealEqual

end Static

section VaryingPointed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (X : PointedRiemannianSeq.{u, uE, uH} (I := I))

private local instance halfScaleSourceTopology (i : ℕ) : TopologicalSpace (X.obj i).M :=
  (X.obj i).topology
private local instance halfScaleSourceCharted (i : ℕ) : ChartedSpace H (X.obj i).M :=
  (X.obj i).charted
private local instance halfScaleSourceSmooth (i : ℕ) : IsManifold I ∞ (X.obj i).M :=
  (X.obj i).smooth
private local instance halfScaleSourceT2 (i : ℕ) : T2Space (X.obj i).M := (X.obj i).t2
private local instance halfScaleSourceSigma (i : ℕ) : SigmaCompactSpace (X.obj i).M :=
  (X.obj i).sigmaCompact
private local instance halfScaleSourceTangentT2 (i : ℕ) : T2Space (TangentBundle I (X.obj i).M) :=
  (X.obj i).t2TangentBundle
private local instance halfScaleSourceMeasurable (i : ℕ) : MeasurableSpace (X.obj i).M :=
  borel (X.obj i).M
private local instance halfScaleSourceBorel (i : ℕ) : BorelSpace (X.obj i).M := ⟨rfl⟩

theorem exists_halfEuclideanScales_tendsto_zero
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ, ConnectedSpace (X.obj i).M)
    (hunit : ∀ i : ℕ,
      riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
        (riemannianBallOf (I := I) (X.obj i).metric (X.obj i).basepoint 1) <
          euclideanUnitBallVolume (Module.finrank ℝ E) / 2)
    (hcollapse : Tendsto (fun i : ℕ =>
      riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
        (riemannianBallOf (I := I) (X.obj i).metric (X.obj i).basepoint 1))
      atTop (𝓝 0)) :
    ∃ delta : ℕ → ℝ,
      (∀ i : ℕ, 0 < delta i ∧ delta i < 1 ∧
        riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
          (riemannianBallOf (I := I) (X.obj i).metric (X.obj i).basepoint (delta i)) =
            (euclideanUnitBallVolume (Module.finrank ℝ E) / 2) *
              ENNReal.ofReal ((delta i) ^ Module.finrank ℝ E)) ∧
      Tendsto delta atTop (𝓝 0) := by
  classical
  have hscales : ∀ i : ℕ, ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
      riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
        (riemannianBallOf (I := I) (X.obj i).metric (X.obj i).basepoint delta) =
          (euclideanUnitBallVolume (Module.finrank ℝ E) / 2) *
            ENNReal.ofReal (delta ^ Module.finrank ℝ E) := by
    intro i
    let _ : ConnectedSpace (X.obj i).M := hconnected i
    have hg : RiemannianMetricComplete (I := I) (X.obj i).metric :=
      ⟨hcomplete.complete i⟩
    exact exists_halfEuclideanScale (I := I) (X.obj i).metric hg
      (X.obj i).basepoint (hunit i)
  choose delta hpositive hsmall hequal using hscales
  refine ⟨delta, fun i => ⟨hpositive i, hsmall i, hequal i⟩, ?_⟩
  let n := Module.finrank ℝ E
  let a : ℝ≥0∞ := euclideanUnitBallVolume n / 2
  have ha : 0 < a :=
    ENNReal.div_pos (euclideanUnitBallVolume_pos n).ne' (by norm_num)
  have hbound : ∀ i : ℕ, a * ENNReal.ofReal ((delta i) ^ n) ≤
      riemannianVolumeMeasure (I := I) (M := (X.obj i).M) (X.obj i).metric
        (riemannianBallOf (I := I) (X.obj i).metric (X.obj i).basepoint 1) := by
    intro i
    exact (hequal i).symm.le.trans
      (measure_mono (riemannianBallOf_mono (I := I) (X.obj i).metric
        (X.obj i).basepoint (hsmall i).le))
  apply Metric.tendsto_nhds.2
  intro epsilon hepsilon
  have hthreshold : 0 < a * ENNReal.ofReal (epsilon ^ n) :=
    ENNReal.mul_pos ha.ne' (ENNReal.ofReal_pos.mpr (pow_pos hepsilon n)).ne'
  filter_upwards [hcollapse.eventually (Iio_mem_nhds hthreshold)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hpositive i).le]
  by_contra hn
  have hle : epsilon ≤ delta i := le_of_not_gt hn
  have hpower : ENNReal.ofReal (epsilon ^ n) ≤ ENNReal.ofReal ((delta i) ^ n) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hepsilon.le hle n)
  exact hi.not_ge ((mul_le_mul_right hpower a).trans (hbound i))

end VaryingPointed

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/HalfEuclideanScale.lean ======
