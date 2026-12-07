-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Integral/ComplexSquare.lean, DifferentialGeometry/Topology/LoopSpace/CylinderLipschitz.lean, DifferentialGeometry/Geometry/Measure/Area/GeodesicStripLipschitz.lean, DifferentialGeometry/Geometry/Measure/Area/ExtendedGeodesicStrip.lean, DifferentialGeometry/Geometry/Measure/Area/GeodesicStripArea.lean, DifferentialGeometry/Geometry/Measure/Area/GeodesicAnnulus.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.Prod
import Submission.DG.Analysis.Elliptic.ComplexPlane.Strip
import Submission.DG.Topology.LoopSpace.Lipschitz
import Submission.DG.Geometry.Measure.Area.GeodesicStrip
import Submission.DG.Geometry.Metric.CompactSourceLipschitz
import Submission.DG.Geometry.Measure.Area.ManifoldRademacherSource
import Submission.DG.Geometry.Metric.CurveLength

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/ComplexSquare.lean ======
section




noncomputable section

open Set MeasureTheory

namespace DifferentialGeometry.Analysis


theorem integrable_unitSquare_coordinates {f : ℂ → ℝ} (hf : IntegrableOn f unitSquare) :
    IntegrableOn (fun p : ℝ × ℝ => f (Complex.measurableEquivRealProd.symm p))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) := by
  have h := (Complex.volume_preserving_equiv_real_prod.symm.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hf
  exact h



theorem integral_unitSquare_eq_iterated {f : ℂ → ℝ} (hf : IntegrableOn f unitSquare) :
    ∫ z in unitSquare, f z =
      ∫ v in Icc (0 : ℝ) 1, ∫ θ in Icc (0 : ℝ) 1, f (Complex.measurableEquivRealProd.symm (v, θ)) := by
  have h := Complex.volume_preserving_equiv_real_prod.symm.integral_comp' (unitSquare.indicator f)
  change (∫ p : ℝ × ℝ, (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator
    (fun q => f (Complex.measurableEquivRealProd.symm q)) p) = _ at h
  rw [integral_indicator (measurableSet_Icc.prod measurableSet_Icc),
    integral_indicator isCompact_unitSquare.measurableSet] at h
  exact h.symm.trans (setIntegral_prod _ (integrable_unitSquare_coordinates hf))

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/ComplexSquare.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/CylinderLipschitz.lean ======
section




noncomputable section

open scoped NNReal ENNReal

namespace DifferentialGeometry.Topology

variable {Q : Type*} [PseudoEMetricSpace Q]



theorem cylinder_lipschitz_of_lift {F : ℝ × loopCircle → Q} {K : ℝ≥0}
    (hF : LipschitzWith K (fun p : ℝ × ℝ => F (p.1, (p.2 : loopCircle)))) :
    LipschitzWith (K + K) F := by
  have htime (θ : loopCircle) : LipschitzWith K (fun v : ℝ => F (v, θ)) := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    intro v w
    simpa only [Prod.edist_eq, edist_self, max_eq_left (show (0 : ℝ≥0∞) ≤ edist v w from bot_le)] using hF (v, t) (w, t)
  have hcircle (v : ℝ) : LipschitzWith K (fun θ : loopCircle => F (v, θ)) := by
    apply loop_lipschitz_of_lift
    intro s t
    simpa only [Prod.edist_eq, edist_self, max_eq_right (show (0 : ℝ≥0∞) ≤ edist s t from bot_le)] using hF (v, s) (v, t)
  exact LipschitzWith.uncurry htime hcircle

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/CylinderLipschitz.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/GeodesicStripLipschitz.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M] [Nonempty M] [PreconnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace




theorem exists_geodesicStrip_lipschitz_radius (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ (γ₀ γ₁ : ℝ → M) (L₀ L₁ : ℝ≥0),
      (∀ s t, riemannianEDistOf g (γ₀ s) (γ₀ t) ≤ (L₀ : ℝ≥0∞) * edist s t) →
      (∀ s t, riemannianEDistOf g (γ₁ s) (γ₁ t) ≤ (L₁ : ℝ≥0∞) * edist s t) →
      (∀ t, riemannianEDistOf g (γ₀ t) (γ₁ t) ≤ (ρ : ℝ≥0∞)) →
      ∃ K : ℝ≥0, ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 →
        ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 →
          riemannianEDistOf g (geodesicStrip g γ₀ γ₁ z) (geodesicStrip g γ₀ γ₁ w) ≤
            (K : ℝ≥0∞) * edist z w := by
  obtain ⟨n, e, r, he, hleft, ρ, _, O, hρ, hO, hF, hregion⟩ :=
    exists_geodesicInterpolation_ambient_bound g
  let F := fun p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
    geodesicInterpolation g (r p.2.1) (r p.2.2) p.1
  let B : Set (ℝ × (M × M)) := Icc 0 1 ×ˢ
    {p | riemannianEDistOf g p.1 p.2 ≤ (ρ : ℝ≥0∞)}
  have hB : IsCompact B := by
    let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
    exact isCompact_Icc.prod (isClosed_le (continuous_fst.edist continuous_snd) continuous_const).isCompact
  let eB : ℝ × (M × M) → ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    fun p => (p.1, (e p.2.1, e p.2.2))
  have heB : Continuous eB := continuous_fst.prodMk
    ((he.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
      (he.continuous.comp (continuous_snd.comp continuous_snd)))
  have hBO : eB '' B ⊆ O := by
    rintro _ ⟨⟨t, x, y⟩, hp, rfl⟩
    exact (hregion t hp.1 x y hp.2).1
  obtain ⟨Cf, hCf⟩ := exists_compact_source_riemannian_lipschitz g hO
    (hF.of_le (by simp)) (hB.image heB) hBO
  obtain ⟨Ce, _, hCe⟩ := exists_riemannian_lipschitz_of_contMDiff g (he.of_le (by simp))
  refine ⟨ρ, hρ, fun γ₀ γ₁ L₀ L₁ h₀ h₁ hnear => ?_⟩
  have hcomp (γ : ℝ → M) (L : ℝ≥0)
      (hγ : ∀ s t, riemannianEDistOf g (γ s) (γ t) ≤ (L : ℝ≥0∞) * edist s t) :
      LipschitzWith (Ce * L) (e ∘ γ) := by
    intro s t
    apply (hCe (γ s) (γ t)).trans
    have hm : (Ce : ℝ≥0∞) * riemannianEDistOf g (γ s) (γ t) ≤
        (Ce : ℝ≥0∞) * ((L : ℝ≥0∞) * edist s t) := by
      gcongr
      exact hγ s t
    simpa only [ENNReal.coe_mul, mul_assoc] using hm
  let P : ℂ → ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    fun z => (z.re, (e (γ₀ z.im), e (γ₁ z.im)))
  obtain ⟨Kp, hP⟩ : ∃ Kp : ℝ≥0, LipschitzWith Kp P :=
    ⟨_, Complex.reCLM.lipschitzWith.prodMk
      (((hcomp γ₀ L₀ h₀).comp Complex.imCLM.lipschitzWith).prodMk
        ((hcomp γ₁ L₁ h₁).comp Complex.imCLM.lipschitzWith))⟩
  have hPB (z : ℂ) (hz : z.re ∈ Icc (0 : ℝ) 1) : P z ∈ eB '' B :=
    mem_image_of_mem eB (show (z.re, (γ₀ z.im, γ₁ z.im)) ∈ B from ⟨hz, hnear z.im⟩)
  refine ⟨Cf * Kp, fun z hz w hw => ?_⟩
  have hm : (Cf : ℝ≥0∞) * edist (P z) (P w) ≤ (Cf : ℝ≥0∞) * ((Kp : ℝ≥0∞) * edist z w) := by
    gcongr
    exact hP z w
  have h := (hCf (P z) (hPB z hz) (P w) (hPB w hw)).trans hm
  simpa only [F, P, hleft, geodesicStrip, ENNReal.coe_mul, mul_assoc] using h

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/GeodesicStripLipschitz.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/ExtendedGeodesicStrip.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry Filter MeasureTheory
open DifferentialGeometry.Analysis
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M]



def extendedGeodesicStrip (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ₀ γ₁ : ℝ → M) : ℂ → M :=
  geodesicStrip g γ₀ γ₁ ∘ stripClamp

theorem extendedGeodesicStrip_eq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ₀ γ₁ : ℝ → M) {z : ℂ} (hz : z ∈ unitStrip) :
    extendedGeodesicStrip g γ₀ γ₁ z = geodesicStrip g γ₀ γ₁ z := by
  simp only [extendedGeodesicStrip, Function.comp_apply, stripClamp_eq_self hz]

theorem extendedGeodesicStrip_density_eq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ₀ γ₁ : ℝ → M) {z : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) 1) :
    riemannianAreaDensity g (extendedGeodesicStrip g γ₀ γ₁) z =
      riemannianAreaDensity g (geodesicStrip g γ₀ γ₁) z := by
  apply riemannianAreaDensity_congr
  filter_upwards [stripClamp_eventually_eq_id hz] with w hw
  exact congrArg (geodesicStrip g γ₀ γ₁) hw



theorem exists_extendedGeodesicStrip_lipschitz_radius [Nonempty M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ (γ₀ γ₁ : ℝ → M) (L₀ L₁ : ℝ≥0),
      (∀ s t, riemannianEDistOf g (γ₀ s) (γ₀ t) ≤ (L₀ : ℝ≥0∞) * edist s t) →
      (∀ s t, riemannianEDistOf g (γ₁ s) (γ₁ t) ≤ (L₁ : ℝ≥0∞) * edist s t) →
      (∀ t, riemannianEDistOf g (γ₀ t) (γ₁ t) ≤ (ρ : ℝ≥0∞)) →
      ∃ K : ℝ≥0, ∀ z w : ℂ,
        riemannianEDistOf g (extendedGeodesicStrip g γ₀ γ₁ z) (extendedGeodesicStrip g γ₀ γ₁ w) ≤
          (K : ℝ≥0∞) * edist z w := by
  obtain ⟨ρ, hρ, hstrip⟩ := exists_geodesicStrip_lipschitz_radius g
  obtain ⟨C, hC⟩ := exists_lipschitz_stripClamp
  refine ⟨ρ, hρ, fun γ₀ γ₁ L₀ L₁ h₀ h₁ hnear => ?_⟩
  obtain ⟨K, hK⟩ := hstrip γ₀ γ₁ L₀ L₁ h₀ h₁ hnear
  refine ⟨K * C, fun z w => ?_⟩
  apply (hK (stripClamp z) (stripClamp_mem z) (stripClamp w) (stripClamp_mem w)).trans
  have h : (K : ℝ≥0∞) * edist (stripClamp z) (stripClamp w) ≤
      (K : ℝ≥0∞) * ((C : ℝ≥0∞) * edist z w) := by
    gcongr
    exact hC z w
  simpa only [ENNReal.coe_mul, mul_assoc] using h



theorem integrable_extendedGeodesicStrip_density
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ₀ γ₁ : ℝ → M} {K : ℝ≥0}
    (hK : ∀ z w : ℂ,
      riemannianEDistOf g (extendedGeodesicStrip g γ₀ γ₁ z) (extendedGeodesicStrip g γ₀ γ₁ w) ≤
        (K : ℝ≥0∞) * edist z w) :
    IntegrableOn (riemannianAreaDensity g (extendedGeodesicStrip g γ₀ γ₁)) unitSquare := by
  have : IsFiniteMeasure (volume.restrict unitSquare) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (isCompact_unitSquare.measure_lt_top (μ := volume))⟩
  exact integrableOn_riemannianAreaDensity_of_lipschitz g hK unitSquare

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/ExtendedGeodesicStrip.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/GeodesicStripArea.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry Filter MeasureTheory
open DifferentialGeometry.Analysis
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M] [Nonempty M] [PreconnectedSpace M]





theorem exists_geodesicStrip_area_bound (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ ρ C : ℝ≥0, 0 < ρ ∧ 0 < C ∧ ∀ (γ₀ γ₁ : ℝ → M) (L₀ L₁ D : ℝ≥0),
      (∀ s t, riemannianEDistOf g (γ₀ s) (γ₀ t) ≤ (L₀ : ℝ≥0∞) * edist s t) →
      (∀ s t, riemannianEDistOf g (γ₁ s) (γ₁ t) ≤ (L₁ : ℝ≥0∞) * edist s t) →
      D ≤ ρ → (∀ t, riemannianEDistOf g (γ₀ t) (γ₁ t) ≤ (D : ℝ≥0∞)) →
      (∃ K : ℝ≥0, ∀ z w : ℂ,
        riemannianEDistOf g (extendedGeodesicStrip g γ₀ γ₁ z) (extendedGeodesicStrip g γ₀ γ₁ w) ≤
          (K : ℝ≥0∞) * edist z w) ∧
      riemannianArea g (extendedGeodesicStrip g γ₀ γ₁) unitSquare ≤
        C * D * (riemannianCurveLength g γ₀ 0 1 + riemannianCurveLength g γ₁ 0 1) := by
  obtain ⟨ρ₁, C, hρ₁, hC, hdensity⟩ := exists_geodesicStrip_density_bound g
  obtain ⟨ρ₂, hρ₂, hlip⟩ := exists_extendedGeodesicStrip_lipschitz_radius g
  refine ⟨min ρ₁ ρ₂, C, lt_min hρ₁ hρ₂, hC, fun γ₀ γ₁ L₀ L₁ D h₀ h₁ hD hnear => ?_⟩
  have hnear₁ (t : ℝ) : riemannianEDistOf g (γ₀ t) (γ₁ t) ≤ (ρ₁ : ℝ≥0∞) :=
    (hnear t).trans (by exact_mod_cast hD.trans (min_le_left ρ₁ ρ₂))
  have hnear₂ (t : ℝ) : riemannianEDistOf g (γ₀ t) (γ₁ t) ≤ (ρ₂ : ℝ≥0∞) :=
    (hnear t).trans (by exact_mod_cast hD.trans (min_le_right ρ₁ ρ₂))
  obtain ⟨K, hK⟩ := hlip γ₀ γ₁ L₀ L₁ h₀ h₁ hnear₂
  refine ⟨⟨K, hK⟩, ?_⟩
  let f : ℂ → ℝ := riemannianAreaDensity g (extendedGeodesicStrip g γ₀ γ₁)
  have hf : IntegrableOn f unitSquare := integrable_extendedGeodesicStrip_density g hK
  have hprod : Integrable (fun p : ℝ × ℝ => f (Complex.measurableEquivRealProd.symm p))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact integrable_unitSquare_coordinates hf
  have hs₀ := integrableOn_riemannianCurveSpeed g h₀ (Icc (0 : ℝ) 1)
  have hs₁ := integrableOn_riemannianCurveSpeed g h₁ (Icc (0 : ℝ) 1)
  have htime : ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1), v ∈ Ioo (0 : ℝ) 1 := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hbound : ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1),
      (∫ θ in Icc (0 : ℝ) 1, f (Complex.measurableEquivRealProd.symm (v, θ))) ≤
        (C : ℝ) * D * (riemannianCurveLength g γ₀ 0 1 + riemannianCurveLength g γ₁ 0 1) := by
    filter_upwards [htime, hprod.prod_right_ae] with v hv hvint
    calc
      _ ≤ ∫ θ in Icc (0 : ℝ) 1, (C : ℝ) * D *
          (riemannianCurveSpeed g γ₀ θ + riemannianCurveSpeed g γ₁ θ) := by
        apply integral_mono_ae hvint ((hs₀.add hs₁).const_mul ((C : ℝ) * D))
        filter_upwards [ae_restrict_of_ae (ae_mdifferentiableAt_riemannian_curve g h₀),
          ae_restrict_of_ae (ae_mdifferentiableAt_riemannian_curve g h₁)] with θ hθ₀ hθ₁
        let z := Complex.measurableEquivRealProd.symm (v, θ)
        have hz : z.re ∈ Ioo (0 : ℝ) 1 := hv
        have h := hdensity γ₀ γ₁ z (Ioo_subset_Icc_self hz) (hnear₁ θ) hθ₀ hθ₁
        change riemannianAreaDensity g (extendedGeodesicStrip g γ₀ γ₁) z ≤ _
        rw [extendedGeodesicStrip_density_eq g γ₀ γ₁ hz]
        apply h.trans
        have hd : (riemannianEDistOf g (γ₀ θ) (γ₁ θ)).toReal ≤ D := by
          simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top (hnear θ)
        change (C : ℝ) * (riemannianEDistOf g (γ₀ θ) (γ₁ θ)).toReal *
          (riemannianCurveSpeed g γ₀ θ + riemannianCurveSpeed g γ₁ θ) ≤ _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd C.coe_nonneg)
          (add_nonneg (riemannianCurveSpeed_nonneg g γ₀ θ) (riemannianCurveSpeed_nonneg g γ₁ θ))
      _ = _ := by
        rw [integral_const_mul, integral_add hs₀ hs₁,
          ← riemannianCurveLength_eq_integral g h₀, ← riemannianCurveLength_eq_integral g h₁]
  unfold riemannianArea
  rw [integral_unitSquare_eq_iterated hf]
  calc
    _ ≤ ∫ _v in Icc (0 : ℝ) 1,
        (C : ℝ) * D * (riemannianCurveLength g γ₀ 0 1 + riemannianCurveLength g γ₁ 0 1) :=
      integral_mono_ae hprod.integral_prod_left (integrable_const _) hbound
    _ = _ := by simp



theorem extendedGeodesicStrip_self_area_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} {L : ℝ≥0}
    (hγ : ∀ s t, riemannianEDistOf g (γ s) (γ t) ≤ (L : ℝ≥0∞) * edist s t) :
    riemannianArea g (extendedGeodesicStrip g γ γ) unitSquare = 0 := by
  obtain ⟨ρ, C, _, _, h⟩ := exists_geodesicStrip_area_bound g
  have hb := (h γ γ L L 0 hγ hγ (bot_le : (0 : ℝ≥0) ≤ ρ) (fun t => by
    rw [riemannianEDistOf_self, ENNReal.coe_zero])).2
  apply le_antisymm _ (riemannianArea_nonneg g _ _)
  simpa only [NNReal.coe_zero, mul_zero, zero_mul] using hb

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/GeodesicStripArea.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/GeodesicAnnulus.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M]



def geodesicAnnulus (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ₀ γ₁ : loopCircle → M) (p : ℝ × loopCircle) : M :=
  geodesicInterpolation g (γ₀ p.2) (γ₁ p.2) (projIcc 0 1 zero_le_one p.1)

theorem geodesicAnnulus_lift (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ₀ γ₁ : loopCircle → M) (z : ℂ) :
    geodesicAnnulus g γ₀ γ₁ (z.re, (z.im : loopCircle)) =
      extendedGeodesicStrip g (fun t => γ₀ (t : loopCircle)) (fun t => γ₁ (t : loopCircle)) z := rfl

theorem geodesicAnnulus_zero [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ₀ γ₁ : loopCircle → M) (θ : loopCircle) :
    geodesicAnnulus g γ₀ γ₁ (0, θ) = γ₀ θ := by
  simp only [geodesicAnnulus, projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)]
  exact (geodesicInterpolation_spec g).1 _ _

theorem geodesicAnnulus_one [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ₀ γ₁ : loopCircle → M) (θ : loopCircle)
    (h : riemannianEDistOf g (γ₀ θ) (γ₁ θ) ≠ ⊤) :
    geodesicAnnulus g γ₀ γ₁ (1, θ) = γ₁ θ := by
  simp only [geodesicAnnulus, projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)]
  exact (geodesicInterpolation_spec g).2.1 _ _ h

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem geodesicAnnulus_lipschitz_of_strip
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ₀ γ₁ : loopCircle → M} {K : ℝ≥0}
    (hK : ∀ z w : ℂ,
      riemannianEDistOf g
        (extendedGeodesicStrip g (fun t => γ₀ (t : loopCircle)) (fun t => γ₁ (t : loopCircle)) z)
        (extendedGeodesicStrip g (fun t => γ₀ (t : loopCircle)) (fun t => γ₁ (t : loopCircle)) w) ≤
          (K : ℝ≥0∞) * edist z w) :
    ∃ C : ℝ≥0, ∀ p q : ℝ × loopCircle,
      riemannianEDistOf g (geodesicAnnulus g γ₀ γ₁ p) (geodesicAnnulus g γ₀ γ₁ q) ≤
        (C : ℝ≥0∞) * edist p q := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  have hs : LipschitzWith K
      (extendedGeodesicStrip g (fun t => γ₀ (t : loopCircle)) (fun t => γ₁ (t : loopCircle))) := hK
  have hp := hs.comp Complex.equivRealProdCLM.symm.toContinuousLinearMap.lipschitzWith
  have hc := cylinder_lipschitz_of_lift (F := geodesicAnnulus g γ₀ γ₁) hp
  exact ⟨_, hc⟩



def geodesicAnnulusArea (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ₀ γ₁ : loopCircle → M) : ℝ :=
  riemannianArea g
    (extendedGeodesicStrip g (fun t => γ₀ (t : loopCircle)) (fun t => γ₁ (t : loopCircle))) unitSquare

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_geodesicAnnulus_area_bound [Nonempty M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ ρ C : ℝ≥0, 0 < ρ ∧ 0 < C ∧ ∀ (γ₀ γ₁ : loopCircle → M) (L₀ L₁ D : ℝ≥0),
      (∀ s t, riemannianEDistOf g (γ₀ s) (γ₀ t) ≤ (L₀ : ℝ≥0∞) * edist s t) →
      (∀ s t, riemannianEDistOf g (γ₁ s) (γ₁ t) ≤ (L₁ : ℝ≥0∞) * edist s t) →
      D ≤ ρ → (∀ t, riemannianEDistOf g (γ₀ t) (γ₁ t) ≤ (D : ℝ≥0∞)) →
      (∃ K : ℝ≥0, ∀ p q : ℝ × loopCircle,
        riemannianEDistOf g (geodesicAnnulus g γ₀ γ₁ p) (geodesicAnnulus g γ₀ γ₁ q) ≤
          (K : ℝ≥0∞) * edist p q) ∧
      geodesicAnnulusArea g γ₀ γ₁ ≤ C * D *
        (riemannianCurveLength g (fun t => γ₀ (t : loopCircle)) 0 1 +
          riemannianCurveLength g (fun t => γ₁ (t : loopCircle)) 0 1) := by
  obtain ⟨ρ, C, hρ, hC, hstrip⟩ := exists_geodesicStrip_area_bound g
  refine ⟨ρ, C, hρ, hC, fun γ₀ γ₁ L₀ L₁ D h₀ h₁ hD hnear => ?_⟩
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  have h₀' : LipschitzWith L₀ γ₀ := h₀
  have h₁' : LipschitzWith L₁ γ₁ := h₁
  have hl₀ : LipschitzWith L₀ (fun t : ℝ => γ₀ (t : loopCircle)) := by
    simpa only [mul_one, Function.comp_def] using! h₀'.comp loopCircle_projection_lipschitz
  have hl₁ : LipschitzWith L₁ (fun t : ℝ => γ₁ (t : loopCircle)) := by
    simpa only [mul_one, Function.comp_def] using! h₁'.comp loopCircle_projection_lipschitz
  obtain ⟨⟨K, hK⟩, ha⟩ := hstrip _ _ L₀ L₁ D hl₀ hl₁ hD (fun t => hnear (t : loopCircle))
  exact ⟨geodesicAnnulus_lipschitz_of_strip g hK, ha⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/GeodesicAnnulus.lean ======
