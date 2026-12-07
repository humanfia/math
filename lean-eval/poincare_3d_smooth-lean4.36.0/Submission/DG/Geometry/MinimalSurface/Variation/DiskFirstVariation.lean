-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/LocalGreenIdentity.lean, DifferentialGeometry/Analysis/Integration/Integral/ParametricDerivative.lean, DifferentialGeometry/Geometry/Measure/Area/MetricDensityError.lean, DifferentialGeometry/Geometry/Metric/FamilyQuadraticDerivative.lean, DifferentialGeometry/Geometry/Metric/FamilyTimeBound.lean, DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskMetricIntegral.lean, DifferentialGeometry/Geometry/Measure/Area/Pullback.lean, DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskIsotopyIntegral.lean, DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskDivergence.lean, DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskIsotopyDensity.lean, DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskFirstVariation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Submission.DG.Analysis.Elliptic.ComplexPlane.Disk.GreenIdentity
import Submission.DG.Analysis.Calculus.SmoothExtension.Ball
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Submission.DG.Geometry.Measure.Area.ManifoldDensity
import Submission.DG.Geometry.Metric.FamilySectionPairing
import Submission.DG.Geometry.MinimalSurface.Variation.DiskMetricVariation
import Mathlib.Analysis.Calculus.MeanValue
import Submission.DG.Geometry.Metric.CompactTangentBall
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothExtension
import Submission.DG.Geometry.Metric.Pullback.Basic
import Submission.DG.Geometry.Metric.ParameterPullbackFamily
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskMetricDerivative
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskConormal
import Submission.DG.Geometry.MinimalSurface.Variation.ParameterMetricDerivative
import Submission.DG.Bundle.PartialMfderiv.TimeDerivative
import Submission.DG.Topology.Order.Interval
import Submission.DG.Geometry.Geodesic.Equation.Basic
import Submission.DG.Bundle.PartialMfderiv.Parameter
import Submission.DG.Geometry.Connection.SourceSectionPairing
import Submission.DG.Geometry.Comparison.Variation.FirstVariation.Basic
import Submission.DG.Analysis.Calculus.TimeJet.Commutation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/LocalGreenIdentity.lean ======
section




noncomputable section

open Set MeasureTheory Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis


theorem contDiffOn_complexDivergence {F G : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hF : ContDiffOn ℝ ∞ F s) (hG : ContDiffOn ℝ ∞ G s) :
    ContDiffOn ℝ ∞ (complexDivergence F G) s := by
  intro z hz
  have hFz := (hF z hz).contDiffAt (hs.mem_nhds hz)
  have hGz := (hG z hz).contDiffAt (hs.mem_nhds hz)
  exact (((hFz.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).add
    ((hGz.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)).contDiffWithinAt



theorem exists_contDiff_eq_near_closedBall_of_open
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {f : V → ℝ} {s : Set V} {R : ℝ} (hR : 0 ≤ R) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hDs : Metric.closedBall (0 : V) R ⊆ s) :
    ∃ F : V → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      ∀ z ∈ Metric.closedBall (0 : V) R, F =ᶠ[𝓝 z] f := by
  obtain ⟨δ, hδ, hδs⟩ := (isCompact_closedBall (0 : V) R).exists_cthickening_subset_open hs hDs
  rw [cthickening_closedBall hδ.le hR] at hδs
  exact exists_contDiff_compactSupport_eq_near_closedBall hR (by linarith : R < δ + R)
    (hf.mono (Metric.ball_subset_closedBall.trans hδs))




theorem integral_complexDivergence_closedBall_of_open {F G : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hF : ContDiffOn ℝ ∞ F s) (hG : ContDiffOn ℝ ∞ G s)
    {R : ℝ} (hR : 0 < R) (hDs : Metric.closedBall (0 : ℂ) R ⊆ s) :
    (∫ z in Metric.closedBall (0 : ℂ) R, complexDivergence F G z) =
      ∫ θ in -Real.pi..Real.pi, R *
        (F (Complex.polarCoord.symm (R, θ)) * Real.cos θ +
          G (Complex.polarCoord.symm (R, θ)) * Real.sin θ) := by
  obtain ⟨F', hF', _, heF⟩ := exists_contDiff_eq_near_closedBall_of_open hR.le hs hF hDs
  obtain ⟨G', hG', _, heG⟩ := exists_contDiff_eq_near_closedBall_of_open hR.le hs hG hDs
  calc
    _ = ∫ z in Metric.closedBall (0 : ℂ) R, complexDivergence F' G' z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
      unfold complexDivergence
      rw [(heF z hz).fderiv_eq, (heG z hz).fderiv_eq]
    _ = _ := integral_complexDivergence_closedBall (hF'.of_le (by simp))
      (hG'.of_le (by simp)) hR
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro θ _
      have hz : Complex.polarCoord.symm (R, θ) ∈ Metric.closedBall (0 : ℂ) R := by
        simp [Complex.polarCoord_symm_apply, abs_of_pos hR]
      dsimp only
      rw [(heF _ hz).eq_of_nhds, (heG _ hz).eq_of_nhds]

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/ComplexPlane/Disk/LocalGreenIdentity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/ParametricDerivative.lean ======
section


open MeasureTheory Filter Metric Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]

theorem hasDerivWithinAt_integral_of_dominated_loc_of_lip
    {μ : Measure α} {F : 𝕜 → α → E} {F' : α → E} {x₀ : 𝕜} {s t : Set 𝕜}
    {bound : α → ℝ} (hacc : AccPt x₀ (𝓟 t)) (hs : s ∈ 𝓝[t] x₀) (hx : x₀ ∈ s)
    (hF_meas : ∀ᶠ x in 𝓝[t] x₀, AEStronglyMeasurable (F x) μ)
    (hF_int : Integrable (F x₀) μ) (hF'_meas : AEStronglyMeasurable F' μ)
    (h_lip : ∀ᵐ a ∂μ, LipschitzOnWith (Real.nnabs (bound a)) (F · a) s)
    (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, HasDerivWithinAt (F · a) (F' a) t x₀) :
    Integrable F' μ ∧
      HasDerivWithinAt (fun x => ∫ a, F x a ∂μ) (∫ a, F' a ∂μ) t x₀ := by
  have : (𝓝[t \ {x₀}] x₀).NeBot := accPt_principal_iff_nhdsWithin.mp hacc
  have hmono : 𝓝[t \ {x₀}] x₀ ≤ 𝓝[t] x₀ := nhdsWithin_mono x₀ sdiff_subset
  have hF_int' : ∀ᶠ x in 𝓝[t \ {x₀}] x₀, Integrable (F x) μ := by
    filter_upwards [hmono hs, hF_meas.filter_mono hmono] with x hxs hxm
    refine integrable_of_norm_sub_le hxm hF_int
      (bound_integrable.norm.mul_const ‖x - x₀‖) ?_
    filter_upwards [h_lip] with a ha
    simpa only [norm_sub_rev (F x₀ a), Real.norm_eq_abs, Real.coe_nnabs] using ha.norm_sub_le hxs hx
  have h_slope : ∀ᵐ a ∂μ, ∀ x ∈ s, ‖slope (F · a) x₀ x‖ ≤ |bound a| := by
    filter_upwards [h_lip] with a ha x hxs
    rw [slope_def_module, norm_smul, norm_inv]
    calc
      ‖x - x₀‖⁻¹ * ‖F x a - F x₀ a‖ ≤
          ‖x - x₀‖⁻¹ * (|bound a| * ‖x - x₀‖) := by
        gcongr
        exact ha.norm_sub_le hxs hx
      _ ≤ |bound a| := by
        rw [← div_eq_inv_mul]
        exact div_le_of_le_mul₀ (norm_nonneg _) (abs_nonneg _) (le_refl _)
  have hF'_int : Integrable F' μ := by
    refine bound_integrable.norm.mono' hF'_meas ?_
    filter_upwards [h_diff, h_slope] with a ha hd
    apply le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp ha).norm
    filter_upwards [hmono hs] with x hxs
    exact hd x hxs
  refine ⟨hF'_int, ?_⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have heq : (fun x => ∫ a, slope (F · a) x₀ x ∂μ) =ᶠ[𝓝[t \ {x₀}] x₀]
      slope (fun x => ∫ a, F x a ∂μ) x₀ := by
    filter_upwards [hF_int'] with x hxi
    simp only [slope_def_module, integral_smul, integral_sub hxi hF_int]
  refine Filter.Tendsto.congr' heq ?_
  apply tendsto_integral_filter_of_dominated_convergence (fun a => |bound a|)
  · filter_upwards [hF_meas.filter_mono hmono] with x hxm
    simp only [slope_def_module]
    exact (hxm.sub hF_int.aestronglyMeasurable).const_smul _
  · filter_upwards [hmono hs] with x hxs
    exact h_slope.mono (fun a ha => ha x hxs)
  · exact bound_integrable.norm
  · exact h_diff.mono (fun a ha => hasDerivWithinAt_iff_tendsto_slope.mp ha)

theorem hasDerivWithinAt_integral_Icc_of_dominated_loc_of_lip
    {μ : Measure α} {F : ℝ → α → E} {F' : α → E} {x₀ a b : ℝ} {s : Set ℝ}
    {bound : α → ℝ} (hx : x₀ ∈ Ico a b) (hs : s ∈ 𝓝 x₀)
    (hF_meas : ∀ᶠ x in 𝓝[Icc a b] x₀, AEStronglyMeasurable (F x) μ)
    (hF_int : Integrable (F x₀) μ) (hF'_meas : AEStronglyMeasurable F' μ)
    (h_lip : ∀ᵐ u ∂μ, LipschitzOnWith (Real.nnabs (bound u)) (F · u) (Icc a b ∩ s))
    (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ u ∂μ, HasDerivWithinAt (F · u) (F' u) (Icc a b) x₀) :
    Integrable F' μ ∧
      HasDerivWithinAt (fun x => ∫ u, F x u ∂μ) (∫ u, F' u ∂μ) (Icc a b) x₀ := by
  have hacc : AccPt x₀ (𝓟 (Icc a b)) := by
    apply accPt_principal_iff_nhdsWithin.mpr
    apply (left_nhdsWithin_Ioc_neBot hx.2).mono
    apply nhdsWithin_mono
    intro y hy
    exact ⟨⟨hx.1.trans hy.1.le, hy.2⟩, by simpa using hy.1.ne'⟩
  exact hasDerivWithinAt_integral_of_dominated_loc_of_lip hacc
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hs))
    ⟨⟨hx.1, hx.2.le⟩, mem_of_mem_nhds hs⟩
    hF_meas hF_int hF'_meas h_lip bound_integrable h_diff

end DifferentialGeometry.Analysis.Calculus
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/ParametricDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/MetricDensityError.lean ======
section




noncomputable section

open Bundle Manifold DifferentialGeometry
open scoped Bundle Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]





theorem riemannianAreaDensity_metric_relative_error
    (g h : SmoothRiemannianMetric I M) {δ : ℝ} (hδ : 0 ≤ δ)
    (hgh : ∀ (x : M) (v : TangentSpace I x),
      |h.inner x v v - g.inner x v v| ≤ δ * g.inner x v v)
    (U : ℂ → M) (z : ℂ) :
    |riemannianAreaDensity h U z - riemannianAreaDensity g U z| ≤
      δ * riemannianAreaDensity g U z := by
  have hup := riemannianAreaDensity_metric_upper g h (by linarith : 0 < 1 + δ)
    (fun x v => by have hh := (abs_le.mp (hgh x v)).2; linarith) U z
  have hlo : (1 - δ) * riemannianAreaDensity g U z ≤ riemannianAreaDensity h U z := by
    by_cases hd : δ < 1
    · exact riemannianAreaDensity_metric_lower g h (by linarith : 0 < 1 - δ)
        (fun x v => by have hh := (abs_le.mp (hgh x v)).1; linarith) U z
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (riemannianAreaDensity_nonneg g U z)).trans
        (riemannianAreaDensity_nonneg h U z)
  rw [abs_le]
  constructor <;> linarith





theorem riemannianAreaDensity_metric_time_error
    (g : SmoothRiemannianMetric I M) {G : ℝ → SmoothRiemannianMetric I M}
    {T : Set ℝ} {m R K : ℝ} (hm : 0 < m) (hR : 0 < R) (hK : 0 ≤ K)
    (hlo : ∀ t ∈ T, ∀ (x : M) (v : TangentSpace I x), m * g.inner x v v ≤ (G t).inner x v v)
    (hhi : ∀ t ∈ T, ∀ (x : M) (v : TangentSpace I x), (G t).inner x v v ≤ R * g.inner x v v)
    (hLip : ∀ t ∈ T, ∀ s ∈ T, ∀ (x : M) (v : TangentSpace I x),
      |(G t).inner x v v - (G s).inner x v v| ≤ K * |t - s| * g.inner x v v)
    {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) (U : ℂ → M) (z : ℂ) :
    |riemannianAreaDensity (G t) U z - riemannianAreaDensity (G s) U z| ≤
      (K * R / m * riemannianAreaDensity g U z) * |t - s| := by
  have hδ : 0 ≤ K * |t - s| / m := div_nonneg (mul_nonneg hK (abs_nonneg _)) hm.le
  have hb := riemannianAreaDensity_metric_relative_error (G s) (G t) hδ
    (fun x v => (hLip t ht s hs x v).trans (by
      have he := mul_le_mul_of_nonneg_left (hlo s hs x v) hδ
      have hcancel : K * |t - s| / m * (m * g.inner x v v) =
          K * |t - s| * g.inner x v v := by field_simp
      rw [hcancel] at he
      exact he)) U z
  have harea := riemannianAreaDensity_metric_upper g (G s) hR (hhi s hs) U z
  exact hb.trans ((mul_le_mul_of_nonneg_left harea hδ).trans_eq (by ring))

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/MetricDensityError.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/FamilyQuadraticDerivative.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]



theorem contMDiffAt_metricFamilyQuadratic
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t : ℝ} (ht : D.regular ∈ 𝓝 t)
    (p : TangentBundle 𝓘(ℝ, E) M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M => (G q.1).inner q.2.proj q.2.2 q.2.2) (t, p) := by
  have hbase : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) 𝓘(ℝ, E) ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M => q.2.proj) (t, p) :=
    (contMDiffAt_proj (IB := 𝓘(ℝ, E)) (TangentSpace 𝓘(ℝ, E))).comp (t, p) contMDiffAt_snd
  have hV : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E)))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M => TotalSpace.mk' E q.2.proj q.2.2) (t, p) := by
    exact contMDiffAt_snd
  exact contMDiffAt_metricFamilySectionPairing hG contMDiffAt_fst hbase ht hV hV



theorem continuousAt_metricFamilyQuadratic_deriv
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t : ℝ} (ht : D.regular ∈ 𝓝 t)
    (p : TangentBundle 𝓘(ℝ, E) M) :
    ContinuousAt (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M =>
      deriv (fun r => (G r).inner q.2.proj q.2.2 q.2.2) q.1) (t, p) :=
  (contMDiffAt_deriv_fst (contMDiffAt_metricFamilyQuadratic hG ht p)).continuousAt

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/FamilyQuadraticDerivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/FamilyTimeBound.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]





theorem exists_metricFamily_quadratic_deriv_bound
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t₀ : ℝ} (ht₀ : D.regular ∈ 𝓝 t₀) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ Metric.ball t₀ r ⊆ D.regular ∧
      ∀ t ∈ Metric.ball t₀ r, ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
        ‖deriv (fun s => (G s).inner x v v) t‖ ≤ K * (G t₀).inner x v v := by
  obtain ⟨a, ha, haD⟩ := Metric.mem_nhds_iff.mp ht₀
  let H : ℝ × MetricUnitTangent (G t₀) → ℝ := fun q =>
    deriv (fun s => (G s).inner (MetricUnitTangent.base q.2)
      (MetricUnitTangent.vec q.2) (MetricUnitTangent.vec q.2)) q.1
  have hH : ContinuousOn H (Metric.ball t₀ a ×ˢ univ) := by
    intro q hq
    have hreg : D.regular ∈ 𝓝 q.1 :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds hq.1) haD
    have hmap : ContinuousAt (fun p : ℝ × MetricUnitTangent (G t₀) => (p.1, p.2.val)) q :=
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
    exact ((continuousAt_metricFamilyQuadratic_deriv hG hreg q.2.val).comp
      (f := fun p : ℝ × MetricUnitTangent (G t₀) => (p.1, p.2.val)) hmap).continuousWithinAt
  have hKc := (isCompact_closedBall t₀ (a / 2)).prod (metricUnit_compact (G t₀))
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn
    (hH.mono (Set.prod_mono (Metric.closedBall_subset_ball (by linarith : a / 2 < a)) Subset.rfl))
  refine ⟨a / 2, max C 0, by linarith, le_max_right _ _,
    (Metric.ball_subset_ball (by linarith : a / 2 ≤ a)).trans haD, ?_⟩
  intro t ht x v
  have hreg : D.regular ∈ 𝓝 t := mem_of_superset
    (Metric.isOpen_ball.mem_nhds ((Metric.ball_subset_ball (by linarith : a / 2 ≤ a)) ht)) haD
  by_cases hv : v = 0
  · subst v
    simp only [map_zero]
    simp
  let s := Real.sqrt ((G t₀).inner x v v)
  have hs : 0 < s := Real.sqrt_pos.mpr ((G t₀).pos x v hv)
  have hss : s * s = (G t₀).inner x v v := Real.mul_self_sqrt ((G t₀).pos x v hv).le
  have hunit : (G t₀).inner x (s⁻¹ • v) (s⁻¹ • v) = 1 := by
    rw [metric_smul2, ← hss]
    field_simp
  let u : MetricUnitTangent (G t₀) := ⟨TotalSpace.mk' E x (s⁻¹ • v), hunit⟩
  have hu : ‖H (t, u)‖ ≤ max C 0 :=
    (hC (t, u) ⟨Metric.ball_subset_closedBall ht, mem_univ _⟩).trans (le_max_left _ _)
  have he (τ : ℝ) : (G τ).inner x v v = (G t₀).inner x v v *
      (G τ).inner (MetricUnitTangent.base u) (MetricUnitTangent.vec u) (MetricUnitTangent.vec u) := by
    change (G τ).inner x v v = (G t₀).inner x v v * (G τ).inner x (s⁻¹ • v) (s⁻¹ • v)
    rw [metric_smul2, ← hss]
    field_simp
  have hd := (((hG.coeff x (s⁻¹ • v) (s⁻¹ • v)).contDiffAt hreg).differentiableAt (by simp))
  have he' : deriv (fun τ => (G τ).inner x v v) t = (G t₀).inner x v v * H (t, u) := by
    rw [show (fun τ => (G τ).inner x v v) = (fun τ => (G t₀).inner x v v *
      (G τ).inner x (s⁻¹ • v) (s⁻¹ • v)) from funext he]
    exact deriv_const_mul _ hd
  rw [he', norm_mul, Real.norm_eq_abs, abs_of_pos ((G t₀).pos x v hv)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hu ((G t₀).pos x v hv).le



theorem exists_metricFamily_quadratic_time_bounds
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t₀ : ℝ} (ht₀ : D.regular ∈ 𝓝 t₀) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ Metric.ball t₀ r ⊆ D.regular ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
        (1 / 2 : ℝ) * (G t₀).inner x v v ≤ (G t).inner x v v ∧
          (G t).inner x v v ≤ 2 * (G t₀).inner x v v) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ s ∈ Metric.ball t₀ r,
        ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
          |(G t).inner x v v - (G s).inner x v v| ≤ K * |t - s| * (G t₀).inner x v v) := by
  obtain ⟨r, K, hr, hK, hrD, hbound⟩ := exists_metricFamily_quadratic_deriv_bound hG ht₀
  have hlip (t : ℝ) (ht : t ∈ Metric.ball t₀ r) (s : ℝ) (hs : s ∈ Metric.ball t₀ r)
      (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
      |(G t).inner x v v - (G s).inner x v v| ≤ K * |t - s| * (G t₀).inner x v v := by
    have h := (convex_ball t₀ r).norm_image_sub_le_of_norm_deriv_le
      (fun τ hτ => (((hG.coeff x v v).contDiffAt
        (D.regular_isOpen.mem_nhds (hrD hτ))).differentiableAt (by simp)))
      (fun τ hτ => hbound τ hτ x v) hs ht
    simpa only [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using h
  let δ := min r (1 / (2 * (K + 1)))
  have hδ : 0 < δ := lt_min hr (by positivity)
  have hδr : Metric.ball t₀ δ ⊆ Metric.ball t₀ r := Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨δ, K, hδ, hK, hδr.trans hrD, ?_, fun t ht s hs x v => hlip t (hδr ht) s (hδr hs) x v⟩
  intro t ht x v
  have hgv : 0 ≤ (G t₀).inner x v v := by
    by_cases hv : v = 0
    · subst v; simp
    · exact ((G t₀).pos x v hv).le
  have hdist : |t - t₀| < δ := by simpa only [Metric.mem_ball, Real.dist_eq] using ht
  have hδbound : δ * (2 * (K + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 2 * (K + 1))).mp (min_le_right r (1 / (2 * (K + 1))))
  have hsmall : K * |t - t₀| ≤ 1 / 2 := by nlinarith [abs_nonneg (t - t₀)]
  have hb := (hlip t (hδr ht) t₀ (Metric.mem_ball_self hr) x v).trans
    (mul_le_mul_of_nonneg_right hsmall hgv)
  have h := abs_le.mp hb
  constructor <;> linarith

end DifferentialGeometry.Geometry

end

section

noncomputable section
open Set Function Bundle Manifold DifferentialGeometry Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ContDiff Bundle Manifold
namespace DifferentialGeometry.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

theorem exists_quadratic_derivWithin_bound_on_Icc
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b t₀ : ℝ} (hab : a < b)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M => (G q.1).inner q.2.proj q.2.2 q.2.2)
      (Icc a b ×ˢ univ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      ‖derivWithin (fun s => (G s).inner x v v) (Icc a b) t‖ ≤ K * (G t₀).inner x v v := by
  let H : ℝ × MetricUnitTangent (G t₀) → ℝ := fun q =>
    derivWithin (fun s => (G s).inner (MetricUnitTangent.base q.2)
      (MetricUnitTangent.vec q.2) (MetricUnitTangent.vec q.2)) (Icc a b) q.1
  have hder : ContinuousOn (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M =>
      derivWithin (fun s => (G s).inner q.2.proj q.2.2 q.2.2) (Icc a b) q.1)
      (Icc a b ×ˢ univ) :=
    (contMDiffOn_derivWithin_fst (I := (𝓘(ℝ, E).prod 𝓘(ℝ, E)))
      (M := TangentBundle 𝓘(ℝ, E) M) (uniqueDiffOn_Icc hab) hG).continuousOn
  have hmap : Continuous (fun p : ℝ × MetricUnitTangent (G t₀) => (p.1, p.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hH : ContinuousOn H (Icc a b ×ˢ univ) := by
    apply hder.comp hmap.continuousOn
    intro p hp
    exact ⟨hp.1, mem_univ _⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (metricUnit_compact (G t₀))).exists_bound_of_continuousOn hH
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht x v
  by_cases hv : v = 0
  · subst v
    simp only [map_zero]
    simp
  let s := Real.sqrt ((G t₀).inner x v v)
  have hs : 0 < s := Real.sqrt_pos.mpr ((G t₀).pos x v hv)
  have hss : s * s = (G t₀).inner x v v := Real.mul_self_sqrt ((G t₀).pos x v hv).le
  have hunit : (G t₀).inner x (s⁻¹ • v) (s⁻¹ • v) = 1 := by
    rw [metric_smul2, ← hss]
    field_simp
  let u : MetricUnitTangent (G t₀) := ⟨TotalSpace.mk' E x (s⁻¹ • v), hunit⟩
  have hu : ‖H (t, u)‖ ≤ max C 0 :=
    (hC (t, u) ⟨ht, mem_univ _⟩).trans (le_max_left _ _)
  have he (τ : ℝ) : (G τ).inner x v v = (G t₀).inner x v v *
      (G τ).inner (MetricUnitTangent.base u) (MetricUnitTangent.vec u) (MetricUnitTangent.vec u) := by
    change (G τ).inner x v v = (G t₀).inner x v v * (G τ).inner x (s⁻¹ • v) (s⁻¹ • v)
    rw [metric_smul2, ← hss]
    field_simp
  have hd : DifferentiableWithinAt ℝ (fun r => (G r).inner x (s⁻¹ • v) (s⁻¹ • v))
      (Icc a b) t := by
    have hc := (hG (t, TotalSpace.mk' E x (s⁻¹ • v)) ⟨ht, trivial⟩).comp
      (f := fun r : ℝ => (r, TotalSpace.mk' E x (s⁻¹ • v))) t
      (contMDiffWithinAt_id.prodMk contMDiffWithinAt_const)
      (fun r hr => ⟨hr, trivial⟩)
    exact hc.contDiffWithinAt.differentiableWithinAt (by simp)
  have he' : derivWithin (fun τ => (G τ).inner x v v) (Icc a b) t = (G t₀).inner x v v * H (t, u) := by
    rw [show (fun τ => (G τ).inner x v v) = (fun τ => (G t₀).inner x v v *
      (G τ).inner x (s⁻¹ • v) (s⁻¹ • v)) from funext he]
    exact derivWithin_const_mul _ hd
  rw [he', norm_mul, Real.norm_eq_abs, abs_of_pos ((G t₀).pos x v hv)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hu ((G t₀).pos x v hv).le

theorem exists_quadratic_time_bounds_on_Icc
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b t₀ : ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Icc a b)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M => (G q.1).inner q.2.proj q.2.2 q.2.2)
      (Icc a b ×ˢ univ)) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      (∀ t ∈ Icc a b ∩ Metric.ball t₀ r, ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
        (1 / 2 : ℝ) * (G t₀).inner x v v ≤ (G t).inner x v v ∧
          (G t).inner x v v ≤ 2 * (G t₀).inner x v v) ∧
      (∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
        |(G t).inner x v v - (G s).inner x v v| ≤ K * |t - s| * (G t₀).inner x v v) := by
  obtain ⟨K, hK, hbound⟩ := exists_quadratic_derivWithin_bound_on_Icc (t₀ := t₀) hab hG
  have hlip (t : ℝ) (ht : t ∈ Icc a b) (s : ℝ) (hs : s ∈ Icc a b)
      (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
      |(G t).inner x v v - (G s).inner x v v| ≤ K * |t - s| * (G t₀).inner x v v := by
    have hdiff : DifferentiableOn ℝ (fun r => (G r).inner x v v) (Icc a b) := by
      intro r hr
      have hc := (hG (r, TotalSpace.mk' E x v) ⟨hr, trivial⟩).comp
        (f := fun u : ℝ => (u, TotalSpace.mk' E x v)) r
        (contMDiffWithinAt_id.prodMk contMDiffWithinAt_const)
        (fun u hu => ⟨hu, trivial⟩)
      exact hc.contDiffWithinAt.differentiableWithinAt (by simp)
    have h := Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff
      (fun r hr => hbound r hr x v) (convex_Icc a b) hs ht
    simpa only [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using h
  let δ := 1 / (2 * (K + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, K, hδ, hK, ?_, hlip⟩
  intro t ht x v
  have hgv : 0 ≤ (G t₀).inner x v v := by
    by_cases hv : v = 0
    · subst v; simp
    · exact ((G t₀).pos x v hv).le
  have hdist : |t - t₀| < δ := by
    simpa only [Metric.mem_ball, Real.dist_eq] using ht.2
  have hδbound : δ * (2 * (K + 1)) = 1 := by
    dsimp [δ]
    field_simp
  have hsmall : K * |t - t₀| ≤ 1 / 2 := by nlinarith [abs_nonneg (t - t₀)]
  have hb := (hlip t ht.1 t₀ ht₀ x v).trans (mul_le_mul_of_nonneg_right hsmall hgv)
  have h := abs_le.mp hb
  constructor <;> linarith

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/FamilyTimeBound.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskMetricIntegral.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]





theorem hasDerivAt_integral_diskMapAreaDensity_metric
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t₀ : ℝ} (ht₀ : D.regular ∈ 𝓝 t₀)
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ z ∈ Metric.closedBall 0 1, DiskMapConformalAt (G t₀) U z) :
    IntegrableOn (diskMapMetricVariationDensity G t₀ U) (Metric.closedBall 0 1) ∧
      HasDerivAt (fun t => ∫ z in Metric.closedBall (0 : ℂ) 1, riemannianAreaDensity (G t) U z)
        (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity G t₀ U z) t₀ := by
  let B := Metric.closedBall (0 : ℂ) 1
  have hB : IsCompact B := isCompact_closedBall _ _
  have hJ (t : ℝ) : ContinuousOn (riemannianAreaDensity (G t) U) s :=
    continuousOn_riemannianAreaDensity (G t) hs (hU.of_le (by simp))
  have hJ0 : IntegrableOn (riemannianAreaDensity (G t₀) U) B :=
    ((hJ t₀).mono hDs).integrableOn_compact hB
  have hder : ContinuousOn (diskMapMetricVariationDensity G t₀ U) B :=
    (contDiffOn_diskMapMetricVariationDensity hG ht₀ hs hU).continuousOn.mono hDs
  obtain ⟨r, K, hr, hK, _, hbounds, hLip⟩ := exists_metricFamily_quadratic_time_bounds hG ht₀
  let bound : ℂ → ℝ := fun z => 4 * K * riemannianAreaDensity (G t₀) U z
  have hbound : IntegrableOn bound B := hJ0.const_mul (4 * K)
  have hloc : ∀ z : ℂ,
      LipschitzOnWith (Real.nnabs (bound z)) (fun t => riemannianAreaDensity (G t) U z) (Metric.ball t₀ r) := by
    intro z
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs'
    have h := riemannianAreaDensity_metric_time_error (G t₀)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2) hK
      (fun t ht x v => (hbounds t ht x v).1) (fun t ht x v => (hbounds t ht x v).2)
      hLip ht hs' U z
    have hn : 0 ≤ bound z := mul_nonneg (mul_nonneg (by norm_num) hK)
      (riemannianAreaDensity_nonneg (G t₀) U z)
    have hecoef : K * 2 / (1 / 2 : ℝ) = 4 * K := by ring
    rw [hecoef] at h
    change |riemannianAreaDensity (G t) U z - riemannianAreaDensity (G s) U z| ≤
      |bound z| * |t - s|
    rw [abs_of_nonneg hn]
    exact h
  exact hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume.restrict B)
    (F := fun t z => riemannianAreaDensity (G t) U z)
    (F' := diskMapMetricVariationDensity G t₀ U) (bound := bound)
    (Metric.ball_mem_nhds t₀ hr)
    (Eventually.of_forall (fun t => ((hJ t).mono hDs).aestronglyMeasurable hB.measurableSet))
    hJ0 (hder.aestronglyMeasurable hB.measurableSet)
    (Eventually.of_forall hloc) hbound
    ((ae_restrict_mem hB.measurableSet).mono
      (fun z hz => hasDerivAt_diskMapAreaDensity_metric hG ht₀ (hconf z hz)))



theorem SmoothDiskExtension.hasDerivAt_area_metric
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t₀ : ℝ} (ht₀ : D.regular ∈ 𝓝 t₀)
    (hconf : ∀ z ∈ Metric.closedBall 0 1, DiskMapConformalAt (G t₀) U z) :
    IntegrableOn (diskMapMetricVariationDensity G t₀ U) (Metric.closedBall 0 1) ∧
      HasDerivAt (fun t => riemannianDiskArea (G t) u)
        (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity G t₀ U z) t₀ := by
  obtain ⟨heq, s, hs, hDs, hU⟩ := hu
  have h := hasDerivAt_integral_diskMapAreaDensity_metric hG ht₀ hs hU hDs hconf
  refine ⟨h.1, ?_⟩
  have he : (fun t => riemannianDiskArea (G t) u) =
      (fun t => ∫ z in Metric.closedBall (0 : ℂ) 1, riemannianAreaDensity (G t) U z) := by
    funext t
    exact riemannianDiskArea_eq_of_extension (G t) u U heq
  rw [he]
  exact h.2

end DifferentialGeometry.Geometry

end

section

noncomputable section

open Set Bundle Manifold DifferentialGeometry MeasureTheory Filter
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

theorem hasDerivWithinAt_integral_diskMapAreaDensity_metric_on_Icc
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b t₀ : ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Icc a b)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M => (G q.1).inner q.2.proj q.2.2 q.2.2)
      (Icc a b ×ˢ univ))
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ z ∈ Metric.closedBall 0 1, DiskMapConformalAt (G t₀) U z) :
    IntegrableOn (diskMapMetricVariationWithinDensity G (Icc a b) t₀ U) (Metric.closedBall 0 1) ∧
      HasDerivWithinAt
        (fun t => ∫ z in Metric.closedBall (0 : ℂ) 1, riemannianAreaDensity (G t) U z)
        (∫ z in Metric.closedBall (0 : ℂ) 1,
          diskMapMetricVariationWithinDensity G (Icc a b) t₀ U z) (Icc a b) t₀ := by
  let B := Metric.closedBall (0 : ℂ) 1
  have hB : IsCompact B := isCompact_closedBall _ _
  have hJ (t : ℝ) : ContinuousOn (riemannianAreaDensity (G t) U) s :=
    continuousOn_riemannianAreaDensity (G t) hs (hU.of_le (by simp))
  have hJ0 : IntegrableOn (riemannianAreaDensity (G t₀) U) B :=
    ((hJ t₀).mono hDs).integrableOn_compact hB
  have hder : ContinuousOn (diskMapMetricVariationWithinDensity G (Icc a b) t₀ U) B :=
    (contDiffOn_diskMapMetricVariationWithinDensity hab ht₀ hG hs hU).continuousOn.mono hDs
  obtain ⟨r, K, hr, hK, hbounds, hLip⟩ := exists_quadratic_time_bounds_on_Icc hab ht₀ hG
  let bound : ℂ → ℝ := fun z => 4 * K * riemannianAreaDensity (G t₀) U z
  have hbound : IntegrableOn bound B := hJ0.const_mul (4 * K)
  have hloc : ∀ z : ℂ, LipschitzOnWith (Real.nnabs (bound z))
      (fun t => riemannianAreaDensity (G t) U z) (Icc a b ∩ Metric.ball t₀ r) := by
    intro z
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht u hu
    have h := riemannianAreaDensity_metric_time_error (G t₀)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2) hK
      (fun t ht x v => (hbounds t ht x v).1) (fun t ht x v => (hbounds t ht x v).2)
      (fun t ht u hu x v => hLip t ht.1 u hu.1 x v) ht hu U z
    have hn : 0 ≤ bound z := mul_nonneg (mul_nonneg (by norm_num) hK)
      (riemannianAreaDensity_nonneg (G t₀) U z)
    have hecoef : K * 2 / (1 / 2 : ℝ) = 4 * K := by ring
    rw [hecoef] at h
    change |riemannianAreaDensity (G t) U z - riemannianAreaDensity (G u) U z| ≤
      |bound z| * |t - u|
    rw [abs_of_nonneg hn]
    exact h
  exact Analysis.Calculus.hasDerivWithinAt_integral_of_dominated_loc_of_lip
    (μ := volume.restrict B) (F := fun t z => riemannianAreaDensity (G t) U z)
    (F' := diskMapMetricVariationWithinDensity G (Icc a b) t₀ U) (bound := bound)
    (uniqueDiffOn_Icc hab t₀ ht₀).accPt
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hr)))
    ⟨ht₀, Metric.mem_ball_self hr⟩
    (Eventually.of_forall (fun t => ((hJ t).mono hDs).aestronglyMeasurable hB.measurableSet))
    hJ0 (hder.aestronglyMeasurable hB.measurableSet)
    (Eventually.of_forall hloc) hbound
    ((ae_restrict_mem hB.measurableSet).mono
      (fun z hz => hasDerivWithinAt_diskMapAreaDensity_metric_on_Icc hab ht₀ hG (hconf z hz)))


theorem SmoothDiskExtension.hasDerivWithinAt_area_metric_on_Icc
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {a b t₀ : ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Icc a b)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × TangentBundle 𝓘(ℝ, E) M => (G q.1).inner q.2.proj q.2.2 q.2.2)
      (Icc a b ×ˢ univ))
    (hconf : ∀ z ∈ Metric.closedBall 0 1, DiskMapConformalAt (G t₀) U z) :
    IntegrableOn (diskMapMetricVariationWithinDensity G (Icc a b) t₀ U) (Metric.closedBall 0 1) ∧
      HasDerivWithinAt (fun t => riemannianDiskArea (G t) u)
        (∫ z in Metric.closedBall (0 : ℂ) 1,
          diskMapMetricVariationWithinDensity G (Icc a b) t₀ U z) (Icc a b) t₀ := by
  obtain ⟨heq, s, hs, hDs, hU⟩ := hu
  have h := hasDerivWithinAt_integral_diskMapAreaDensity_metric_on_Icc hab ht₀ hG hs hU hDs hconf
  refine ⟨h.1, ?_⟩
  have he : (fun t => riemannianDiskArea (G t) u) =
      (fun t => ∫ z in Metric.closedBall (0 : ℂ) 1, riemannianAreaDensity (G t) U z) := by
    funext t
    exact riemannianDiskArea_eq_of_extension (G t) u U heq
  rw [he]
  exact h.2

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskMetricIntegral.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/Pullback.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M]



theorem riemannianAreaDensity_pullback
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) {U : ℂ → M} {z : ℂ}
    (hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) :
    riemannianAreaDensity (Diffeomorph.pullbackMetric g Φ) U z =
      riemannianAreaDensity g (Φ ∘ U) z := by
  have hd := mfderiv_comp z (Φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hU
  simp only [riemannianAreaDensity, tangentTwoJacobian, Diffeomorph.pullbackMetric_inner,
    hd]
  rfl



theorem SmoothDiskExtension.area_pullback
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    riemannianDiskArea (Diffeomorph.pullbackMetric g Φ) u =
      riemannianDiskArea g ((⟨Φ, Φ.contMDiff.continuous⟩ : C(M, M)).comp u) := by
  obtain ⟨heq, s, hs, hDs, hU⟩ := hu
  rw [riemannianDiskArea_eq_of_extension (Diffeomorph.pullbackMetric g Φ) u U heq,
    riemannianDiskArea_eq_of_extension g ((⟨Φ, Φ.contMDiff.continuous⟩ : C(M, M)).comp u) (Φ ∘ U)
      (fun z => congrArg Φ (heq z))]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro z hz
  exact riemannianAreaDensity_pullback g Φ
    (((hU z (hDs hz)).contMDiffAt (hs.mem_nhds (hDs hz))).mdifferentiableAt (by simp))

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/Pullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskIsotopyIntegral.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]





theorem SmoothDiskExtension.hasDerivAt_area_isotopy
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t₀ : ℝ} (ht₀ : D.regular ∈ 𝓝 t₀)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ}
    (hT : IsOpen T) (hT₀ : t₀ ∈ T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    (hΦ₀ : Φ t₀ = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    (hconf : ∀ z ∈ Metric.closedBall 0 1, DiskMapConformalAt (G t₀) U z) :
    let H := fun t => Diffeomorph.pullbackMetric (G t) (Φ t)
    IntegrableOn (diskMapMetricVariationDensity H t₀ U) (Metric.closedBall 0 1) ∧
      HasDerivAt (fun t => riemannianDiskArea (G t)
        ((⟨Φ t, (Φ t).contMDiff.continuous⟩ : C(M, M)).comp u))
        (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity H t₀ U z) t₀ := by
  let H := fun t => Diffeomorph.pullbackMetric (G t) (Φ t)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hT.mem_nhds hT₀) ht₀)
  have hi : t₀ ∈ Ioo (t₀ - r) (t₀ + r) := ⟨by linarith, by linarith⟩
  let D' := RealTimeInterval.openInterval (t₀ - r) (t₀ + r) t₀ hi
  have hsub : D'.carrier ⊆ T ∩ D.regular := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    change t₀ - r < t ∧ t < t₀ + r at ht
    constructor <;> linarith [ht.1, ht.2]
  have hH : MetricFamilySmoothOn D' H :=
    metricFamilySmoothOn_parameterPullback hG hT hΦ D' rfl hsub
  have hH₀ : H t₀ = G t₀ := by
    simp only [H, hΦ₀, Diffeomorph.pullbackMetric_refl]
  have hc : ∀ z ∈ Metric.closedBall 0 1, DiskMapConformalAt (H t₀) U z := by
    rwa [hH₀]
  have h := hu.hasDerivAt_area_metric hH (isOpen_Ioo.mem_nhds hi) hc
  refine ⟨h.1, ?_⟩
  have he : (fun t => riemannianDiskArea (H t) u) =
      (fun t => riemannianDiskArea (G t)
        ((⟨Φ t, (Φ t).contMDiff.continuous⟩ : C(M, M)).comp u)) := by
    funext t
    exact hu.area_pullback (G t) (Φ t)
  rw [he] at h
  exact h.2

end DifferentialGeometry.Geometry

end

section

noncomputable section

open Set Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

theorem SmoothDiskExtension.hasDerivWithinAt_area_isotopy_on_Icc
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {a b t₀ : ℝ} (hab : a < b)
    (ht₀ : t₀ ∈ Icc a b) (hreg : Icc a b ⊆ D.regular)
    {Phi : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hPhi : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Phi p.1 p.2) (Icc a b ×ˢ univ))
    (hid : Phi t₀ = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    (hconf : ∀ z ∈ Metric.closedBall 0 1, DiskMapConformalAt (G t₀) U z) :
    let H := fun t => Diffeomorph.pullbackMetric (G t) (Phi t)
    IntegrableOn (diskMapMetricVariationWithinDensity H (Icc a b) t₀ U)
        (Metric.closedBall 0 1) ∧
      HasDerivWithinAt (fun t => riemannianDiskArea (G t)
        ((⟨Phi t, (Phi t).contMDiff.continuous⟩ : C(M, M)).comp u))
        (∫ z in Metric.closedBall (0 : ℂ) 1,
          diskMapMetricVariationWithinDensity H (Icc a b) t₀ U z) (Icc a b) t₀ := by
  let H := fun t => Diffeomorph.pullbackMetric (G t) (Phi t)
  have hquad := contMDiffOn_parameterPullbackQuadratic_of_uniqueDiffOn hG
    (uniqueDiffOn_Icc hab) hreg hPhi
  have hH₀ : H t₀ = G t₀ := by
    simp only [H, hid, Diffeomorph.pullbackMetric_refl]
  have hc : ∀ z ∈ Metric.closedBall 0 1, DiskMapConformalAt (H t₀) U z := by
    rwa [hH₀]
  have h := hu.hasDerivWithinAt_area_metric_on_Icc hab ht₀ hquad hc
  refine ⟨h.1, ?_⟩
  have he : (fun t => riemannianDiskArea (H t) u) =
      (fun t => riemannianDiskArea (G t)
        ((⟨Phi t, (Phi t).contMDiff.continuous⟩ : C(M, M)).comp u)) := by
    funext t
    exact hu.area_pullback (G t) (Phi t)
  rw [he] at h
  exact h.2

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskIsotopyIntegral.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskDivergence.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Analysis
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]



def diskMapSectionDivergence (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (W : ∀ z, TangentSpace 𝓘(ℝ, E) (U z)) (z : ℂ) : ℝ :=
  g.inner (U z) (sourceSectionCovariantDerivative g U W z 1) (diskMapPartial U z 1) +
    g.inner (U z) (sourceSectionCovariantDerivative g U W z Complex.I) (diskMapPartial U z Complex.I)




theorem complexDivergence_diskMapSectionPairing
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    {W : ∀ z, TangentSpace 𝓘(ℝ, E) (U z)}
    (hW : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun z => TotalSpace.mk' E (U z) (W z)) s)
    {z : ℂ} (hz : z ∈ s) :
    complexDivergence (fun q => g.inner (U q) (W q) (diskMapPartial U q 1))
      (fun q => g.inner (U q) (W q) (diskMapPartial U q Complex.I)) z =
      diskMapSectionDivergence g U W z + g.inner (U z) (W z) (diskMapTension g U z) := by
  unfold complexDivergence
  erw [fderiv_sourceSectionPairing g hs hU hW (contMDiffOn_source_partial hs hU (by simp) 1) hz,
    fderiv_sourceSectionPairing g hs hU hW (contMDiffOn_source_partial hs hU (by simp) Complex.I) hz]
  unfold diskMapSectionDivergence diskMapTension
  rw [map_add]
  simp only [diskMapCovariantPartial, sourceSectionCovariantDerivative, diskMapPartial]
  exact add_add_add_comm _ _ _ _



theorem diskMapSectionDivergence_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M}
    (W : ∀ z, TangentSpace 𝓘(ℝ, E) (U z)) {z : ℂ}
    (hconf : DiskMapConformalAt g U z) (ha : diskMapConformalCoefficient g U z = 0) :
    diskMapSectionDivergence g U W z = 0 := by
  have hd := hconf.coefficient_eq_zero_iff.mp ha
  unfold diskMapSectionDivergence diskMapPartial
  rw [hd]
  change g.inner (U z) _ (0 : TangentSpace 𝓘(ℝ, E) (U z)) + g.inner (U z) _ 0 = 0
  rw [map_zero, map_zero, add_zero]



theorem integrableOn_diskMapSectionDivergence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hharm : ∀ z ∈ Metric.ball 0 1, diskMapTension g U z = 0)
    {W : ∀ z, TangentSpace 𝓘(ℝ, E) (U z)}
    (hW : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun z => TotalSpace.mk' E (U z) (W z)) s) :
    IntegrableOn (diskMapSectionDivergence g U W) (Metric.closedBall 0 1) := by
  have hF := contDiffOn_sourceSectionPairing g hU hW (contMDiffOn_source_partial hs hU (by simp) 1)
  have hG := contDiffOn_sourceSectionPairing g hU hW (contMDiffOn_source_partial hs hU (by simp) Complex.I)
  apply (((contDiffOn_complexDivergence hs hF hG).continuousOn.mono hDs).integrableOn_compact
    (isCompact_closedBall (0 : ℂ) 1)).congr
  filter_upwards [ae_disk_interior] with z hz
  erw [complexDivergence_diskMapSectionPairing g hs hU hW
    (hDs (Metric.ball_subset_closedBall hz)), hharm z hz, map_zero, add_zero]




theorem integral_diskMapSectionDivergence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ z ∈ Metric.closedBall 0 1, DiskMapConformalAt g U z)
    (hharm : ∀ z ∈ Metric.ball 0 1, diskMapTension g U z = 0)
    {W : ∀ z, TangentSpace 𝓘(ℝ, E) (U z)}
    (hW : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun z => TotalSpace.mk' E (U z) (W z)) s) :
    (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapSectionDivergence g U W z) =
      -(∫ θ in -Real.pi..Real.pi,
        g.inner (U (circleMap 0 1 θ)) (W (circleMap 0 1 θ))
          (diskMapInwardConormal g U (circleMap 0 1 θ)) *
            Real.sqrt (diskMapConformalCoefficient g U (circleMap 0 1 θ))) := by
  let F : ℂ → ℝ := fun q => g.inner (U q) (W q) (diskMapPartial U q 1)
  let G : ℂ → ℝ := fun q => g.inner (U q) (W q) (diskMapPartial U q Complex.I)
  have hF := contDiffOn_sourceSectionPairing g hU hW (contMDiffOn_source_partial hs hU (by simp) 1)
  have hG := contDiffOn_sourceSectionPairing g hU hW (contMDiffOn_source_partial hs hU (by simp) Complex.I)
  have hgreen := integral_complexDivergence_closedBall_of_open hs hF hG (by norm_num : (0 : ℝ) < 1) hDs
  have hdiv : diskMapSectionDivergence g U W =ᵐ[volume.restrict (Metric.closedBall 0 1)]
      complexDivergence F G := by
    filter_upwards [ae_disk_interior] with z hz
    rw [complexDivergence_diskMapSectionPairing g hs hU hW
      (hDs (Metric.ball_subset_closedBall hz)), hharm z hz, map_zero, add_zero]
  rw [integral_congr_ae hdiv]
  erw [hgreen]
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro θ _
  have hz : circleMap 0 1 θ ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right]
  have hcircle : Complex.polarCoord.symm (1, θ) = circleMap 0 1 θ := by
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  have hv : circleMap 0 1 θ = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
    simp [circleMap, Complex.exp_mul_I, Complex.real_smul]
  dsimp only
  rw [hcircle, (hconf _ hz).inwardConormal_flux, neg_neg]
  change 1 * (g.inner (U (circleMap 0 1 θ)) (W (circleMap 0 1 θ))
      (diskMapPartial U (circleMap 0 1 θ) 1) * Real.cos θ +
    g.inner (U (circleMap 0 1 θ)) (W (circleMap 0 1 θ))
      (diskMapPartial U (circleMap 0 1 θ) Complex.I) * Real.sin θ) =
    g.inner (U (circleMap 0 1 θ)) (W (circleMap 0 1 θ))
      (diskMapPartial U (circleMap 0 1 θ) (circleMap 0 1 θ))
  have hpartial : diskMapPartial (E := E) U (circleMap 0 1 θ) (circleMap 0 1 θ) =
      Real.cos θ • diskMapPartial U (circleMap 0 1 θ) 1 +
      Real.sin θ • diskMapPartial U (circleMap 0 1 θ) Complex.I := by
    calc
      _ = diskMapPartial U (circleMap 0 1 θ) (Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I) :=
        congrArg (diskMapPartial (E := E) U (circleMap 0 1 θ)) hv
      _ = _ := by
        unfold diskMapPartial
        erw [map_add, map_smul, map_smul]
  rw [hpartial]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
theorem continuous_diskMapSectionInwardFlux
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.sphere 0 1 ⊆ s)
    (hconf : ∀ z ∈ Metric.sphere 0 1, DiskMapConformalAt g U z)
    {W : ∀ z, TangentSpace 𝓘(ℝ, E) (U z)}
    (hW : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun z => TotalSpace.mk' E (U z) (W z)) s) :
    Continuous (fun θ : ℝ => g.inner (U (circleMap 0 1 θ)) (W (circleMap 0 1 θ))
      (diskMapInwardConormal g U (circleMap 0 1 θ)) *
        Real.sqrt (diskMapConformalCoefficient g U (circleMap 0 1 θ))) := by
  have hR : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun z => TotalSpace.mk' E (U z) (diskMapPartial U z z)) s :=
    (contMDiffOn_source_tangentMap hs hU (m := ∞) (by simp)).comp
      (contMDiff_id.prodMk contMDiff_id).contMDiffOn (fun z hz => ⟨hz, mem_univ z⟩)
  have hcircle (θ : ℝ) : circleMap 0 1 θ ∈ Metric.sphere (0 : ℂ) 1 := by
    simp
  have hp := (contDiffOn_sourceSectionPairing g hU hW hR).continuousOn
  have hc := (hp.comp_continuous (continuous_circleMap 0 1) (fun θ => hDs (hcircle θ))).neg
  apply hc.congr
  intro θ
  exact ((hconf _ (hcircle θ)).inwardConormal_flux _).symm

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskDivergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskIsotopyDensity.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem contMDiffOn_isotopyDisk
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ}
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    {U : ℂ → M} {s : Set ℂ} (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) ∞
      (fun p : ℝ × ℂ => Φ p.1 (U p.2)) (T ×ˢ s) := by
  have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × ℂ => (p.1, U p.2)) (T ×ˢ s) :=
    contMDiffOn_fst.prodMk (hU.comp contMDiffOn_snd (fun _ hp => hp.2))
  have h := hΦ.comp hmap (fun p hp => ⟨hp.1, mem_univ _⟩)
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem isotopyDisk_time_partial
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {U : ℂ → M}
    {t : ℝ} {z : ℂ}
    (hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E)
      (fun p : ℝ × ℂ => Φ p.1 (U p.2)) (t, z)) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) (fun p : ℝ × ℂ => Φ p.1 (U p.2)) (t, z) (1, 0) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U z)) t 1 := by
  have hAp : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E)
      (fun p : ℝ × ℂ => Φ p.1 (U p.2)) (t, z) := by
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have h := mfderiv_parameter_time hAp 1
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.symm

omit [FiniteDimensional ℝ E] in
theorem contMDiffOn_isotopyDiskVelocity
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ}
    (hT : IsOpen T) {t : ℝ} (ht : t ∈ T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    (hΦt : Φ t = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q => TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) (U q)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) t 1)) s := by
  have hA := contMDiffOn_isotopyDisk hΦ hU
  have hopen := hT.prod hs
  have hp := contMDiffOn_source_partial hopen hA (m := ∞) (by simp) (1, 0)
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (fun q : ℂ => (t, q)) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  apply (hp.comp hc.contMDiffOn (fun q hq => ⟨ht, hq⟩)).congr
  intro q hq
  have htime := isotopyDisk_time_partial
    (((hA _ ⟨ht, hq⟩).contMDiffAt (hopen.mem_nhds ⟨ht, hq⟩)).mdifferentiableAt (by simp))
  dsimp only [Function.comp_apply]
  rw [htime]
  have heq : Φ t (U q) = U q := by rw [hΦt]; rfl
  rw [heq]

variable [T2Space M]

private theorem deriv_isotopyPartialPairing
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t : ℝ} (ht : D.regular ∈ 𝓝 t)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ}
    (hT : IsOpen T) (hTt : t ∈ T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    (hΦt : Φ t = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) {z : ℂ} (hz : z ∈ s) (v : ℂ) :
    let W := fun q => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) t 1
    deriv (fun r => (Diffeomorph.pullbackMetric (G r) (Φ r)).inner (U z)
      (diskMapPartial U z v) (diskMapPartial U z v)) t =
      deriv (fun r => (G r).inner (U z) (diskMapPartial U z v) (diskMapPartial U z v)) t +
        2 * (G t).inner (U z) (sourceSectionCovariantDerivative (G t) U W z v)
          (diskMapPartial U z v) := by
  let A : ℝ × ℂ → M := fun p => Φ p.1 (U p.2)
  let V := fun p => mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) A p (0, v)
  let W := fun q => mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) A (t, q) (1, 0)
  have hA := contMDiffOn_isotopyDisk hΦ hU
  have hopen := hT.prod hs
  have hAz (r : ℝ) (hr : r ∈ T) : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) A (r, z) :=
    ((hA _ ⟨hr, hz⟩).contMDiffAt (hopen.mem_nhds ⟨hr, hz⟩)).mdifferentiableAt (by simp)
  have hUz := ((hU z hz).contMDiffAt (hs.mem_nhds hz)).mdifferentiableAt (by simp)
  have hV (r : ℝ) (hr : r ∈ T) : V (r, z) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ r) (U z) (diskMapPartial U z v) := by
    have hAp : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) A (r, z) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hAz r hr
    have hh := mfderiv_parameter_slice hAp v
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    have hcomp := mfderiv_comp z ((Φ r).contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hUz
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q => A (r, q)) z = _ at hcomp
    rw [hcomp] at hh
    exact hh.symm
  have hpair : (fun r => (Diffeomorph.pullbackMetric (G r) (Φ r)).inner (U z)
      (diskMapPartial U z v) (diskMapPartial U z v)) =ᶠ[𝓝 t]
      (fun r => (G r).inner (A (r, z)) (V (r, z)) (V (r, z))) := by
    filter_upwards [hT.mem_nhds hTt] with r hr
    rw [Diffeomorph.pullbackMetric_inner, hV r hr]
  have hVt : V (t, z) = diskMapPartial U z v := by
    have hfun : (Φ t : M → M) = id := by
      rw [hΦt]
      rfl
    have hv := hV t hTt
    rw [hfun, mfderiv_id] at hv
    exact hv
  have hAt : (fun q => A (t, q)) = U := by
    funext q
    simp [A, hΦt]
  have hW : ∀ᶠ q in 𝓝 z, W q =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) t 1 := by
    filter_upwards [hs.mem_nhds hz] with q hq
    exact isotopyDisk_time_partial
      (((hA _ ⟨hTt, hq⟩).contMDiffAt (hopen.mem_nhds ⟨hTt, hq⟩)).mdifferentiableAt (by simp))
  have hd := (hasDerivAt_parameterMetricPartial hG ht hopen hA ⟨hTt, hz⟩ v).deriv
  change deriv (fun r => (G r).inner (A (r, z)) (V (r, z)) (V (r, z))) t = _ at hd
  rw [hpair.deriv_eq, hd]
  dsimp only
  change deriv (fun r => (G r).inner (A (t, z)) (V (t, z)) (V (t, z))) t +
      2 * (G t).inner (A (t, z))
        (sourceSectionCovariantDerivative (G t) (fun q => A (t, q)) W z v) (V (t, z)) = _
  rw [hVt, hAt]
  rw [sourceSectionCovariantDerivative_congr (G t) U hW v]
  rw [congrFun hAt z]




theorem diskMapMetricVariationDensity_pullback
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t : ℝ} (ht : D.regular ∈ 𝓝 t)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ}
    (hT : IsOpen T) (hTt : t ∈ T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    (hΦt : Φ t = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) {z : ℂ} (hz : z ∈ s) :
    diskMapMetricVariationDensity (fun r => Diffeomorph.pullbackMetric (G r) (Φ r)) t U z =
      diskMapMetricVariationDensity G t U z + diskMapSectionDivergence (G t) U
        (fun q => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) t 1) z := by
  unfold diskMapMetricVariationDensity diskMapSectionDivergence
  rw [deriv_isotopyPartialPairing hG ht hT hTt hΦ hΦt hs hU hz 1,
    deriv_isotopyPartialPairing hG ht hT hTt hΦ hΦt hs hU hz Complex.I]
  ring

end DifferentialGeometry.Geometry

end

section

noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Bundle Manifold
namespace DifferentialGeometry.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
theorem contMDiffOn_isotopyDiskVelocityWithin
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ}
    (hT : UniqueDiffOn ℝ T) {t : ℝ} (ht : t ∈ T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    (hΦt : Φ t = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    {U : ℂ → M} {s : Set ℂ}
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q => TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) (U q)
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) T t 1)) s := by
  have hp := ContMDiffOn.time_mfderivWithin (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
    (γ := fun r x => Φ r x) hΦ hT (m := ∞) (n := ∞) (by simp)
  have hc : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℂ => (t, U q)) s := contMDiffOn_const.prodMk hU
  apply (hp.comp hc (fun q _ => ⟨ht, mem_univ (U q)⟩)).congr
  intro q hq
  dsimp only [Function.comp_apply]
  have heq : Φ t (U q) = U q := by rw [hΦt]; rfl
  rw [heq]
  rfl
end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Function Bundle Manifold Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem contMDiffOn_isotopyDisk_local
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ}
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    {U : ℂ → M} {s : Set ℂ} (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) ∞
      (fun p : ℝ × ℂ => Φ p.1 (U p.2)) (T ×ˢ s) := by
  have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × ℂ => (p.1, U p.2)) (T ×ˢ s) :=
    contMDiffOn_fst.prodMk (hU.comp contMDiffOn_snd (fun _ hp => hp.2))
  have h := hΦ.comp hmap (fun p hp => ⟨hp.1, mem_univ _⟩)
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivWithinAt_isotopyPartialPairing_of_chart
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ}
    (hT : UniqueDiffOn ℝ T) (hTacc : T ⊆ closure (interior T)) {t : ℝ} (ht : t ∈ T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    (hΦt : Φ t = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) {z : ℂ} (hz : z ∈ s)
    (hchart : ∀ r ∈ T, ∀ q ∈ s, Φ r (U q) ∈ (chartAt E (U z)).source) (v : ℂ) :
    let V := fun r => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q => Φ r (U q)) z v
    let W : ∀ q, TangentSpace 𝓘(ℝ, E) (U q) := fun q => mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) T t 1
    HasDerivWithinAt (fun r => g.inner (Φ r (U z)) (V r) (V r))
      (2 * g.inner (U z) (sourceSectionCovariantDerivative g U W z v)
        (diskMapPartial U z v)) T t := by
  let A : ℝ × ℂ → M := fun p => Φ p.1 (U p.2)
  let F : ℝ → ℂ → E := fun r q => extChartAt 𝓘(ℝ, E) (U z) (A (r, q))
  let γ : ℝ → M := fun r => A (r, z)
  let V := fun r => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q => A (r, q)) z v
  let W : ∀ q, TangentSpace 𝓘(ℝ, E) (U q) := fun q => mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => A (r, q)) T t 1
  have hA := contMDiffOn_isotopyDisk_local hΦ hU
  have hAt : ∀ q, A (t, q) = U q := by intro q; simp [A, hΦt]
  have hγt : γ t = U z := hAt z
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) (T ×ˢ s) := by
    intro p hp
    exact ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (hchart p.1 hp.1 p.2 hp.2)).comp_contMDiffWithinAt
      p (hA p hp)).contDiffWithinAt
  have hγ : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ T t := by
    exact (hA (t, z) ⟨ht, hz⟩).comp (f := fun r : ℝ => (r, z)) t
      ((contDiffWithinAt_id.prodMk contDiffWithinAt_const).contMDiffWithinAt)
      (fun r hr => ⟨hr, hz⟩)
  have hW : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun q => TotalSpace.mk' E (U q) (W q)) s :=
    contMDiffOn_isotopyDiskVelocityWithin hT ht hΦ hΦt hU
  have hRepV : ∀ r ∈ T, chartRepAt γ V t r = fderiv ℝ (F r) z v := by
    intro r hr
    have hAr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q => A (r, q)) s := by
      exact hA.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
        (fun q hq => ⟨hr, hq⟩)
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (γ t)).continuousLinearMapAt ℝ (γ r) (V r) = _
    rw [hγt]
    exact congrArg (fun L => L v) (chartCoord_source_mfderiv
      (((hAr z hz).contMDiffAt (hs.mem_nhds hz)).mdifferentiableAt (by simp)) (U z)
      (hchart r hr z hz))
  let R : ℂ → E := fun q => (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (U z)).continuousLinearMapAt ℝ
    (U q) (W q)
  have hRepW : ∀ q ∈ s, R q = derivWithin (fun r => F r q) T t := by
    intro q hq
    have hAq : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun r => A (r, q)) T t := by
      exact (hA (t, q) ⟨ht, hq⟩).comp (f := fun r : ℝ => (r, q)) t
        ((contDiffWithinAt_id.prodMk contDiffWithinAt_const).contMDiffWithinAt)
        (fun r hr => ⟨hr, hq⟩)
    have hh := TangentBundle.chartCoord_source_mfderivWithin (hT t ht)
      (hAq.mdifferentiableWithinAt (by simp)) (U z) (hchart t ht q hq)
    have he := congrArg (fun L => L (1 : ℝ)) hh
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (U z)).continuousLinearMapAt ℝ
      (A (t, q)) (W q) = derivWithin (fun r => F r q) T t at he
    rw [hAt] at he
    exact he
  have hvdiff : DifferentiableWithinAt ℝ (fun r => fderiv ℝ (F r) z v) T t := by
    have hh := spatialFDeriv_contDiffOn hT hs hF
    have hc := (hh (t, z) ⟨ht, hz⟩).comp (f := fun r : ℝ => (r, z)) t
      (contDiffWithinAt_id.prodMk contDiffWithinAt_const) (fun r hr => ⟨hr, hz⟩)
    exact (hc.clm_apply contDiffWithinAt_const).differentiableWithinAt (by simp)
  have hmixed : derivWithin (fun r => fderiv ℝ (F r) z v) T t = fderiv ℝ R z v := by
    have he := fderiv_derivWithin_time_comm hT hTacc hs ht hz hF
    have hdiff : DifferentiableWithinAt ℝ (fun r => fderiv ℝ (F r) z) T t := by
      have hh := spatialFDeriv_contDiffOn hT hs hF
      exact ((hh (t, z) ⟨ht, hz⟩).comp (f := fun r : ℝ => (r, z)) t
        (contDiffWithinAt_id.prodMk contDiffWithinAt_const) (fun r hr => ⟨hr, hz⟩)).differentiableWithinAt (by simp)
    rw [hdiff.hasDerivWithinAt.clm_apply (hasDerivWithinAt_const t T v) |>.derivWithin (hT t ht)]
    rw [← he, (eventuallyEq_of_mem (hs.mem_nhds hz) hRepW).fderiv_eq]
    simp
  have hv : HasDerivWithinAt (chartRepAt γ V t) (fderiv ℝ R z v) T t := by
    rw [← hmixed]
    exact hvdiff.hasDerivWithinAt.congr_of_eventuallyEq
      (eventuallyEq_of_mem self_mem_nhdsWithin hRepV) (hRepV t ht)
  have hu : HasDerivWithinAt (chartCurve (I := 𝓘(ℝ, E)) (γ t) γ) (R z) T t := by
    have hc : ContDiffWithinAt ℝ ∞ (fun r => F r z) T t :=
      (hF (t, z) ⟨ht, hz⟩).comp (f := fun r : ℝ => (r, z)) t
        (contDiffWithinAt_id.prodMk contDiffWithinAt_const) (fun r hr => ⟨hr, hz⟩)
    rw [hRepW z hz]
    have hd := (hc.differentiableWithinAt (by simp)).hasDerivWithinAt
    rw [hγt]
    change HasDerivWithinAt (fun r => extChartAt 𝓘(ℝ, E) (U z) (A (r,z))) _ T t
    exact hd
  have hi := hasDerivWithinAt_inner_of_chart_derivatives g γ V V hγ.continuousWithinAt hu hv hv
  have hcov := sourceSectionCovariantDerivative_chart g hs hU hW hz v
  have hVt : V t = diskMapPartial U z v := by
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q => A (t, q)) z v : E) = diskMapPartial U z v
    rw [show (fun q => A (t, q)) = U from funext hAt]
    rfl
  have hrepVt : chartRepAt γ V t t = fderiv ℝ ((extChartAt 𝓘(ℝ, E) (U z)) ∘ U) z v := by
    rw [hRepV t ht]
    congr 2
    funext q
    simp [F, hAt]
  have hcorr : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (γ t)).symmL ℝ (γ t)
      (fderiv ℝ R z v + chartChristoffelContraction g (γ t) (R z)
        (chartRepAt γ V t t) (chartCurve (I := 𝓘(ℝ, E)) (γ t) γ t)) =
      sourceSectionCovariantDerivative g U W z v := by
    rw [hγt, hrepVt, chartChristoffelContraction_symm]
    have hcov' := congrArg ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) (U z)).symmL ℝ (U z)) hcov
    rw [(trivializationAt E (TangentSpace 𝓘(ℝ, E)) (U z)).symmL_continuousLinearMapAt
      (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) (U z))] at hcov'
    simpa only [chartCurve_def, hγt, Function.comp_apply] using hcov'.symm
  dsimp only at hi
  rw [hcorr, hγt, hVt] at hi
  rw [g.symm (U z) (diskMapPartial U z v)] at hi
  convert hi using 1
  ring

set_option backward.isDefEq.respectTransparency false in
theorem hasDerivWithinAt_isotopyPartialPairing
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {a b t : ℝ} (ht : t ∈ Ico a b)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (Icc a b ×ˢ univ))
    (hΦt : Φ t = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) {z : ℂ} (hz : z ∈ s) (v : ℂ) :
    let V := fun r => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q => Φ r (U q)) z v
    let W := fun q => mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) (Icc a b) t 1
    HasDerivWithinAt (fun r => g.inner (Φ r (U z)) (V r) (V r))
      (2 * g.inner (U z) (sourceSectionCovariantDerivative g U W z v)
        (diskMapPartial U z v)) (Icc a b) t := by
  have htcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  have hA := contMDiffOn_isotopyDisk_local hΦ hU
  have hchart : (chartAt E (U z)).source ∈ 𝓝 (Φ t (U z)) := by
    rw [hΦt]
    exact (chartAt E (U z)).open_source.mem_nhds (mem_chart_source E (U z))
  obtain ⟨c, d, hcd, ht', hneigh, hsub, S, hS, hzS, hSs, hmaps⟩ :=
    (hA (t, z) ⟨htcc, hz⟩).continuousWithinAt.exists_mapsTo_Icc_prod_open ht hs hz hchart
  have hacc : Icc c d ⊆ closure (interior (Icc c d)) := by
    rw [interior_Icc, closure_Ioo hcd.ne]
  have hΦ' := hΦ.mono (prod_mono hsub (Subset.refl univ))
  have hres := hasDerivWithinAt_isotopyPartialPairing_of_chart g (uniqueDiffOn_Icc hcd) hacc
    ht' hΦ' hΦt hS (hU.mono hSs) hzS (fun (r : ℝ) (hr : r ∈ Icc c d) (q : ℂ) (hq : q ∈ S) => hmaps (show (r,q) ∈ Icc c d ×ˢ S from ⟨hr,hq⟩)) v
  have heq : (fun q => mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) (Icc c d) t 1) =
      (fun q => mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) (Icc a b) t 1) := by
    funext q
    have hq : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun r => Φ r (U q)) (Icc a b) t :=
      (hΦ (t, U q) ⟨htcc, mem_univ _⟩).comp (f := fun r => (r, U q)) t
        (contMDiffWithinAt_id.prodMk contMDiffWithinAt_const) (fun r hr => ⟨hr, mem_univ _⟩)
    exact congrArg (fun L => L 1) ((hq.mdifferentiableWithinAt (by simp)).mfderivWithin_mono
      ((uniqueDiffOn_Icc hcd t ht').uniqueMDiffWithinAt) hsub)
  dsimp only at hres ⊢
  rw [heq] at hres
  exact hres.mono_of_mem_nhdsWithin hneigh

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Function Bundle Manifold Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

set_option backward.isDefEq.respectTransparency false in
theorem derivWithin_isotopyPartialPairing
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t : ℝ} (ht : D.regular ∈ 𝓝 t)
    {a b : ℝ} (hab : a < b) (hIco : t ∈ Ico a b)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (Icc a b ×ˢ univ))
    (hΦt : Φ t = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) {z : ℂ} (hz : z ∈ s) (v : ℂ) :
    derivWithin (fun r => (Diffeomorph.pullbackMetric (G r) (Φ r)).inner (U z)
      (diskMapPartial U z v) (diskMapPartial U z v)) (Icc a b) t =
      deriv (fun r => (G r).inner (U z) (diskMapPartial U z v) (diskMapPartial U z v)) t +
        2 * (G t).inner (U z)
          (sourceSectionCovariantDerivative (G t) U
            (fun q => mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) (Icc a b) t 1) z v)
          (diskMapPartial U z v) := by
  let A : ℝ × ℂ → M := fun p => Φ p.1 (U p.2)
  let V := fun r => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q => A (r, q)) z v
  have htcc : t ∈ Icc a b := ⟨hIco.1, hIco.2.le⟩
  have hT : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hA : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) ∞ A (Icc a b ×ˢ s) := by
    have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun p : ℝ × ℂ => (p.1, U p.2)) (Icc a b ×ˢ s) :=
      contMDiffOn_fst.prodMk (hU.comp contMDiffOn_snd (fun _ hp => hp.2))
    have h := hΦ.comp hmap (fun p hp => ⟨hp.1, mem_univ _⟩)
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  have hγ : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun r => A (r, z)) (Icc a b) t :=
    (hA (t,z) ⟨htcc,hz⟩).comp (f := fun r : ℝ => (r,z)) t
      ((contDiffWithinAt_id.prodMk contDiffWithinAt_const).contMDiffWithinAt)
      (fun r hr => ⟨hr,hz⟩)
  have hV : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun r => TotalSpace.mk' E (A (r, z)) (V r)) (Icc a b) t := by
    have hsp := contMDiffOn_source_spatialPartial hT hs hA v
    exact (hsp (t,z) ⟨htcc,hz⟩).comp (f := fun r : ℝ => (r,z)) t
      ((contDiffWithinAt_id.prodMk contDiffWithinAt_const).contMDiffWithinAt)
      (fun r hr => ⟨hr,hz⟩)
  have hm := derivWithin_metricFamilyPairing hG ht (hT t htcc) htcc hγ hV hV
  have hstatic := (hasDerivWithinAt_isotopyPartialPairing (G t) hIco hΦ hΦt hs hU hz v).derivWithin
    (hT t htcc)
  have hVt : V t = diskMapPartial U z v := by
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q => A (t, q)) z v : E) = diskMapPartial U z v
    rw [show (fun q => A (t, q)) = U by funext q; simp [A,hΦt]]
    rfl
  have hAt : A (t, z) = U z := by simp [A,hΦt]
  have hUz := ((hU z hz).contMDiffAt (hs.mem_nhds hz)).mdifferentiableAt (by simp)
  have heq : (fun r => (Diffeomorph.pullbackMetric (G r) (Φ r)).inner (U z)
      (diskMapPartial U z v) (diskMapPartial U z v)) =
      (fun r => (G r).inner (A (r,z)) (V r) (V r)) := by
    funext r
    rw [Diffeomorph.pullbackMetric_inner]
    have hc := mfderiv_comp z ((Φ r).contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hUz
    have hv : V r = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ r) (U z) (diskMapPartial U z v) := by
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (Φ r ∘ U) z v = _
      rw [hc]
      rfl
    rw [hv]
  rw [heq, hm, hVt, hAt]
  exact congrArg (fun k => deriv (fun r => (G r).inner (U z)
    (diskMapPartial U z v) (diskMapPartial U z v)) t + k) hstatic

theorem diskMapMetricVariationWithinDensity_pullback
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t : ℝ} (ht : D.regular ∈ 𝓝 t)
    {a b : ℝ} (hab : a < b) (hIco : t ∈ Ico a b)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (Icc a b ×ˢ univ))
    (hΦt : Φ t = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    {U : ℂ → M} {s : Set ℂ} (hs : IsOpen s)
    (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s) {z : ℂ} (hz : z ∈ s) :
    diskMapMetricVariationWithinDensity (fun r => Diffeomorph.pullbackMetric (G r) (Φ r))
      (Icc a b) t U z = diskMapMetricVariationDensity G t U z + diskMapSectionDivergence (G t) U
        (fun q => mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) (Icc a b) t 1) z := by
  unfold diskMapMetricVariationWithinDensity diskMapMetricVariationDensity diskMapSectionDivergence
  rw [derivWithin_isotopyPartialPairing hG ht hab hIco hΦ hΦt hs hU hz 1,
    derivWithin_isotopyPartialPairing hG ht hab hIco hΦ hΦt hs hU hz Complex.I]
  ring

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskIsotopyDensity.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskFirstVariation.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]





theorem SmoothDiskExtension.hasDerivAt_area_isotopy_flux
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t₀ : ℝ} (ht₀ : D.regular ∈ 𝓝 t₀)
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {T : Set ℝ}
    (hT : IsOpen T) (hT₀ : t₀ ∈ T)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (T ×ˢ univ))
    (hΦ₀ : Φ t₀ = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    (hconf : ∀ z ∈ Metric.closedBall 0 1, DiskMapConformalAt (G t₀) U z)
    (hharm : ∀ z ∈ Metric.ball 0 1, diskMapTension (G t₀) U z = 0) :
    let W := fun q => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) t₀ 1
    let b := fun θ => (G t₀).inner (U (circleMap 0 1 θ)) (W (circleMap 0 1 θ))
      (diskMapInwardConormal (G t₀) U (circleMap 0 1 θ)) *
        Real.sqrt (diskMapConformalCoefficient (G t₀) U (circleMap 0 1 θ))
    IntegrableOn (diskMapMetricVariationDensity G t₀ U) (Metric.closedBall 0 1) ∧
      IntervalIntegrable b volume (-Real.pi) Real.pi ∧
      HasDerivAt (fun t => riemannianDiskArea (G t)
        ((⟨Φ t, (Φ t).contMDiff.continuous⟩ : C(M, M)).comp u))
        ((∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity G t₀ U z) -
          ∫ θ in -Real.pi..Real.pi, b θ) t₀ := by
  dsimp only
  obtain ⟨s, hs, hDs, hU⟩ := hu.2
  let W : ∀ q, TangentSpace 𝓘(ℝ, E) (U q) :=
    fun q => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) t₀ 1
  have hW := contMDiffOn_isotopyDiskVelocity hT hT₀ hΦ hΦ₀ hs hU
  have hmetric := (hu.hasDerivAt_area_metric hG ht₀ hconf).1
  have hdiv := integrableOn_diskMapSectionDivergence (G t₀) hs hU hDs hharm hW
  have hboundary := continuous_diskMapSectionInwardFlux (G t₀) hs hU
    (Metric.sphere_subset_closedBall.trans hDs)
    (fun z hz => hconf z (Metric.sphere_subset_closedBall hz)) hW
  have hflux := integral_diskMapSectionDivergence (G t₀) hs hU hDs hconf hharm hW
  have heq :
      (∫ z in Metric.closedBall (0 : ℂ) 1,
        diskMapMetricVariationDensity (fun r => Diffeomorph.pullbackMetric (G r) (Φ r)) t₀ U z) =
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity G t₀ U z) -
        ∫ θ in -Real.pi..Real.pi,
          (G t₀).inner (U (circleMap 0 1 θ)) (W (circleMap 0 1 θ))
            (diskMapInwardConormal (G t₀) U (circleMap 0 1 θ)) *
              Real.sqrt (diskMapConformalCoefficient (G t₀) U (circleMap 0 1 θ)) := by
    calc
      _ = ∫ z in Metric.closedBall (0 : ℂ) 1,
          diskMapMetricVariationDensity G t₀ U z + diskMapSectionDivergence (G t₀) U W z := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro z hz
        exact diskMapMetricVariationDensity_pullback hG ht₀ hT hT₀ hΦ hΦ₀ hs hU (hDs hz)
      _ = _ := by
        rw [integral_add hmetric hdiv, hflux]
        rfl
  have hd := (hu.hasDerivAt_area_isotopy hG ht₀ hT hT₀ hΦ hΦ₀ hconf).2
  rw [heq] at hd
  exact ⟨hmetric, hboundary.intervalIntegrable _ _, hd⟩

end DifferentialGeometry.Geometry

end

section

noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

theorem SmoothDiskExtension.hasDerivWithinAt_area_isotopy_flux_on_Icc
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    {D : RealTimeInterval} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hG : MetricFamilySmoothOn D G) {t₀ : ℝ}
    {Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {a b : ℝ}
    (hT₀ : t₀ ∈ Ico a b) (hreg : Icc a b ⊆ D.regular)
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M => Φ p.1 p.2) (Icc a b ×ˢ univ))
    (hΦ₀ : Φ t₀ = Diffeomorph.refl 𝓘(ℝ, E) M ∞)
    (hconf : ∀ z ∈ Metric.closedBall 0 1, DiskMapConformalAt (G t₀) U z)
    (hharm : ∀ z ∈ Metric.ball 0 1, diskMapTension (G t₀) U z = 0) :
    let W := fun q => mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) (Icc a b) t₀ 1
    let beta := fun θ => (G t₀).inner (U (circleMap 0 1 θ)) (W (circleMap 0 1 θ))
      (diskMapInwardConormal (G t₀) U (circleMap 0 1 θ)) *
        Real.sqrt (diskMapConformalCoefficient (G t₀) U (circleMap 0 1 θ))
    IntegrableOn (diskMapMetricVariationDensity G t₀ U) (Metric.closedBall 0 1) ∧
      IntervalIntegrable beta volume (-Real.pi) Real.pi ∧
      HasDerivWithinAt (fun t => riemannianDiskArea (G t)
        ((⟨Φ t, (Φ t).contMDiff.continuous⟩ : C(M, M)).comp u))
        ((∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity G t₀ U z) -
          ∫ θ in -Real.pi..Real.pi, beta θ) (Icc a b) t₀ := by
  have hab : a < b := lt_of_le_of_lt hT₀.1 hT₀.2
  have ht₀ : D.regular ∈ 𝓝 t₀ := D.regular_isOpen.mem_nhds (hreg ⟨hT₀.1, hT₀.2.le⟩)
  dsimp only
  obtain ⟨s, hs, hDs, hU⟩ := hu.2
  let W : ∀ q, TangentSpace 𝓘(ℝ, E) (U q) :=
    fun q => mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ r (U q)) (Icc a b) t₀ 1
  have hW := contMDiffOn_isotopyDiskVelocityWithin (uniqueDiffOn_Icc hab)
    ⟨hT₀.1, hT₀.2.le⟩ hΦ hΦ₀ hU
  have hmetric := (hu.hasDerivAt_area_metric hG ht₀ hconf).1
  have hdiv := integrableOn_diskMapSectionDivergence (G t₀) hs hU hDs hharm hW
  have hboundary := continuous_diskMapSectionInwardFlux (G t₀) hs hU
    (Metric.sphere_subset_closedBall.trans hDs)
    (fun z hz => hconf z (Metric.sphere_subset_closedBall hz)) hW
  have hflux := integral_diskMapSectionDivergence (G t₀) hs hU hDs hconf hharm hW
  have heq :
      (∫ z in Metric.closedBall (0 : ℂ) 1,
        diskMapMetricVariationWithinDensity (fun r => Diffeomorph.pullbackMetric (G r) (Φ r))
          (Icc a b) t₀ U z) =
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity G t₀ U z) -
        ∫ θ in -Real.pi..Real.pi,
          (G t₀).inner (U (circleMap 0 1 θ)) (W (circleMap 0 1 θ))
            (diskMapInwardConormal (G t₀) U (circleMap 0 1 θ)) *
              Real.sqrt (diskMapConformalCoefficient (G t₀) U (circleMap 0 1 θ)) := by
    calc
      _ = ∫ z in Metric.closedBall (0 : ℂ) 1,
          diskMapMetricVariationDensity G t₀ U z + diskMapSectionDivergence (G t₀) U W z := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro z hz
        exact diskMapMetricVariationWithinDensity_pullback hG ht₀ hab hT₀ hΦ hΦ₀ hs hU (hDs hz)
      _ = _ := by
        rw [integral_add hmetric hdiv, hflux]
        rfl
  have hd := (hu.hasDerivWithinAt_area_isotopy_on_Icc hG hab ⟨hT₀.1, hT₀.2.le⟩ hreg hΦ hΦ₀ hconf).2
  rw [heq] at hd
  exact ⟨hmetric, hboundary.intervalIntegrable _ _, hd⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskFirstVariation.lean ======
