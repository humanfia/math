-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Exponential/RadialGeodesic.lean, DifferentialGeometry/Geometry/Comparison/HopfRinow/ChartVelocityConvergence.lean, DifferentialGeometry/Geometry/Comparison/HopfRinow/EndpointContinuation.lean, DifferentialGeometry/Geometry/Comparison/HopfRinow/Basic.lean, DifferentialGeometry/Geometry/Exponential/Intrinsic/Geodesic/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Exponential.GaussLemma.Pullback
import Submission.DG.Geometry.Geodesic.Maximal.Rescaling
import Submission.DG.Geometry.Geodesic.Flow.CrossVectorFieldReduction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.EMetricSpace.Lipschitz
import Submission.DG.Geometry.Exponential.GaussLemma.Basic
import Submission.DG.Geometry.Geodesic.Equation.Basic
import Submission.DG.Geometry.Geodesic.Local.Existence
import Submission.DG.Geometry.Geodesic.Maximal.Interval
import Submission.DG.Geometry.Geodesic.Flow.ChartPhase
import Submission.DG.Geometry.Geodesic.Maximal.Homogeneity
import Submission.DG.Geometry.Exponential.ChartFlow.Orbit.Basic
import Submission.DG.Geometry.Exponential.Smoothness.AtZero.ZeroSectionMatch
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.MFDerivAlongCurve
import Submission.DG.Analysis.Integration.Measure.Chart.Density
import Submission.DG.Geometry.Connection.LeviCivita.Defs
import Submission.DG.Geometry.Comparison.HopfRinow.GeodesicSpeedBound
import Submission.DG.Geometry.Comparison.HopfRinow.LocalGeodesicSeed
import Submission.DG.Geometry.Metric.TensorInner.Tangent.NormDiamond
import Submission.DG.Geometry.Geodesic.Chart.Regularity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Exponential/RadialGeodesic.lean ======
section


noncomputable section

open Bundle Manifold Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space (TangentBundle I M)]

theorem expMap_smul_eventually_eq_maximalGeodesic
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    (fun t : ℝ => expMap g p (t • v)) =ᶠ[𝓝 (0 : ℝ)] maximalGeodesic g p v := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨f, hf0, hf⟩ := exists_isMIntegralCurveAt_geodesicVectorFieldChart (I := I) g p v
  obtain ⟨ε, hε, hfon, _, hsource⟩ :=
    exists_interval_isGeodesicOnWithInitial_of_integralCurveAt g p v hf0 hf
  have horig := maximalGeodesic_eqOn_lift_of_footInSource
    Metric.isOpen_ball (convex_ball (0 : ℝ) ε).isPreconnected (Metric.mem_ball_self hε)
    hf0 hfon hsource
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hε)] with c hc
  have hcabs : |c| < ε / 2 := by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hc
  have hmul (s : ℝ) (hs : s ∈ Ioo (-2 : ℝ) 2) : c * s ∈ Metric.ball (0 : ℝ) ε := by
    have hsabs : |s| < 2 := abs_lt.mpr hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg c, abs_nonneg s]
  let L : ℝ → TangentBundle I M := fun s => ⟨(f (c * s + 0)).proj, c • (f (c * s + 0)).snd⟩
  have hL0 : L 0 = (⟨p, c • v⟩ : TangentBundle I M) := by
    dsimp only [L]
    rw [mul_zero, add_zero, hf0]
  have hLon : IsMIntegralCurveOn L (geodesicVectorFieldChart g p) (Ioo (-2 : ℝ) 2) := by
    have h := scaledTangentLift_transport g p hfon c 0
    exact h.mono (fun s hs => by simpa only [mem_ofPred_eq, add_zero] using hmul s hs)
  have hLsource : ∀ s ∈ Ioo (-2 : ℝ) 2, (L s).proj ∈ (chartAt H p).source := by
    intro s hs
    simpa only [L, add_zero] using hsource (c * s) (hmul s hs)
  have hscaled := maximalGeodesic_eqOn_lift_of_footInSource
    isOpen_Ioo isPreconnected_Ioo (show (0 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)
    hL0 hLon hLsource (show (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 by norm_num)
  have hcball : c ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    linarith
  exact (show expMap g p (c • v) = (f c).proj by simpa only [expMap, L, mul_one, add_zero] using hscaled).trans
    (horig hcball).symm

theorem expMap_smul_eventually_hasGeodesicEquationAt
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      HasGeodesicEquationAt g (fun s : ℝ => expMap g p (s • v)) t := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨f, hf0, hf⟩ := exists_isMIntegralCurveAt_geodesicVectorFieldChart (I := I) g p v
  obtain ⟨ε, hε, hfon, hgeo, hsource⟩ :=
    exists_interval_isGeodesicOnWithInitial_of_integralCurveAt g p v hf0 hf
  have horig := maximalGeodesic_eqOn_lift_of_footInSource
    Metric.isOpen_ball (convex_ball (0 : ℝ) ε).isPreconnected (Metric.mem_ball_self hε)
    hf0 hfon hsource
  have hmax : maximalGeodesic g p v =ᶠ[𝓝 (0 : ℝ)] projectCurve f := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with s hs
    exact horig hs
  have heq := (expMap_smul_eventually_eq_maximalGeodesic g p v).trans hmax
  filter_upwards [heq.eventuallyEq_nhds, Metric.ball_mem_nhds (0 : ℝ) hε] with t ht htball
  have hgeot := hgeo.isGeodesicAt (Metric.isOpen_ball.mem_nhds htball)
  exact HasGeodesicEquationAt.congr_of_eventuallyEq_at ht.eq_of_nhds ht
    (hgeot.hasGeodesicEquationAt g)

theorem exp_radial_geo_zero
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    HasGeodesicEquationAt g (fun s : ℝ => expMap g p (s • v)) 0 :=
  (expMap_smul_eventually_hasGeodesicEquationAt g p v).self_of_nhds

theorem exp_radial_d2_zero
    (g : SmoothRiemannianMetric I M) (p : M) (v : TangentSpace I p) :
    CovariantDerivativeAlong.covDerivAlong g (fun s : ℝ => expMap g p (s • v))
      (fun s => mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ => expMap g p (r • v)) s (1 : ℝ)) 0 = 0 := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨δ, hδ, hexp⟩ := expMap_contMDiffAt_infty_of_norm_lt g p
  have hzero := hexp 0 (by simpa only [norm_zero] using hδ)
  let a : E := v
  have hC2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 (fun s : ℝ => expMap g p (s • v)) 0 := by
    change ContMDiffAt 𝓘(ℝ, ℝ) I 2
      (fun s : ℝ => expMap g p (show TangentSpace I p from s • a)) 0
    have hzero2 := hzero.of_le (show (2 : ℕ∞ω) ≤ ∞ from ENat.LEInfty.out)
    have hsmul : ContMDiffAt (M' := E) 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 (fun s : ℝ => s • a) 0 :=
      contMDiffAt_id.smul contMDiffAt_const
    exact hzero2.comp_of_eq hsmul (zero_smul ℝ a)
  exact CovariantDerivativeAlong.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_C2 g _ 0 hC2
    (exp_radial_geo_zero g p v)

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/RadialGeodesic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/HopfRinow/ChartVelocityConvergence.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace HopfRinow

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem velocity_converges_of_bounded_accel
    {P P' : ℝ → E} {b C : ℝ}
    (hderiv : ∀ s : ℝ, s < b → HasDerivAt P (P' s) s)
    (hbound : ∀ s : ℝ, s < b → ‖P' s‖ ≤ C) :
    ∃ w : E, Tendsto P (𝓝[<] b) (𝓝 w) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hNB : (𝓝[<] b).NeBot := nhdsLT_neBot b
  suffices hcauchy : Cauchy (Filter.map P (𝓝[<] b)) by
    exact cauchy_map_iff_exists_tendsto.mp hcauchy
  refine Metric.cauchy_iff.mpr ⟨Filter.map_neBot, ?_⟩
  have hC_nn : 0 ≤ C := by
    obtain ⟨s, hs⟩ := exists_lt b
    exact le_trans (norm_nonneg _) (hbound s hs)
  intro ε hε
  have hCC_pos : 0 < C + 1 := by linarith
  set η : ℝ := ε / (C + 1) with hη_def
  have hη_pos : 0 < η := div_pos hε hCC_pos
  have hIoo_mem : P '' Set.Ioo (b - η) b ∈ Filter.map P (𝓝[<] b) :=
    Filter.image_mem_map (Ioo_mem_nhdsLT (by linarith : b - η < b))
  refine ⟨P '' Set.Ioo (b - η) b, hIoo_mem, ?_⟩
  rintro x ⟨sx, hsx, rfl⟩ y ⟨sy, hsy, rfl⟩
  set s : ℝ := min sx sy with hs_def
  set t : ℝ := max sx sy with ht_def
  have hst : s ≤ t := min_le_max
  have ht_hi : t < b := max_lt hsx.2 hsy.2
  have hs_lo : b - η < s := lt_min hsx.1 hsy.1
  have ht_sub_s_lt : t - s < η := by
    rcases le_total sx sy with h | h
    · rw [hs_def, ht_def, min_eq_left h, max_eq_right h]; linarith [hsy.2, hsx.1]
    · rw [hs_def, ht_def, min_eq_right h, max_eq_left h]; linarith [hsx.2, hsy.1]
  have hmvt : ‖P t - P s‖ ≤ C * (t - s) := by
    have hIcc_sub : Set.Icc s t ⊆ Set.Iio b := fun τ hτ => lt_of_le_of_lt hτ.2 ht_hi
    have hderivW : ∀ x ∈ Set.Icc s t, HasDerivWithinAt P (P' x) (Set.Icc s t) x :=
      fun x hx => (hderiv x (hIcc_sub hx)).hasDerivWithinAt
    have hboundW : ∀ x ∈ Set.Ico s t, ‖P' x‖ ≤ C :=
      fun x hx => hbound x (lt_of_lt_of_le hx.2 ht_hi.le)
    exact norm_image_sub_le_of_norm_deriv_le_segment' hderivW hboundW t
      (right_mem_Icc.mpr hst)
  have h_dist_eq : dist (P sx) (P sy) = ‖P t - P s‖ := by
    rcases le_total sx sy with h | h
    · rw [hs_def, ht_def, min_eq_left h, max_eq_right h, dist_eq_norm, norm_sub_rev]
    · rw [hs_def, ht_def, min_eq_right h, max_eq_left h, dist_eq_norm]
  rw [h_dist_eq]
  calc ‖P t - P s‖ ≤ C * (t - s) := hmvt
    _ ≤ C * η := mul_le_mul_of_nonneg_left ht_sub_s_lt.le hC_nn
    _ < ε := by
        rw [hη_def]
        have hrw : C * (ε / (C + 1)) = ε * (C / (C + 1)) := by ring
        rw [hrw]
        have hfrac : C / (C + 1) < 1 := by rw [div_lt_one hCC_pos]; linarith
        have := mul_lt_mul_of_pos_left hfrac hε
        rwa [mul_one] at this

omit [NeZero (Module.finrank ℝ E)] in
theorem velocity_converges_of_bounded_accel_Ioo
    {P P' : ℝ → E} {a b C : ℝ} (hab : a < b)
    (hderiv : ∀ s : ℝ, s ∈ Set.Ioo a b → HasDerivAt P (P' s) s)
    (hbound : ∀ s : ℝ, s ∈ Set.Ioo a b → ‖P' s‖ ≤ C) :
    ∃ w : E, Tendsto P (𝓝[<] b) (𝓝 w) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hNB : (𝓝[<] b).NeBot := nhdsLT_neBot b
  suffices hcauchy : Cauchy (Filter.map P (𝓝[<] b)) by
    exact cauchy_map_iff_exists_tendsto.mp hcauchy
  refine Metric.cauchy_iff.mpr ⟨Filter.map_neBot, ?_⟩
  have hC_nn : 0 ≤ C := by
    have hmid : (a + b) / 2 ∈ Set.Ioo a b := by
      constructor <;> [linarith; linarith]
    exact le_trans (norm_nonneg _) (hbound _ hmid)
  intro ε hε
  have hCC_pos : 0 < C + 1 := by linarith
  set η : ℝ := ε / (C + 1) with hη_def
  have hη_pos : 0 < η := div_pos hε hCC_pos
  set lo : ℝ := max a (b - η) with hlo_def
  have hlo_lt_b : lo < b := max_lt hab (by linarith)
  have ha_le_lo : a ≤ lo := le_max_left _ _
  have hsub : Set.Ioo lo b ⊆ Set.Ioo a b :=
    fun τ hτ => ⟨lt_of_le_of_lt ha_le_lo hτ.1, hτ.2⟩
  have hIoo_mem : P '' Set.Ioo lo b ∈ Filter.map P (𝓝[<] b) :=
    Filter.image_mem_map (Ioo_mem_nhdsLT hlo_lt_b)
  refine ⟨P '' Set.Ioo lo b, hIoo_mem, ?_⟩
  rintro x ⟨sx, hsx, rfl⟩ y ⟨sy, hsy, rfl⟩
  set s : ℝ := min sx sy with hs_def
  set t : ℝ := max sx sy with ht_def
  have hst : s ≤ t := min_le_max
  have ht_hi : t < b := max_lt hsx.2 hsy.2
  have hs_lo : lo < s := lt_min hsx.1 hsy.1
  have ht_sub_s_lt : t - s < η := by
    have hlo_ge : b - η ≤ lo := le_max_right _ _
    rcases le_total sx sy with h | h
    · rw [hs_def, ht_def, min_eq_left h, max_eq_right h]; linarith [hsy.2, hsx.1]
    · rw [hs_def, ht_def, min_eq_right h, max_eq_left h]; linarith [hsx.2, hsy.1]
  have hmvt : ‖P t - P s‖ ≤ C * (t - s) := by
    have hIcc_sub : Set.Icc s t ⊆ Set.Ioo a b := by
      intro τ hτ
      exact hsub ⟨lt_of_lt_of_le hs_lo hτ.1, lt_of_le_of_lt hτ.2 ht_hi⟩
    have hderivW : ∀ x ∈ Set.Icc s t, HasDerivWithinAt P (P' x) (Set.Icc s t) x :=
      fun x hx => (hderiv x (hIcc_sub hx)).hasDerivWithinAt
    have hboundW : ∀ x ∈ Set.Ico s t, ‖P' x‖ ≤ C :=
      fun x hx => hbound x (hIcc_sub (Set.Ico_subset_Icc_self hx))
    exact norm_image_sub_le_of_norm_deriv_le_segment' hderivW hboundW t
      (right_mem_Icc.mpr hst)
  have h_dist_eq : dist (P sx) (P sy) = ‖P t - P s‖ := by
    rcases le_total sx sy with h | h
    · rw [hs_def, ht_def, min_eq_left h, max_eq_right h, dist_eq_norm, norm_sub_rev]
    · rw [hs_def, ht_def, min_eq_right h, max_eq_left h, dist_eq_norm]
  rw [h_dist_eq]
  calc ‖P t - P s‖ ≤ C * (t - s) := hmvt
    _ ≤ C * η := mul_le_mul_of_nonneg_left ht_sub_s_lt.le hC_nn
    _ < ε := by
        rw [hη_def]
        have hrw : C * (ε / (C + 1)) = ε * (C / (C + 1)) := by ring
        rw [hrw]
        have hfrac : C / (C + 1) < 1 := by rw [div_lt_one hCC_pos]; linarith
        have := mul_lt_mul_of_pos_left hfrac hε
        rwa [mul_one] at this

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
theorem chartChristoffelContraction_continuousOn_prod
    (g : SmoothRiemannianMetric I M) (α : M) :
    ContinuousOn
      (fun p : E × E => chartChristoffelContraction (I := I) g α p.1 p.1 p.2)
      (Set.univ ×ˢ interior (extChartAt I α).target) := by
  classical
  unfold chartChristoffelContraction
  refine continuousOn_finsetSum _ (fun k _ => ?_)
  refine ContinuousOn.smul ?_ continuousOn_const
  refine continuousOn_finsetSum _ (fun i _ => ?_)
  refine continuousOn_finsetSum _ (fun j _ => ?_)
  have hΓ : ContinuousOn (fun y : E => chartChristoffel (I := I) g α i j k y)
      (interior (extChartAt I α).target) :=
    (chartChristoffel_contDiffOn_interior (I := I) g α i j k).continuousOn
  have hΓp : ContinuousOn
      (fun p : E × E => chartChristoffel (I := I) g α i j k p.2)
      (Set.univ ×ˢ interior (extChartAt I α).target) :=
    hΓ.comp continuousOn_snd (fun p hp => hp.2)
  have hci : Continuous (fun p : E × E => chartCoord (E := E) i p.1) := by
    have : Continuous (fun v : E => chartCoord (E := E) i v) :=
      (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap).continuous
    exact this.comp continuous_fst
  have hcj : Continuous (fun p : E × E => chartCoord (E := E) j p.1) := by
    have : Continuous (fun v : E => chartCoord (E := E) j v) :=
      (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap).continuous
    exact this.comp continuous_fst
  exact (hΓp.mul hci.continuousOn).mul hcj.continuousOn

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
theorem chartVelocity_converges_at_finite_endpoint
    (g : SmoothRiemannianMetric I M) (α : M)
    {u u' : ℝ → E} {b K₁ : ℝ} {S : Set E}
    (hS_compact : IsCompact S)
    (hS_sub : S ⊆ interior (extChartAt I α).target)
    (hu'_deriv : ∀ s : ℝ, s < b →
      HasDerivAt u'
        (- chartChristoffelContraction (I := I) g α (u' s) (u' s) (u s)) s)
    (hu'_bound : ∀ s : ℝ, s < b → ‖u' s‖ ≤ K₁)
    (hu_mem : ∀ s : ℝ, s < b → u s ∈ S) :
    ∃ w : E, Tendsto u' (𝓝[<] b) (𝓝 w) := by
  classical
  set K : Set (E × E) := Metric.closedBall (0 : E) K₁ ×ˢ S with hK_def
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : E) K₁).prod hS_compact
  have hΓcont := chartChristoffelContraction_continuousOn_prod (I := I) g α
  have hΓcont_K : ContinuousOn
      (fun p : E × E => chartChristoffelContraction (I := I) g α p.1 p.1 p.2) K := by
    refine hΓcont.mono ?_
    intro p hp
    exact ⟨Set.mem_univ _, hS_sub hp.2⟩
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hΓcont_K
  set P' : ℝ → E :=
    fun s => - chartChristoffelContraction (I := I) g α (u' s) (u' s) (u s) with hP'_def
  have hderiv_pf : ∀ s : ℝ, s < b → HasDerivAt u' (P' s) s := fun s hs => hu'_deriv s hs
  have hbound_pf : ∀ s : ℝ, s < b → ‖P' s‖ ≤ C := by
    intro s hs
    have hmem : ((u' s, u s) : E × E) ∈ K := by
      refine ⟨?_, hu_mem s hs⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hu'_bound s hs
    have hCs :
        ‖chartChristoffelContraction (I := I) g α (u' s) (u' s) (u s)‖ ≤ C :=
      hC ((u' s, u s) : E × E) hmem
    rw [hP'_def, norm_neg]
    exact hCs
  exact velocity_converges_of_bounded_accel (P := u') (P' := P') (b := b) (C := C)
    hderiv_pf hbound_pf

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
theorem chartVelocity_converges_at_finite_endpoint_Ioo
    (g : SmoothRiemannianMetric I M) (α : M)
    {u u' : ℝ → E} {a b K₁ : ℝ} {S : Set E} (hab : a < b)
    (hS_compact : IsCompact S)
    (hS_sub : S ⊆ interior (extChartAt I α).target)
    (hu'_deriv : ∀ s : ℝ, s ∈ Set.Ioo a b →
      HasDerivAt u'
        (- chartChristoffelContraction (I := I) g α (u' s) (u' s) (u s)) s)
    (hu'_bound : ∀ s : ℝ, s ∈ Set.Ioo a b → ‖u' s‖ ≤ K₁)
    (hu_mem : ∀ s : ℝ, s ∈ Set.Ioo a b → u s ∈ S) :
    ∃ w : E, Tendsto u' (𝓝[<] b) (𝓝 w) := by
  classical
  set K : Set (E × E) := Metric.closedBall (0 : E) K₁ ×ˢ S with hK_def
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : E) K₁).prod hS_compact
  have hΓcont := chartChristoffelContraction_continuousOn_prod (I := I) g α
  have hΓcont_K : ContinuousOn
      (fun p : E × E => chartChristoffelContraction (I := I) g α p.1 p.1 p.2) K := by
    refine hΓcont.mono ?_
    intro p hp
    exact ⟨Set.mem_univ _, hS_sub hp.2⟩
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hΓcont_K
  set P' : ℝ → E :=
    fun s => - chartChristoffelContraction (I := I) g α (u' s) (u' s) (u s) with hP'_def
  have hderiv_pf : ∀ s : ℝ, s ∈ Set.Ioo a b → HasDerivAt u' (P' s) s :=
    fun s hs => hu'_deriv s hs
  have hbound_pf : ∀ s : ℝ, s ∈ Set.Ioo a b → ‖P' s‖ ≤ C := by
    intro s hs
    have hmem : ((u' s, u s) : E × E) ∈ K := by
      refine ⟨?_, hu_mem s hs⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hu'_bound s hs
    have hCs :
        ‖chartChristoffelContraction (I := I) g α (u' s) (u' s) (u s)‖ ≤ C :=
      hC ((u' s, u s) : E × E) hmem
    rw [hP'_def, norm_neg]
    exact hCs
  exact velocity_converges_of_bounded_accel_Ioo (P := u') (P' := P') (a := a)
    (b := b) (C := C) hab hderiv_pf hbound_pf

private def chartGramQuad (g : SmoothRiemannianMetric I M) (y : M)
    (z : E) (V : E) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    chartGramOnE (I := I) g y i j z *
      chartCoord (E := E) i V * chartCoord (E := E) j V

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma chartGramQuad_eq_inner
    (g : SmoothRiemannianMetric I M) (y : M) {z : E}
    (_hz : z ∈ (extChartAt I y).target) (V : E) :
    chartGramQuad (I := I) g y z V =
      g.inner ((extChartAt I y).symm z)
        ((trivializationAt E (TangentSpace I) y).symmL ℝ ((extChartAt I y).symm z) V)
        ((trivializationAt E (TangentSpace I) y).symmL ℝ ((extChartAt I y).symm z) V) := by
  classical
  set x : M := (extChartAt I y).symm z with hx_def
  rw [chartGramQuad,
    inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) g y (x := x) V V]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [chartGramOnE_def, hx_def]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma chartGramQuad_pos
    (g : SmoothRiemannianMetric I M) (y : M) {z : E}
    (hz : z ∈ (extChartAt I y).target) {V : E} (hV : V ≠ 0) :
    0 < chartGramQuad (I := I) g y z V := by
  classical
  rw [chartGramQuad_eq_inner (I := I) g y hz V]
  set x : M := (extChartAt I y).symm z with hx_def
  have hx_source : x ∈ (chartAt H y).source := by
    rw [hx_def, ← extChartAt_source_eq_chartAt_source (I := I)]
    exact (extChartAt I y).map_target hz
  have hbase : x ∈ (trivializationAt E (TangentSpace I) y).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hx_source
  have hsymm_ne : (trivializationAt E (TangentSpace I) y).symmL ℝ x V ≠ 0 := by
    intro hzero
    apply hV
    have hround :
        ((trivializationAt E (TangentSpace I) y).continuousLinearMapAt ℝ x)
            ((trivializationAt E (TangentSpace I) y).symmL ℝ x V) = V :=
      (trivializationAt E (TangentSpace I) y).continuousLinearMapAt_symmL
        (R := ℝ) hbase V
    rw [hzero, map_zero] at hround
    exact hround.symm
  exact g.pos x _ hsymm_ne

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma chartGramQuad_smul
    (g : SmoothRiemannianMetric I M) (y : M) (z : E) (a : ℝ) (V : E) :
    chartGramQuad (I := I) g y z (a • V) = a ^ 2 * chartGramQuad (I := I) g y z V := by
  classical
  unfold chartGramQuad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [chartCoord_smul, chartCoord_smul]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma chartGramQuad_continuousOn
    (g : SmoothRiemannianMetric I M) (y : M) :
    ContinuousOn (fun p : E × E => chartGramQuad (I := I) g y p.1 p.2)
      ((extChartAt I y).target ×ˢ (Set.univ : Set E)) := by
  classical
  unfold chartGramQuad
  refine continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ => ?_))
  have hG : ContinuousOn (fun p : E × E => chartGramOnE (I := I) g y i j p.1)
      ((extChartAt I y).target ×ˢ (Set.univ : Set E)) :=
    ((chartGramOnE_contDiffOn (I := I) g y i j).continuousOn).comp continuousOn_fst
      (fun p hp => hp.1)
  have hci : Continuous (fun p : E × E => chartCoord (E := E) i p.2) :=
    (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap).continuous.comp continuous_snd
  have hcj : Continuous (fun p : E × E => chartCoord (E := E) j p.2) :=
    (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j).toContinuousLinearMap).continuous.comp continuous_snd
  exact (hG.mul hci.continuousOn).mul hcj.continuousOn

omit [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
private lemma exists_chartGramQuad_lower_bound
    (g : SmoothRiemannianMetric I M) (y : M) {S : Set E}
    (hS_compact : IsCompact S) (hS_sub : S ⊆ (extChartAt I y).target)
    (hS_ne : S.Nonempty) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ S, ∀ V : E, m * ‖V‖ ^ 2 ≤ chartGramQuad (I := I) g y z V := by
  classical
  have hfin_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hfin_pos
  set T : Set (E × E) := S ×ˢ Metric.sphere (0 : E) 1 with hT_def
  have hsphere_compact : IsCompact (Metric.sphere (0 : E) 1) :=
    isCompact_sphere (0 : E) 1
  have hT_compact : IsCompact T := hS_compact.prod hsphere_compact
  have hsphere_ne : (Metric.sphere (0 : E) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hT_ne : T.Nonempty := hS_ne.prod hsphere_ne
  have hQcont : ContinuousOn (fun p : E × E => chartGramQuad (I := I) g y p.1 p.2) T := by
    refine (chartGramQuad_continuousOn (I := I) g y).mono ?_
    intro p hp
    exact ⟨hS_sub hp.1, Set.mem_univ _⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
    hT_compact.exists_isMinOn hT_ne hQcont
  set m : ℝ := chartGramQuad (I := I) g y p₀.1 p₀.2 with hm_def
  have hp₀1_mem : p₀.1 ∈ S := hp₀_mem.1
  have hp₀2_sphere : p₀.2 ∈ Metric.sphere (0 : E) 1 := hp₀_mem.2
  have hp₀2_ne : p₀.2 ≠ 0 := by
    intro hz
    rw [Metric.mem_sphere, hz, dist_self] at hp₀2_sphere
    exact one_ne_zero hp₀2_sphere.symm
  have hm_pos : 0 < m :=
    chartGramQuad_pos (I := I) g y (hS_sub hp₀1_mem) hp₀2_ne
  refine ⟨m, hm_pos, ?_⟩
  intro z hz V
  rcases eq_or_ne V 0 with hV | hV
  · subst hV; simp [chartGramQuad]
  · set r : ℝ := ‖V‖ with hr_def
    have hr_pos : 0 < r := by rw [hr_def]; exact norm_pos_iff.mpr hV
    set Vhat : E := r⁻¹ • V with hVhat_def
    have hVhat_unit : Vhat ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, hVhat_def, norm_smul, norm_inv,
        Real.norm_eq_abs, abs_of_pos hr_pos, hr_def]
      field_simp
    have hmem_T : ((z, Vhat) : E × E) ∈ T := ⟨hz, hVhat_unit⟩
    have hmin : m ≤ chartGramQuad (I := I) g y z Vhat :=
      isMinOn_iff.mp hp₀_min ((z, Vhat) : E × E) hmem_T
    have hV_eq : V = r • Vhat := by
      rw [hVhat_def, smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul]
    have hscale : chartGramQuad (I := I) g y z V = r ^ 2 * chartGramQuad (I := I) g y z Vhat := by
      conv_lhs => rw [hV_eq]
      rw [chartGramQuad_smul]
    rw [hscale, hr_def]
    have hr2_nn : (0 : ℝ) ≤ ‖V‖ ^ 2 := sq_nonneg _
    calc m * ‖V‖ ^ 2 = ‖V‖ ^ 2 * m := by ring
      _ ≤ ‖V‖ ^ 2 * chartGramQuad (I := I) g y z Vhat :=
          mul_le_mul_of_nonneg_left hmin hr2_nn

omit
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M] in
theorem chartVelocity_bound_near_limit
    (g : SmoothRiemannianMetric I M) (y : M) {γ : ℝ → M} {a b c : ℝ}
    (hab : a < b) (hc_nonneg : 0 ≤ c)
    (hγ_mdiff : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Set.Ioo a b))
    (hy_lim : Tendsto γ (𝓝[<] b) (𝓝 y))
    (hSpeedSq : ∀ s ∈ Set.Ioo a b,
      (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ c ^ 2) :
    ∃ (ε K : ℝ) (S : Set E), 0 < ε ∧ IsCompact S ∧
      S ⊆ interior (extChartAt I y).target ∧
      (∀ s ∈ Set.Ioo (b - ε) b,
        ‖deriv (chartCurve (I := I) y γ) s‖ ≤ K ∧
          chartCurve (I := I) y γ s ∈ S) := by
  classical
  have hy_source : y ∈ (chartAt H y).source := mem_chart_source H y
  have hy_ext_source : y ∈ (extChartAt I y).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hy_source
  have hy_target : extChartAt I y y ∈ (extChartAt I y).target :=
    (extChartAt I y).map_source hy_ext_source
  have hy_interior : extChartAt I y y ∈ interior (extChartAt I y).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) y hy_target
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
    Metric.isOpen_iff.mp isOpen_interior _ hy_interior
  set S : Set E := Metric.closedBall (extChartAt I y y) (ρ / 2) with hS_def
  have hS_compact : IsCompact S := isCompact_closedBall _ _
  have hS_sub : S ⊆ interior (extChartAt I y).target := by
    intro z hz
    refine hρ_sub ?_
    rw [Metric.mem_ball]
    rw [hS_def, Metric.mem_closedBall] at hz
    linarith [hz]
  have hS_ne : S.Nonempty := ⟨extChartAt I y y, by
    rw [hS_def, Metric.mem_closedBall, dist_self]; linarith⟩
  obtain ⟨m, hm_pos, hm_bound⟩ :=
    exists_chartGramQuad_lower_bound (I := I) g y hS_compact
      (hS_sub.trans interior_subset) hS_ne
  set K : ℝ := c / Real.sqrt m with hK_def
  have hu_lim : Tendsto (chartCurve (I := I) y γ) (𝓝[<] b) (𝓝 (extChartAt I y y)) := by
    have hcont_at : ContinuousAt (extChartAt I y) y :=
      (continuousAt_extChartAt (I := I) y)
    have : Tendsto (fun s => extChartAt I y (γ s)) (𝓝[<] b) (𝓝 (extChartAt I y y)) :=
      hcont_at.tendsto.comp hy_lim
    convert! this using 1
  have hu_mem_ev : ∀ᶠ s in 𝓝[<] b, chartCurve (I := I) y γ s ∈ S := by
    have hball_nhds : Metric.closedBall (extChartAt I y y) (ρ / 2) ∈
        𝓝 (extChartAt I y y) :=
      Metric.closedBall_mem_nhds _ (by linarith)
    exact hu_lim hball_nhds
  have hsrc_ev : ∀ᶠ s in 𝓝[<] b, γ s ∈ (chartAt H y).source := by
    have hsrc_nhds : (chartAt H y).source ∈ 𝓝 y :=
      (chartAt H y).open_source.mem_nhds hy_source
    exact hy_lim hsrc_nhds
  obtain ⟨U, hU_nhds, hU_sub⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (Filter.inter_mem hu_mem_ev hsrc_ev)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  set δ : ℝ := min δ₀ ((b - a) / 2) with hδ_def
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by linarith)
  have hδ_le : δ ≤ δ₀ := min_le_left _ _
  have hδ_le2 : δ ≤ (b - a) / 2 := min_le_right _ _
  have hba_gt : a < b - δ := by linarith
  refine ⟨δ, K, S, hδ_pos, hS_compact, hS_sub, ?_⟩
  intro s hs
  have hs_ball : s ∈ Metric.ball b δ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    refine ⟨by linarith [hs.1, hδ_le], by linarith [hs.2]⟩
  have hs_Ioo : s ∈ Set.Ioo a b := ⟨lt_trans hba_gt hs.1, hs.2⟩
  have hs_Iio : s ∈ Set.Iio b := hs.2
  have hs_both : chartCurve (I := I) y γ s ∈ S ∧ γ s ∈ (chartAt H y).source :=
    hU_sub ⟨hδ₀_sub hs_ball, hs_Iio⟩
  obtain ⟨hu_memS, hγ_source⟩ := hs_both
  refine ⟨?_, hu_memS⟩
  set V : E := deriv (chartCurve (I := I) y γ) s with hV_def
  have hVeq : (fderiv ℝ ((extChartAt I y) ∘ γ) s : ℝ →L[ℝ] E) (1 : ℝ) = V := by
    rw [hV_def, deriv]; rfl
  have hγ_s : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s :=
    (hγ_mdiff s hs_Ioo).mdifferentiableAt (isOpen_Ioo.mem_nhds hs_Ioo)
  have hraw := raw_mfderiv_eq_symmL_fderiv_at (I := I) (γ := γ) (α := y)
    (s := s) hγ_s hγ_source
  rw [hVeq] at hraw
  have hu_target : chartCurve (I := I) y γ s ∈ (extChartAt I y).target :=
    interior_subset (hS_sub hu_memS)
  have hinv : (extChartAt I y).symm (chartCurve (I := I) y γ s) = γ s := by
    rw [chartCurve_def]
    exact (extChartAt I y).left_inv (by
      rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hγ_source)
  have hspeed_eq :
      chartGramQuad (I := I) g y (chartCurve (I := I) y γ s) V =
        (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) := by
    rw [chartGramQuad_eq_inner (I := I) g y hu_target V, hinv]
    rw [← hraw]
    rfl
  have hQ_le : chartGramQuad (I := I) g y (chartCurve (I := I) y γ s) V ≤ c ^ 2 := by
    rw [hspeed_eq]; exact hSpeedSq s hs_Ioo
  have hlow : m * ‖V‖ ^ 2 ≤ c ^ 2 :=
    le_trans (hm_bound (chartCurve (I := I) y γ s) hu_memS V) hQ_le
  have hVsq_le : ‖V‖ ^ 2 ≤ c ^ 2 / m := by
    rw [le_div_iff₀ hm_pos]; linarith [hlow]
  have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  rw [hK_def]
  rw [le_div_iff₀ hsqrt_m_pos]
  have hlhs_nn : 0 ≤ ‖V‖ * Real.sqrt m := mul_nonneg (norm_nonneg _) hsqrt_m_pos.le
  have hsq : (‖V‖ * Real.sqrt m) ^ 2 ≤ c ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hm_pos.le]
    calc ‖V‖ ^ 2 * m ≤ (c ^ 2 / m) * m :=
          mul_le_mul_of_nonneg_right hVsq_le hm_pos.le
      _ = c ^ 2 := by field_simp
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hlhs_nn, Real.sqrt_sq hc_nonneg] at this

end HopfRinow
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/HopfRinow/ChartVelocityConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/HopfRinow/EndpointContinuation.lean ======
section


open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace HopfRinow

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]

omit [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicOn_extends_past_finite_endpoint
    (g : SmoothRiemannianMetric I M) {γ η : ℝ → M} {T δ : ℝ} (hδ : 0 < δ)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Iio T))
    (hη : IsGeodesicOn (I := I) g η (Set.Ioo (-δ) δ))
    (hmatch : γ =ᶠ[nhdsWithin T (Set.Iio T)] (fun t => η (t - T))) :
    ∃ γ' : ℝ → M,
      IsGeodesicOn (I := I) g γ' (Set.Iio (T + δ)) ∧
      (∀ t < T, γ' t = γ t) := by
  refine ⟨fun t => if t < T then γ t else η (t - T),
    Geodesic.isGeodesicOn_glue_at_limit (I := I) g hδ hγ hη hmatch, ?_⟩
  intro t ht
  simp only [ite_eq_left ht]

def HasEndpointContinuation
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (b : ℝ) : Prop :=
  ∃ (η : ℝ → M) (δ : ℝ), 0 < δ ∧
    IsGeodesicOn (I := I) g η (Set.Ioo (-δ) δ) ∧
    (∀ t ∈ Set.Ioo (-δ) δ, MDifferentiableAt 𝓘(ℝ, ℝ) I η t) ∧
    γ =ᶠ[nhdsWithin b (Set.Iio b)] (fun t => η (t - b))

omit [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartPhaseVF_orbit_uniqueness_Icc_left
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set (E × E)} (hK_compact : IsCompact K)
    (hK_subset : K ⊆ (interior (extChartAt I α).target) ×ˢ (Set.univ : Set E))
    {a b : ℝ}
    {c₁ c₂ : ℝ → E × E}
    (hc₁_cont : ContinuousOn c₁ (Set.Icc a b))
    (hc₂_cont : ContinuousOn c₂ (Set.Icc a b))
    (hc₁_deriv : ∀ s ∈ Set.Ioc a b,
      HasDerivWithinAt c₁ (chartPhaseVF (I := I) g α (c₁ s)) (Set.Iic s) s)
    (hc₂_deriv : ∀ s ∈ Set.Ioc a b,
      HasDerivWithinAt c₂ (chartPhaseVF (I := I) g α (c₂ s)) (Set.Iic s) s)
    (hc₁_in_K : ∀ s ∈ Set.Ioc a b, c₁ s ∈ K)
    (hc₂_in_K : ∀ s ∈ Set.Ioc a b, c₂ s ∈ K)
    (h_eq_at_b : c₁ b = c₂ b) :
    Set.EqOn c₁ c₂ (Set.Icc a b) := by
  obtain ⟨L, hLip⟩ :=
    chartPhaseVF_lipschitzOnWith_of_compact (I := I) g α hK_compact hK_subset
  exact ODE_solution_unique_of_mem_Icc_left
    (v := fun _ z => chartPhaseVF (I := I) g α z) (s := fun _ => K) (K := L)
    (fun t _ => hLip) hc₁_cont hc₁_deriv hc₁_in_K hc₂_cont hc₂_deriv hc₂_in_K h_eq_at_b

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace M] in
theorem endpointCont_of_lim
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {aL b c : ℝ}
    (y : M)
    (haLb : aL < b)
    (hc_nonneg : 0 ≤ c)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Ioo aL b))
    (hSpeedBound : ∀ τ ∈ Set.Ioo aL b,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ ≤ ENNReal.ofReal c)
    (hSpeedSq : ∀ s ∈ Set.Ioo aL b,
      (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ c ^ 2)
    (_hγ : IsGeodesicOn (I := I) g γ (Set.Ioo aL b))
    (hy_metric : Tendsto γ (nhdsWithin b (Set.Iio b))
      (@nhds M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace y)) :
    HasEndpointContinuation (I := I) g γ b := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hγ_mdiff_on : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Set.Ioo aL b) :=
    hγ_smooth.mdifferentiableOn (by norm_num)
  have hy_mfld : Tendsto γ (𝓝[<] b) (𝓝 y) :=
    tendsto_nhds_of_tendsto_metric_nhds (I := I) (l := 𝓝[<] b) (f := γ) (p := y)
      hy_metric
  set u : ℝ → E := chartCurve (I := I) y γ with hu_def
  have hy_source : y ∈ (chartAt H y).source := mem_chart_source H y
  have hy_ext_source : y ∈ (extChartAt I y).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hy_source
  have hy_target : extChartAt I y y ∈ (extChartAt I y).target :=
    (extChartAt I y).map_source hy_ext_source
  have hy_interior : extChartAt I y y ∈ interior (extChartAt I y).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) y hy_target
  have hu_lim : Tendsto u (𝓝[<] b) (𝓝 (extChartAt I y y)) := by
    have hcont_at : ContinuousAt (extChartAt I y) y := continuousAt_extChartAt (I := I) y
    have := hcont_at.tendsto.comp hy_mfld
    have hchart : (extChartAt I y) ∘ γ = chartCurve (I := I) y γ := by
      rfl
    rw [hchart] at this
    rw [hu_def]
    exact this
  have hsrc_ev : ∀ᶠ s in 𝓝[<] b, γ s ∈ (chartAt H y).source :=
    hy_mfld ((chartAt H y).open_source.mem_nhds hy_source)
  obtain ⟨ε, K₁, S, hε, hS_compact, hS_sub, hbound⟩ :=
    chartVelocity_bound_near_limit (I := I) g y (γ := γ) (a := aL) (b := b) (c := c)
      haLb hc_nonneg hγ_mdiff_on hy_mfld hSpeedSq
  obtain ⟨a₀, ha₀_lt, ha₀_source⟩ :
      ∃ a₀ < b, ∀ s ∈ Set.Ioo a₀ b, γ s ∈ (chartAt H y).source := by
    obtain ⟨U, hU_nhds, hU_sub⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hsrc_ev
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
    refine ⟨b - ρ, by linarith, fun s hs => ?_⟩
    have hs_ball : s ∈ Metric.ball b ρ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact hU_sub ⟨hρ_sub hs_ball, hs.2⟩
  set a : ℝ := max (max (b - ε) a₀) aL with ha_def
  have ha_lt_b : a < b := max_lt (max_lt (by linarith) ha₀_lt) haLb
  have ha_ge_ε : b - ε ≤ a := le_trans (le_max_left _ _) (le_max_left _ _)
  have ha_ge_a₀ : a₀ ≤ a := le_trans (le_max_right _ _) (le_max_left _ _)
  have ha_ge_aL : aL ≤ a := le_max_right _ _
  have hsub_aL : Set.Ioo a b ⊆ Set.Ioo aL b :=
    fun s hs => ⟨lt_of_le_of_lt ha_ge_aL hs.1, hs.2⟩
  have hsrc_on : ∀ s ∈ Set.Ioo a b, γ s ∈ (chartAt H y).source :=
    fun s hs => ha₀_source s ⟨lt_of_le_of_lt ha_ge_a₀ hs.1, hs.2⟩
  have hbound_on : ∀ s ∈ Set.Ioo a b,
      ‖deriv u s‖ ≤ K₁ ∧ u s ∈ S := by
    intro s hs
    have : s ∈ Set.Ioo (b - ε) b := ⟨lt_of_le_of_lt ha_ge_ε hs.1, hs.2⟩
    simpa [hu_def] using hbound s this
  have hγ_contAt : ∀ s ∈ Set.Ioo a b, ContinuousAt γ s := by
    intro s hs
    have hs_Ioo : s ∈ Set.Ioo aL b := hsub_aL hs
    exact ((hγ_smooth.continuousOn).continuousAt (isOpen_Ioo.mem_nhds hs_Ioo))
  have hγ_mdiffAt : ∀ s ∈ Set.Ioo a b, MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := by
    intro s hs
    have hs_Ioo : s ∈ Set.Ioo aL b := hsub_aL hs
    exact (hγ_mdiff_on s hs_Ioo).mdifferentiableAt (isOpen_Ioo.mem_nhds hs_Ioo)
  have hODE_γ : ∀ s ∈ Set.Ioo a b,
      HasDerivAt (deriv u)
        (- chartChristoffelContraction (I := I) g y (deriv u s) (deriv u s) (u s)) s := by
    intro s hs
    have hgeq : HasGeodesicEquationAt (I := I) g γ s := _hγ s (hsub_aL hs)
    simpa [hu_def] using
      hasGeodesicEquationAt_fixedChart_hasDerivAt_velocity (I := I) g y
        (γ := γ) (t := s) (hγ_contAt s hs) (hsrc_on s hs) hgeq
  have hDeriv_γ : ∀ s ∈ Set.Ioo a b, HasDerivAt u (deriv u s) s := by
    intro s hs
    have hφ_mdiff : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y) (γ s) :=
      mdifferentiableAt_extChartAt (I := I) (x := y) (hsrc_on s hs)
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extChartAt I y) ∘ γ) s :=
      hφ_mdiff.comp s (hγ_mdiffAt s hs)
    have hdiff : DifferentiableAt ℝ ((extChartAt I y) ∘ γ) s :=
      hcomp.differentiableAt
    have hchart : (extChartAt I y) ∘ γ = u := by
      rw [hu_def]
      rfl
    rw [← hchart]
    exact hdiff.hasDerivAt
  obtain ⟨wγ, hwγ⟩ :=
    chartVelocity_converges_at_finite_endpoint_Ioo (I := I) g y
      (u := u) (u' := deriv u) (a := a) (b := b) (K₁ := K₁) (S := S)
      ha_lt_b hS_compact hS_sub
      (fun s hs => by simpa [hu_def] using hODE_γ s hs)
      (fun s hs => (hbound_on s hs).1)
      (fun s hs => (hbound_on s hs).2)
  set w : TangentSpace I y :=
    (trivializationAt E (TangentSpace I) y).symmL ℝ y wγ with hw_def
  obtain ⟨η, δ, hδ, hη0, hηcont, hη_mfd, hη_mdiffOn, hη_sourceOn, hη_geo⟩ :=
    exists_isGeodesicOn_Ioo_at_velocity (I := I) g y w
  refine ⟨η, δ, hδ, hη_geo, hη_mdiffOn, ?_⟩
  have hδ_mem0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hη_chartVelocity0 : deriv (chartCurve (I := I) y η) 0 = wγ := by
    have hη0_source : η 0 ∈ (chartAt H y).source := by rw [hη0]; exact hy_source
    have hη_mdiff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I η 0 := hη_mdiffOn 0 hδ_mem0
    have hCC := chartCoord_mfderiv_eq_fderiv_at (I := I) (γ := η) (α := y)
      (s := 0) hη_mdiff0 hη0_source
    have hbase : (η 0) ∈ (trivializationAt E (TangentSpace I) y).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]; exact hη0_source
    have hround :
        ((trivializationAt E (TangentSpace I) y).continuousLinearMapAt ℝ (η 0))
            ((mfderiv 𝓘(ℝ, ℝ) I η 0 : ℝ →L[ℝ] _) (1 : ℝ)) = wγ := by
      rw [hη_mfd, hw_def, hη0]
      exact (trivializationAt E (TangentSpace I) y).continuousLinearMapAt_symmL
        (R := ℝ) (by rw [TangentBundle.trivializationAt_baseSet]; exact hy_source) wγ
    have hderiv_eq : deriv (chartCurve (I := I) y η) 0 =
        (fderiv ℝ ((extChartAt I y) ∘ η) 0 : ℝ →L[ℝ] E) (1 : ℝ) := by
      rw [deriv]; rfl
    rw [hderiv_eq, ← hCC, hround]
  set uη : ℝ → E := chartCurve (I := I) y η with huη_def
  have hη_contOn : ∀ t ∈ Set.Ioo (-δ) δ, ContinuousAt η t :=
    fun t ht => (hη_mdiffOn t ht).continuousAt
  have hDeriv_η : ∀ t ∈ Set.Ioo (-δ) δ, HasDerivAt uη (deriv uη t) t := by
    intro t ht
    have hφ_mdiff : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y) (η t) :=
      mdifferentiableAt_extChartAt (I := I) (x := y) (hη_sourceOn t ht)
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extChartAt I y) ∘ η) t :=
      hφ_mdiff.comp t (hη_mdiffOn t ht)
    have hdiff : DifferentiableAt ℝ ((extChartAt I y) ∘ η) t :=
      hcomp.differentiableAt
    have hchart : (extChartAt I y) ∘ η = uη := by
      rw [huη_def]
      rfl
    rw [← hchart]
    exact hdiff.hasDerivAt
  have hODE_η : ∀ t ∈ Set.Ioo (-δ) δ,
      HasDerivAt (deriv uη)
        (- chartChristoffelContraction (I := I) g y (deriv uη t) (deriv uη t) (uη t)) t := by
    intro t ht
    simpa [huη_def] using
      hasGeodesicEquationAt_fixedChart_hasDerivAt_velocity (I := I) g y
        (γ := η) (t := t) (hη_contOn t ht) (hη_sourceOn t ht) (hη_geo t ht)
  have huη0 : uη 0 = extChartAt I y y := by rw [huη_def, chartCurve_def, hη0]
  have hS_closed : IsClosed S := hS_compact.isClosed
  have hφy_in_S : extChartAt I y y ∈ S := by
    refine hS_closed.mem_of_tendsto hu_lim ?_
    filter_upwards [Ioo_mem_nhdsLT ha_lt_b] with s hs using (hbound_on s hs).2
  have hwγ_norm : ‖wγ‖ ≤ K₁ := by
    refine le_of_tendsto (Tendsto.norm hwγ) ?_
    filter_upwards [Ioo_mem_nhdsLT ha_lt_b] with s hs using (hbound_on s hs).1
  set cγ : ℝ → E × E := fun s => if s < b then (u s, deriv u s)
    else (extChartAt I y y, wγ) with hcγ_def
  set cη : ℝ → E × E := fun s => (uη (s - b), deriv uη (s - b)) with hcη_def
  have hcγ_lt : ∀ s, s < b → cγ s = (u s, deriv u s) := fun s hs => by
    simp only [hcγ_def, ite_eq_left hs]
  have hcγ_b : cγ b = (extChartAt I y y, wγ) := by
    simp only [hcγ_def, ite_eq_right (lt_irrefl b)]
  have hcγ_deriv_open : ∀ s ∈ Set.Ioo a b,
      HasDerivAt cγ (chartPhaseVF (I := I) g y (cγ s)) s := by
    intro s hs
    have heq : cγ =ᶠ[𝓝 s] (fun r => (u r, deriv u r)) := by
      filter_upwards [isOpen_Iio.mem_nhds hs.2] with r hr using hcγ_lt r hr
    have hpair : HasDerivAt (fun r => (u r, deriv u r))
        (deriv u s,
          - chartChristoffelContraction (I := I) g y (deriv u s) (deriv u s) (u s)) s :=
      (hDeriv_γ s hs).prodMk (hODE_γ s hs)
    rw [hcγ_lt s hs.2, chartPhaseVF_mk]
    exact hpair.congr_of_eventuallyEq heq
  set Uγ : ℝ → E := fun s => (cγ s).1 with hUγ_def
  set Vγ : ℝ → E := fun s => (cγ s).2 with hVγ_def
  have hUγ_eq : ∀ s, s < b → Uγ s = u s := fun s hs => by
    simp only [hUγ_def, hcγ_lt s hs]
  have hVγ_eq : ∀ s, s < b → Vγ s = deriv u s := fun s hs => by
    simp only [hVγ_def, hcγ_lt s hs]
  have hUγ_b : Uγ b = extChartAt I y y := by simp only [hUγ_def, hcγ_b]
  have hVγ_b : Vγ b = wγ := by simp only [hVγ_def, hcγ_b]
  have hAccel_lim : Tendsto
      (fun s => - chartChristoffelContraction (I := I) g y (deriv u s) (deriv u s) (u s))
      (𝓝[<] b)
      (𝓝 (- chartChristoffelContraction (I := I) g y wγ wγ (extChartAt I y y))) := by
    have hΓcont := chartChristoffelContraction_continuousOn_prod (I := I) g y
    have hcontAt : ContinuousAt
        (fun p : E × E => chartChristoffelContraction (I := I) g y p.1 p.1 p.2)
        (wγ, extChartAt I y y) :=
      (hΓcont.continuousAt (((isOpen_univ.prod isOpen_interior)).mem_nhds
        ⟨Set.mem_univ _, hy_interior⟩))
    have hpair_lim : Tendsto (fun s => ((deriv u s, u s) : E × E)) (𝓝[<] b)
        (𝓝 (wγ, extChartAt I y y)) := hwγ.prodMk_nhds hu_lim
    exact (hcontAt.tendsto.comp hpair_lim).neg
  have hIoo_nhdsLT : Set.Ioo a b ∈ 𝓝[<] b := Ioo_mem_nhdsLT ha_lt_b
  have hUγ_diffOn : DifferentiableOn ℝ Uγ (Set.Ioo a b) := by
    intro s hs
    refine ((hDeriv_γ s hs).differentiableAt.differentiableWithinAt).congr
      (fun r hr => (hUγ_eq r hr.2)) (hUγ_eq s hs.2)
  have hVγ_diffOn : DifferentiableOn ℝ Vγ (Set.Ioo a b) := by
    intro s hs
    refine ((hODE_γ s hs).differentiableAt.differentiableWithinAt).congr
      (fun r hr => (hVγ_eq r hr.2)) (hVγ_eq s hs.2)
  have hUγ_contAt : ContinuousWithinAt Uγ (Set.Ioo a b) b := by
    have ht : Tendsto Uγ (𝓝[<] b) (𝓝 (extChartAt I y y)) :=
      hu_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (hUγ_eq s hs).symm)
    have : Tendsto Uγ (𝓝[Set.Ioo a b] b) (𝓝 (Uγ b)) := by
      rw [hUγ_b]; exact ht.mono_left (nhdsWithin_mono b (fun s hs => hs.2))
    exact this
  have hVγ_contAt : ContinuousWithinAt Vγ (Set.Ioo a b) b := by
    have ht : Tendsto Vγ (𝓝[<] b) (𝓝 wγ) :=
      hwγ.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (hVγ_eq s hs).symm)
    have : Tendsto Vγ (𝓝[Set.Ioo a b] b) (𝓝 (Vγ b)) := by
      rw [hVγ_b]; exact ht.mono_left (nhdsWithin_mono b (fun s hs => hs.2))
    exact this
  have hderiv_Uγ_lim : Tendsto (fun s => deriv Uγ s) (𝓝[<] b) (𝓝 wγ) := by
    refine hwγ.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have heq : Uγ =ᶠ[𝓝 s] u := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with r hr using hUγ_eq r hr
    exact (heq.deriv_eq).symm
  have hderiv_Vγ_lim : Tendsto (fun s => deriv Vγ s) (𝓝[<] b)
      (𝓝 (- chartChristoffelContraction (I := I) g y wγ wγ (extChartAt I y y))) := by
    refine hAccel_lim.congr' ?_
    filter_upwards [hIoo_nhdsLT] with s hsa
    have heqV : Vγ =ᶠ[𝓝 s] deriv u := by
      filter_upwards [isOpen_Iio.mem_nhds hsa.2] with r hr using hVγ_eq r hr
    rw [heqV.deriv_eq, (hODE_γ s hsa).deriv]
  have hUγ_bderiv : HasDerivWithinAt Uγ wγ (Set.Iic b) b :=
    hasDerivWithinAt_Iic_of_tendsto_deriv hUγ_diffOn hUγ_contAt hIoo_nhdsLT hderiv_Uγ_lim
  have hVγ_bderiv : HasDerivWithinAt Vγ
      (- chartChristoffelContraction (I := I) g y wγ wγ (extChartAt I y y))
      (Set.Iic b) b :=
    hasDerivWithinAt_Iic_of_tendsto_deriv hVγ_diffOn hVγ_contAt hIoo_nhdsLT hderiv_Vγ_lim
  have hcγ_bderiv : HasDerivWithinAt cγ (chartPhaseVF (I := I) g y (cγ b))
      (Set.Iic b) b := by
    have hprod : HasDerivWithinAt cγ
        (wγ, - chartChristoffelContraction (I := I) g y wγ wγ (extChartAt I y y))
        (Set.Iic b) b := hUγ_bderiv.prodMk hVγ_bderiv
    rw [hcγ_b, chartPhaseVF_mk]
    exact hprod
  obtain ⟨R, hR_pos, hR_sub⟩ :=
    Metric.isOpen_iff.mp isOpen_interior _ hy_interior
  set Kset : Set (E × E) :=
    Metric.closedBall (extChartAt I y y) (R / 2) ×ˢ Metric.closedBall (0 : E) (K₁ + 1)
    with hKset_def
  have hKset_compact : IsCompact Kset :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKset_sub : Kset ⊆ (interior (extChartAt I y).target) ×ˢ (Set.univ : Set E) := by
    intro p hp
    refine ⟨hR_sub ?_, Set.mem_univ _⟩
    rw [Metric.mem_ball]
    have := hp.1; rw [Metric.mem_closedBall] at this
    linarith
  have hpair_in_Kset : ((extChartAt I y y, wγ) : E × E) ∈ Kset := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_self]; linarith
    · rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hKset_nhds : Kset ∈ 𝓝 ((extChartAt I y y, wγ) : E × E) := by
    rw [hKset_def, nhds_prod_eq]
    refine Filter.prod_mem_prod (Metric.closedBall_mem_nhds _ (by linarith))
      (Metric.closedBall_mem_nhds_of_mem ?_)
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hcγ_lim : Tendsto cγ (𝓝[<] b) (𝓝 ((extChartAt I y y, wγ) : E × E)) := by
    refine (hu_lim.prodMk_nhds hwγ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (hcγ_lt s hs).symm
  have huη_contAt0 : ContinuousAt uη 0 := (hDeriv_η 0 hδ_mem0).continuousAt
  have hduη_contAt0 : ContinuousAt (deriv uη) 0 := (hODE_η 0 hδ_mem0).continuousAt
  have hshift0 : Tendsto (fun s : ℝ => s - b) (𝓝[<] b) (𝓝 (0 : ℝ)) := by
    have : Tendsto (fun s : ℝ => s - b) (𝓝 b) (𝓝 (0 : ℝ)) := by
      have hc := (continuous_sub_right b).tendsto b
      simpa using hc
    exact this.mono_left nhdsWithin_le_nhds
  have hcη_lim : Tendsto cη (𝓝[<] b) (𝓝 ((extChartAt I y y, wγ) : E × E)) := by
    have hu0 : Tendsto (fun s => uη (s - b)) (𝓝[<] b) (𝓝 (extChartAt I y y)) := by
      have := huη_contAt0.tendsto.comp hshift0
      rwa [huη0] at this
    have hdu0 : Tendsto (fun s => deriv uη (s - b)) (𝓝[<] b) (𝓝 wγ) := by
      have := hduη_contAt0.tendsto.comp hshift0
      rwa [hη_chartVelocity0] at this
    exact hu0.prodMk_nhds hdu0
  have hev_all : ∀ᶠ s in 𝓝[<] b,
      cγ s ∈ Kset ∧ cη s ∈ Kset ∧ (s - b) ∈ Set.Ioo (-δ) δ := by
    have h1 : ∀ᶠ s in 𝓝[<] b, cγ s ∈ Kset := hcγ_lim hKset_nhds
    have h2 : ∀ᶠ s in 𝓝[<] b, cη s ∈ Kset := hcη_lim hKset_nhds
    have h3 : ∀ᶠ s in 𝓝[<] b, (s - b) ∈ Set.Ioo (-δ) δ :=
      hshift0 (isOpen_Ioo.mem_nhds hδ_mem0)
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3 using ⟨hs1, hs2, hs3⟩
  obtain ⟨a', ha'_lt, ha'_all⟩ :
      ∃ a' < b, ∀ s ∈ Set.Ioo a' b,
        cγ s ∈ Kset ∧ cη s ∈ Kset ∧ (s - b) ∈ Set.Ioo (-δ) δ := by
    obtain ⟨U, hU_nhds, hU_sub⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev_all
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
    refine ⟨b - ρ, by linarith, fun s hs => ?_⟩
    have hs_ball : s ∈ Metric.ball b ρ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact hU_sub ⟨hρ_sub hs_ball, hs.2⟩
  set a₁ : ℝ := max a a' with ha₁_def
  have ha₁_lt : a₁ < b := max_lt ha_lt_b ha'_lt
  set a'' : ℝ := (a₁ + b) / 2 with ha''_def
  have ha''_gt_a₁ : a₁ < a'' := by rw [ha''_def]; linarith
  have ha''_lt : a'' < b := by rw [ha''_def]; linarith
  have ha''_gt_a : a < a'' := lt_of_le_of_lt (le_max_left _ _) ha''_gt_a₁
  have ha''_gt_a' : a' < a'' := lt_of_le_of_lt (le_max_right _ _) ha''_gt_a₁
  have hsub_a'' : Set.Ioo a'' b ⊆ Set.Ioo a b :=
    fun s hs => ⟨lt_of_lt_of_le ha''_gt_a hs.1.le, hs.2⟩
  have hsub_a''' : Set.Ioo a'' b ⊆ Set.Ioo a' b :=
    fun s hs => ⟨lt_of_lt_of_le ha''_gt_a' hs.1.le, hs.2⟩
  have hIcc_lt_sub : ∀ s ∈ Set.Icc a'' b, s < b → s ∈ Set.Ioo a b :=
    fun s hs hlt => ⟨lt_of_lt_of_le ha''_gt_a hs.1, hlt⟩
  have hIcc_lt_sub' : ∀ s ∈ Set.Icc a'' b, s < b → s ∈ Set.Ioo a' b :=
    fun s hs hlt => ⟨lt_of_lt_of_le ha''_gt_a' hs.1, hlt⟩
  have hcη_deriv_at : ∀ s : ℝ, (s - b) ∈ Set.Ioo (-δ) δ →
      HasDerivAt cη (chartPhaseVF (I := I) g y (cη s)) s := by
    intro s hsh
    have h1 : HasDerivAt (fun r => uη (r - b)) (deriv uη (s - b)) s :=
      (hDeriv_η (s - b) hsh).comp_sub_const s b
    have h2 : HasDerivAt (fun r => deriv uη (r - b))
        (- chartChristoffelContraction (I := I) g y (deriv uη (s - b)) (deriv uη (s - b))
          (uη (s - b))) s :=
      (hODE_η (s - b) hsh).comp_sub_const s b
    have := h1.prodMk h2
    rw [hcη_def, chartPhaseVF_mk]
    exact this
  have hcη_deriv_open : ∀ s ∈ Set.Ioo a'' b,
      HasDerivAt cη (chartPhaseVF (I := I) g y (cη s)) s :=
    fun s hs => hcη_deriv_at s (ha'_all s (hsub_a''' hs)).2.2
  have hcη_b : cη b = (extChartAt I y y, wγ) := by
    simp only [hcη_def, sub_self, huη0, hη_chartVelocity0]
  have h_eq_at_b : cγ b = cη b := by rw [hcγ_b, hcη_b]
  have hcγ_deriv_Ioc : ∀ s ∈ Set.Ioc a'' b,
      HasDerivWithinAt cγ (chartPhaseVF (I := I) g y (cγ s)) (Set.Iic s) s := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact (hcγ_deriv_open s (hsub_a'' ⟨hs.1, hlt⟩)).hasDerivWithinAt
    · rw [heq]; exact hcγ_bderiv
  have hcη_deriv_Ioc : ∀ s ∈ Set.Ioc a'' b,
      HasDerivWithinAt cη (chartPhaseVF (I := I) g y (cη s)) (Set.Iic s) s := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact (hcη_deriv_open s ⟨hs.1, hlt⟩).hasDerivWithinAt
    · rw [heq]
      exact (hcη_deriv_at b (by rw [sub_self]; exact hδ_mem0)).hasDerivWithinAt
  have hContAt_b : ∀ (cf : ℝ → E × E) (L : E × E), cf b = L →
      Tendsto cf (𝓝[<] b) (𝓝 L) → ContinuousWithinAt cf (Set.Icc a'' b) b := by
    intro cf L hval hlim
    have hIic : Tendsto cf (𝓝[Set.Iic b] b) (𝓝 L) := by
      rw [show Set.Iic b = Set.Iio b ∪ {b} from (Set.Iio_union_right).symm,
        nhdsWithin_union, Filter.tendsto_sup]
      refine ⟨hlim, ?_⟩
      rw [nhdsWithin_singleton, Filter.tendsto_pure_left]
      intro s hs; rw [hval]; exact mem_of_mem_nhds hs
    have hmono : Tendsto cf (𝓝[Set.Icc a'' b] b) (𝓝 L) :=
      hIic.mono_left (nhdsWithin_mono b (fun s hs => hs.2))
    change Tendsto cf (𝓝[Set.Icc a'' b] b) (𝓝 (cf b))
    rw [hval]; exact hmono
  have hcγ_contOn : ContinuousOn cγ (Set.Icc a'' b) := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact ((hcγ_deriv_open s (hIcc_lt_sub s hs hlt)).continuousAt).continuousWithinAt
    · rw [show s = b from heq]
      exact hContAt_b cγ (extChartAt I y y, wγ) hcγ_b hcγ_lim
  have hcη_contOn : ContinuousOn cη (Set.Icc a'' b) := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact ((hcη_deriv_at s
      (ha'_all s (hIcc_lt_sub' s hs hlt)).2.2).continuousAt).continuousWithinAt
    · rw [show s = b from heq]
      exact hContAt_b cη (extChartAt I y y, wγ) hcη_b hcη_lim
  have hcγ_in_K : ∀ s ∈ Set.Ioc a'' b, cγ s ∈ Kset := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact (ha'_all s (hsub_a''' ⟨hs.1, hlt⟩)).1
    · subst heq; rw [hcγ_b]; exact hpair_in_Kset
  have hcη_in_K : ∀ s ∈ Set.Ioc a'' b, cη s ∈ Kset := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact (ha'_all s (hsub_a''' ⟨hs.1, hlt⟩)).2.1
    · subst heq; rw [hcη_b]; exact hpair_in_Kset
  have hEqOn : Set.EqOn cγ cη (Set.Icc a'' b) :=
    chartPhaseVF_orbit_uniqueness_Icc_left (I := I) g y hKset_compact hKset_sub
      hcγ_contOn hcη_contOn hcγ_deriv_Ioc hcη_deriv_Ioc hcγ_in_K hcη_in_K h_eq_at_b
  refine Filter.eventually_of_mem (U := Set.Ioo a'' b) (Ioo_mem_nhdsLT ha''_lt) ?_
  intro s hs
  have hs_Icc : s ∈ Set.Icc a'' b := ⟨hs.1.le, hs.2.le⟩
  have hpair_eq : cγ s = cη s := hEqOn hs_Icc
  have hfst : u s = uη (s - b) := by
    have : (cγ s).1 = (cη s).1 := by rw [hpair_eq]
    rwa [hcγ_lt s hs.2, hcη_def] at this
  have hγ_source_s : γ s ∈ (chartAt H y).source := hsrc_on s (hsub_a'' hs)
  have hη_source_s : η (s - b) ∈ (chartAt H y).source :=
    hη_sourceOn (s - b) (ha'_all s (hsub_a''' hs)).2.2
  have hγ_ext_source : γ s ∈ (extChartAt I y).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hγ_source_s
  have hη_ext_source : η (s - b) ∈ (extChartAt I y).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hη_source_s
  have hround_γ : (extChartAt I y).symm (extChartAt I y (γ s)) = γ s :=
    (extChartAt I y).left_inv hγ_ext_source
  have hround_η : (extChartAt I y).symm (extChartAt I y (η (s - b))) = η (s - b) :=
    (extChartAt I y).left_inv hη_ext_source
  have hu_s : u s = extChartAt I y (γ s) := by rw [hu_def, chartCurve_def]
  have huη_s : uη (s - b) = extChartAt I y (η (s - b)) := by rw [huη_def, chartCurve_def]
  calc γ s = (extChartAt I y).symm (extChartAt I y (γ s)) := hround_γ.symm
    _ = (extChartAt I y).symm (u s) := by rw [hu_s]
    _ = (extChartAt I y).symm (uη (s - b)) := by rw [hfst]
    _ = (extChartAt I y).symm (extChartAt I y (η (s - b))) := by rw [huη_s]
    _ = η (s - b) := hround_η

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem hasEndpointContinuation_of_complete
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {aL b c : ℝ}
    (haLb : aL < b)
    (hc_nonneg : 0 ≤ c)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Ioo aL b))
    (hSpeedBound : ∀ τ ∈ Set.Ioo aL b,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ ≤ ENNReal.ofReal c)
    (hSpeedSq : ∀ s ∈ Set.Ioo aL b,
      (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ c ^ 2)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Ioo aL b)) :
    HasEndpointContinuation (I := I) g γ b := by
  obtain ⟨y, hy_metric⟩ :=
    exists_curve_limit_of_bounded_speed (I := I) (γ := γ) (a := aL) (b := b) (c := c)
      haLb hc_nonneg hγ_smooth hSpeedBound
  exact endpointCont_of_lim (I := I) g y haLb hc_nonneg hγ_smooth hSpeedBound
    hSpeedSq hγ hy_metric

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace M] in
theorem endpointCont_compact
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {aL b c : ℝ} {K : Set M}
    (haLb : aL < b)
    (hc_nonneg : 0 ≤ c)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Ioo aL b))
    (hSpeedBound : ∀ τ ∈ Set.Ioo aL b,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ ≤ ENNReal.ofReal c)
    (hSpeedSq : ∀ s ∈ Set.Ioo aL b,
      (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ c ^ 2)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Ioo aL b))
    (hK : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace K)
    (hγK : ∀ᶠ t in nhdsWithin b (Set.Iio b), γ t ∈ K) :
    HasEndpointContinuation (I := I) g γ b := by
  obtain ⟨y, _hyK, hy_metric⟩ :=
    curve_lim_of_compact (I := I) (γ := γ) (a := aL) (b := b) (c := c)
      haLb hc_nonneg hγ_smooth hSpeedBound hK hγK
  exact endpointCont_of_lim (I := I) g y haLb hc_nonneg hγ_smooth hSpeedBound
    hSpeedSq hγ hy_metric

end HopfRinow
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/HopfRinow/EndpointContinuation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/HopfRinow/Basic.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace HopfRinow

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

section GeodesicCompleteness

open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.MFDerivAlongCurve
open DifferentialGeometry.Integral.DivergenceTheorem

variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicOn_Iio_extend
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {b : ℝ}
    (hγ : IsGeodesicOn (I := I) g γ (Set.Iio b))
    (hcont : HasEndpointContinuation (I := I) g γ b) :
    ∃ (γ' : ℝ → M) (b' : ℝ), b < b' ∧
      IsGeodesicOn (I := I) g γ' (Set.Iio b') ∧
      (∀ t < b, γ' t = γ t) := by
  obtain ⟨η, δ, hδ, hη, _hη_mdiff, hmatch⟩ := hcont
  obtain ⟨γ', hgeo', hagree⟩ :=
    isGeodesicOn_extends_past_finite_endpoint (I := I) g hδ hγ hη hmatch
  exact ⟨γ', b + δ, by linarith, hgeo', hagree⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
 [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem hasGeodesicEquationAt_congr_of_eventuallyEq
    {g : SmoothRiemannianMetric I M} {γ γ' : ℝ → M} {t : ℝ}
    (heq : γ =ᶠ[nhds t] γ') (h : HasGeodesicEquationAt (I := I) g γ' t) :
    HasGeodesicEquationAt (I := I) g γ t := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact HasGeodesicEquationAt.congr_of_eventuallyEq_at (I := I) (g := g)
    (heq.eq_of_nhds) heq h

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicOn_Ici_of_endpointContinuation
    (g : SmoothRiemannianMetric I M) {γ₀ : ℝ → M} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hγ₀ : IsGeodesicOn (I := I) g γ₀ (Set.Iio b₀))
    (hcont : ∀ (γ : ℝ → M) (b : ℝ), 0 < b →
      IsGeodesicOn (I := I) g γ (Set.Iio b) →
      (∀ t < b₀, t < b → γ t = γ₀ t) →
      HasEndpointContinuation (I := I) g γ b) :
    ∃ γ : ℝ → M,
      IsGeodesicOn (I := I) g γ (Set.Ici (0 : ℝ)) ∧
      (∀ t, t < b₀ → γ t = γ₀ t) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Good : (ℝ × (ℝ → M)) → Prop := fun br =>
    b₀ ≤ br.1 ∧ IsGeodesicOn (I := I) g br.2 (Set.Iio br.1) ∧
      (∀ t < b₀, br.2 t = γ₀ t)
  let Rec := {br : ℝ × (ℝ → M) // Good br}
  let R : Rec → Rec → Prop := fun a a' =>
    a.1.1 ≤ a'.1.1 ∧ (∀ t < a.1.1, a'.1.2 t = a.1.2 t)
  have hGood_r₀ : Good (b₀, γ₀) := ⟨le_refl _, hγ₀, fun t _ => rfl⟩
  let r₀ : Rec := ⟨(b₀, γ₀), hGood_r₀⟩
  have hchain0 : IsChain R {r₀} := by
    intro a ha b hb hab
    rw [Set.mem_singleton_iff] at ha hb; exact absurd (ha.trans hb.symm) hab
  obtain ⟨Mc, hMc_max, hMc_sub⟩ := hchain0.exists_maxChain
  have hr₀_mem : r₀ ∈ Mc := hMc_sub (Set.mem_singleton _)
  have hMc_chain : IsChain R Mc := hMc_max.1
  have hconsist : ∀ a ∈ Mc, ∀ a' ∈ Mc, ∀ t, t < a.1.1 → t < a'.1.1 →
      a.1.2 t = a'.1.2 t := by
    intro a ha a' ha' t hta hta'
    rcases eq_or_ne a a' with rfl | hne
    · rfl
    · rcases hMc_chain ha ha' hne with hR | hR
      · exact (hR.2 t hta).symm
      · exact hR.2 t hta'
  let Γ : ℝ → M := fun t =>
    if h : ∃ a : Rec, a ∈ Mc ∧ t < a.1.1 then (h.choose.1.2 t) else γ₀ t
  have hΓ_val : ∀ a ∈ Mc, ∀ t, t < a.1.1 → Γ t = a.1.2 t := by
    intro a ha t hta
    have hex : ∃ a : Rec, a ∈ Mc ∧ t < a.1.1 := ⟨a, ha, hta⟩
    change (if h : ∃ a : Rec, a ∈ Mc ∧ t < a.1.1 then (h.choose.1.2 t)
      else γ₀ t) = a.1.2 t
    rw [dite_eq_left hex]
    obtain ⟨hb_mem, hb_lt⟩ := hex.choose_spec
    exact hconsist _ hb_mem a ha t hb_lt hta
  have hΓ_agree : ∀ t, t < b₀ → Γ t = γ₀ t := by
    intro t ht
    have := hΓ_val r₀ hr₀_mem t ht
    simpa [r₀] using this
  have hΓ_geo_at : ∀ a ∈ Mc, ∀ t, t < a.1.1 →
      HasGeodesicEquationAt (I := I) g Γ t := by
    intro a ha t hta
    have hIio_nhds : Set.Iio a.1.1 ∈ 𝓝 t := isOpen_Iio.mem_nhds hta
    have heq : Γ =ᶠ[𝓝 t] a.1.2 := by
      filter_upwards [hIio_nhds] with s hs
      exact hΓ_val a ha s hs
    exact hasGeodesicEquationAt_congr_of_eventuallyEq (g := g) heq (a.2.2.1 t hta)
  let S : Set ℝ := (fun a : Rec => a.1.1) '' Mc
  have hS_ne : S.Nonempty := ⟨b₀, ⟨r₀, hr₀_mem, rfl⟩⟩
  by_cases hbdd : BddAbove S
  · exfalso
    let s := sSup S
    have hb₀_le_s : b₀ ≤ s := le_csSup hbdd ⟨r₀, hr₀_mem, rfl⟩
    have hs_pos : 0 < s := lt_of_lt_of_le hb₀ hb₀_le_s
    have hΓ_geo_Iios : IsGeodesicOn (I := I) g Γ (Set.Iio s) := by
      intro t ht
      obtain ⟨b, hbS, htb⟩ := exists_lt_of_lt_csSup hS_ne ht
      obtain ⟨a, ha, hab⟩ := hbS
      exact hΓ_geo_at a ha t (lt_of_lt_of_eq htb hab.symm)
    have hagree_s : ∀ t < b₀, t < s → Γ t = γ₀ t := fun t ht _ => hΓ_agree t ht
    have hcont_s : HasEndpointContinuation (I := I) g Γ s :=
      hcont Γ s hs_pos hΓ_geo_Iios hagree_s
    obtain ⟨Γ', s', hss', hΓ'_geo, hΓ'_agree⟩ :=
      isGeodesicOn_Iio_extend (I := I) g hΓ_geo_Iios hcont_s
    have hGood' : Good (s', Γ') := by
      refine ⟨le_trans hb₀_le_s hss'.le, hΓ'_geo, ?_⟩
      intro t ht
      have ht_s : t < s := lt_of_lt_of_le ht hb₀_le_s
      change Γ' t = γ₀ t
      rw [hΓ'_agree t ht_s]; exact hΓ_agree t ht
    let r' : Rec := ⟨(s', Γ'), hGood'⟩
    have hr'_notMem : r' ∉ Mc := by
      intro hmem
      have hmemS : s' ∈ S := ⟨r', hmem, rfl⟩
      exact absurd (le_csSup hbdd hmemS) (not_le.mpr hss')
    have hchain' : IsChain R (insert r' Mc) := by
      refine hMc_chain.insert ?_
      intro a ha _
      right
      have ha_mem_S : a.1.1 ∈ S := ⟨a, ha, rfl⟩
      have ha_le_s : a.1.1 ≤ s := le_csSup hbdd ha_mem_S
      refine ⟨?_, ?_⟩
      · change a.1.1 ≤ s'
        exact le_trans ha_le_s hss'.le
      · intro t hta
        have ht_s : t < s := lt_of_lt_of_le hta ha_le_s
        change Γ' t = a.1.2 t
        rw [hΓ'_agree t ht_s]; exact hΓ_val a ha t hta
    have heq_chain : Mc = insert r' Mc :=
      hMc_max.2 hchain' (Set.subset_insert _ _)
    exact hr'_notMem (heq_chain ▸ Set.mem_insert _ _)
  · refine ⟨Γ, ?_, hΓ_agree⟩
    intro t _
    rw [not_bddAbove_iff] at hbdd
    obtain ⟨b, hbS, htb⟩ := hbdd t
    obtain ⟨a, ha, hab⟩ := hbS
    exact hΓ_geo_at a ha t (lt_of_lt_of_eq htb hab.symm)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
theorem chartCurve_contDiffAt_one_of_isGeodesicOn
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hs : IsOpen s) (ht : t ∈ s)
    (hγ : IsGeodesicOn (I := I) g γ s) (hcont : ContinuousOn γ s) :
    ContDiffAt ℝ 1 (chartCurve (I := I) (γ t) γ) t := by
  classical
  set α : M := γ t with hα_def
  set u : ℝ → E := chartCurve (I := I) α γ with hu_def
  have hα_source : α ∈ (chartAt H α).source := mem_chart_source H α
  have hcontAt_t : ContinuousAt γ t :=
    hcont.continuousAt (hs.mem_nhds ht)
  have hsrc_nhds : (fun s' => γ s') ⁻¹' (chartAt H α).source ∈ 𝓝 t := by
    have : α ∈ (chartAt H α).source := hα_source
    exact hcontAt_t.preimage_mem_nhds
      ((chartAt H α).open_source.mem_nhds (by rw [hα_def] at this ⊢; exact this))
  obtain ⟨V, hV_nhds, hV_source⟩ := Filter.eventually_iff_exists_mem.mp
    (Filter.eventually_of_mem hsrc_nhds (fun _ h => h))
  set W : Set ℝ := V ∩ s with hW_def
  have hW_nhds : W ∈ 𝓝 t := Filter.inter_mem hV_nhds (hs.mem_nhds ht)
  have hW_source : ∀ s' ∈ W, γ s' ∈ (chartAt H α).source := fun s' hs' => hV_source s' hs'.1
  have hW_geo : ∀ s' ∈ W, HasGeodesicEquationAt (I := I) g γ s' :=
    fun s' hs' => hγ s' hs'.2
  have hW_contAt : ∀ s' ∈ W, ContinuousAt γ s' :=
    fun s' hs' => hcont.continuousAt (hs.mem_nhds hs'.2)
  have hODE : ∀ s' ∈ W,
      HasDerivAt (deriv u)
        (- chartChristoffelContraction (I := I) g α (deriv u s') (deriv u s') (u s')) s' := by
    intro s' hs'
    simpa [hu_def] using
      hasGeodesicEquationAt_fixedChart_hasDerivAt_velocity (I := I) g α
        (γ := γ) (t := s') (hW_contAt s' hs') (hW_source s' hs') (hW_geo s' hs')
  obtain ⟨W', hW'_sub, hW'_open, hW'_mem⟩ := mem_nhds_iff.mp hW_nhds
  have hderiv_diffOn : ∀ s' ∈ W', DifferentiableAt ℝ (deriv u) s' :=
    fun s' hs' => (hODE s' (hW'_sub hs')).differentiableAt
  have hderiv_contOn : ContinuousOn (deriv u) W' :=
    fun s' hs' => (hderiv_diffOn s' hs').continuousAt.continuousWithinAt
  rw [contDiffAt_one_iff]
  refine ⟨fun s' => ContinuousLinearMap.toSpanSingleton ℝ (deriv u s'), W',
    hW'_open.mem_nhds hW'_mem, ?_, ?_⟩
  · have hCLE : Continuous
        (fun w : E => (ContinuousLinearMap.toSpanSingleton ℝ w : ℝ →L[ℝ] E)) :=
      ContinuousLinearMap.toSpanSingletonCLE.continuous
    exact hCLE.comp_continuousOn hderiv_contOn
  · intro s' hs'
    have hcont_s' : ContinuousAt γ s' := hW_contAt s' (hW'_sub hs')
    have hsrc_s' : γ s' ∈ (chartAt H (γ t)).source := hW_source s' (hW'_sub hs')
    have hu_ev' : ∀ᶠ r in 𝓝 s', HasDerivAt u (deriv u r) r := by
      simpa [hu_def] using
        hasGeodesicEquationAt_fixedChart_eventually_hasDerivAt (I := I) g α
          (γ := γ) (t := s') hcont_s' (by rw [hα_def]; exact hsrc_s')
          (hW_geo s' (hW'_sub hs'))
    exact hu_ev'.self_of_nhds.hasFDerivAt

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
theorem isGeodesicOn_contMDiffAt_one
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {s : Set ℝ} {t : ℝ}
    (hs : IsOpen s) (ht : t ∈ s)
    (hγ : IsGeodesicOn (I := I) g γ s) (hcont : ContinuousOn γ s) :
    ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t := by
  classical
  set α : M := γ t with hα_def
  set u : ℝ → E := chartCurve (I := I) α γ with hu_def
  have hu_cd : ContDiffAt ℝ 1 u t :=
    chartCurve_contDiffAt_one_of_isGeodesicOn (I := I) g hs ht hγ hcont
  have hu_cmd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 u t := hu_cd.contMDiffAt
  have hα_source : α ∈ (chartAt H α).source := mem_chart_source H α
  have hα_ext_source : α ∈ (extChartAt I α).source := by
    rw [extChartAt_source]; exact hα_source
  have hut_eq : u t = extChartAt I α α := by
    rw [hu_def, chartCurve_def, hα_def]
  have hut_target : u t ∈ (extChartAt I α).target := by
    rw [hut_eq]; exact (extChartAt I α).map_source hα_ext_source
  have htarget_nhds : (extChartAt I α).target ∈ 𝓝 (u t) := by
    have hut_int : u t ∈ interior (extChartAt I α).target := by
      rw [hut_eq]
      exact extChartAt_target_subset_interior_of_boundaryless (I := I) α
        ((extChartAt I α).map_source hα_ext_source)
    exact mem_nhds_iff.mpr ⟨interior (extChartAt I α).target, interior_subset,
      isOpen_interior, hut_int⟩
  have hsymm_within : ContMDiffWithinAt 𝓘(ℝ, E) I 1
      (extChartAt I α).symm (extChartAt I α).target (u t) :=
    contMDiffWithinAt_extChartAt_symm_target (I := I) α hut_target
  have hsymm_at : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I α).symm (u t) :=
    hsymm_within.contMDiffAt htarget_nhds
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) I 1 ((extChartAt I α).symm ∘ u) t :=
    hsymm_at.comp t hu_cmd
  have hcontAt_t : ContinuousAt γ t := hcont.continuousAt (hs.mem_nhds ht)
  have hsrc_nhds : (fun s' => γ s') ⁻¹' (chartAt H α).source ∈ 𝓝 t :=
    hcontAt_t.preimage_mem_nhds ((chartAt H α).open_source.mem_nhds hα_source)
  have heq : ((extChartAt I α).symm ∘ u) =ᶠ[𝓝 t] γ := by
    filter_upwards [hsrc_nhds] with s' hs'
    have hs'_ext : γ s' ∈ (extChartAt I α).source := by
      rw [extChartAt_source]; exact hs'
    change (extChartAt I α).symm (u s') = γ s'
    rw [hu_def, chartCurve_def]
    exact (extChartAt I α).left_inv hs'_ext
  exact hcomp.congr_of_eventuallyEq heq.symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] in
theorem isGeodesicOn_contMDiffOn_one
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {s : Set ℝ}
    (hs : IsOpen s)
    (hγ : IsGeodesicOn (I := I) g γ s) (hcont : ContinuousOn γ s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ s := fun _t ht =>
  (isGeodesicOn_contMDiffAt_one (I := I) g hs ht hγ hcont).contMDiffWithinAt

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem isGeodesicOn_Ici_of_complete
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) {γ₀ : ℝ → M} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hγ₀ : IsGeodesicOn (I := I) g γ₀ (Set.Iio b₀))
    (hreg : ∀ (γ : ℝ → M) (b : ℝ), 0 < b →
      IsGeodesicOn (I := I) g γ (Set.Iio b) →
      (∀ t < b₀, t < b → γ t = γ₀ t) →
      ∃ c : ℝ, 0 ≤ c ∧
        ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Iio b) ∧
        (∀ τ ∈ Set.Iio b,
          ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ ≤ ENNReal.ofReal c) ∧
        (∀ s ∈ Set.Iio b,
          (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)
              (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ c ^ 2)) :
    ∃ γ : ℝ → M,
      IsGeodesicOn (I := I) g γ (Set.Ici (0 : ℝ)) ∧
      (∀ t, t < b₀ → γ t = γ₀ t) := by
  refine isGeodesicOn_Ici_of_endpointContinuation (I := I) g hb₀ hγ₀ ?_
  intro γ b hb hγ hagree
  obtain ⟨c, hc_nonneg, hγ_smooth, hSpeedBound, hSpeedSq⟩ := hreg γ b hb hγ hagree
  have hsub : Set.Ioo (b - 1) b ⊆ Set.Iio b := fun s hs => hs.2
  exact hasEndpointContinuation_of_complete (I := I) g (by linarith : b - 1 < b)
    hc_nonneg (hγ_smooth.mono hsub) (fun τ hτ => hSpeedBound τ (hsub hτ))
    (fun s hs => hSpeedSq s (hsub hs)) (hγ.mono hsub)

omit [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem isGeodesicOn_Ioo_extend
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {a₀ b : ℝ} (ha₀b : a₀ < b)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Ioo a₀ b))
    (hγ_cont : ContinuousOn γ (Set.Ioo a₀ b))
    (hcont : HasEndpointContinuation (I := I) g γ b) :
    ∃ (γ' : ℝ → M) (b' : ℝ), b < b' ∧
      IsGeodesicOn (I := I) g γ' (Set.Ioo a₀ b') ∧
      ContinuousOn γ' (Set.Ioo a₀ b') ∧
      (∀ t < b, γ' t = γ t) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨η, δ, hδ, hη, hη_mdiff, hmatch⟩ := hcont
  set G : ℝ → M := fun t => if t < b then γ t else η (t - b) with hG_def
  have hη_cont : ContinuousOn η (Set.Ioo (-δ) δ) :=
    fun t ht => (hη_mdiff t ht).continuousAt.continuousWithinAt
  have hηb_cont : ContinuousOn (fun t => η (t - b)) (Set.Ioo (b - δ) (b + δ)) := by
    have hshift : ContinuousOn (fun t : ℝ => t - b) (Set.Ioo (b - δ) (b + δ)) :=
      (continuous_sub_right b).continuousOn
    have hmaps : Set.MapsTo (fun t : ℝ => t - b) (Set.Ioo (b - δ) (b + δ))
        (Set.Ioo (-δ) δ) := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hη_cont.comp hshift hmaps
  have hG_cont : ContinuousOn G (Set.Ioo a₀ (b + δ)) := by
    intro t ht
    rcases lt_trichotomy t b with hlt | heq | hgt
    · have htγ : t ∈ Set.Ioo a₀ b := ⟨ht.1, hlt⟩
      have hGγ : G =ᶠ[𝓝[Set.Ioo a₀ (b + δ)] t] γ := by
        have hnhds : Set.Iio b ∈ 𝓝 t := isOpen_Iio.mem_nhds hlt
        filter_upwards [nhdsWithin_le_nhds hnhds] with s hs
        simp only [hG_def, ite_eq_left (mem_Iio.mp hs)]
      have hγ_at : ContinuousWithinAt γ (Set.Ioo a₀ (b + δ)) t := by
        refine (hγ_cont t htγ).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds htγ)
      refine hγ_at.congr_of_eventuallyEq hGγ ?_
      simp only [hG_def, ite_eq_left hlt]
    · subst heq
      have hG_eq_ηb : G =ᶠ[𝓝[Set.Ioo a₀ (t + δ)] t] (fun s => η (s - t)) := by
        rw [eventuallyEq_nhdsWithin_iff]
        have hleft : ∀ᶠ s in 𝓝[<] t, G s = η (s - t) := by
          have hmatch' : γ =ᶠ[𝓝[<] t] (fun s => η (s - t)) := hmatch
          have hGγ : G =ᶠ[𝓝[<] t] γ := by
            filter_upwards [self_mem_nhdsWithin] with s hs
            simp only [hG_def, ite_eq_left (mem_Iio.mp hs)]
          exact hGγ.trans hmatch'
        have hright : ∀ᶠ s in 𝓝[≥] t, G s = η (s - t) := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          simp only [hG_def, ite_eq_right (not_lt.mpr (mem_Ici.mp hs))]
        have hfull : G =ᶠ[𝓝 t] (fun s => η (s - t)) := by
          rw [← nhdsLT_sup_nhdsGE t, Filter.EventuallyEq, eventually_sup]
          exact ⟨hleft, hright⟩
        filter_upwards [hfull] with s hs _ using hs
      have hηb_at : ContinuousWithinAt (fun s => η (s - t)) (Set.Ioo a₀ (t + δ)) t := by
        have htmem : t ∈ Set.Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
        refine (hηb_cont t htmem).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds htmem)
      refine hηb_at.congr_of_eventuallyEq hG_eq_ηb ?_
      simp only [hG_def, ite_eq_right (lt_irrefl t), sub_self]
    · have htηb : t ∈ Set.Ioo (b - δ) (b + δ) := ⟨by linarith, ht.2⟩
      have hGηb : G =ᶠ[𝓝[Set.Ioo a₀ (b + δ)] t] (fun s => η (s - b)) := by
        have hnhds : Set.Ioi b ∈ 𝓝 t := isOpen_Ioi.mem_nhds hgt
        filter_upwards [nhdsWithin_le_nhds hnhds] with s hs
        simp only [hG_def, ite_eq_right (not_lt.mpr (le_of_lt (mem_Ioi.mp hs)))]
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hGηb ?_
      · refine (hηb_cont t htηb).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds htηb)
      · simp only [hG_def, ite_eq_right (not_lt.mpr (le_of_lt hgt))]
  refine ⟨G, b + δ, by linarith,
    Geodesic.isGeodesicOn_glue_at_limit_Ioo (I := I) g hδ ha₀b hγ hη hmatch,
    hG_cont, ?_⟩
  intro t ht
  simp only [hG_def, ite_eq_left ht]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompleteSpace M] in
theorem geo_Ioo_extend_compact
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {a b c : ℝ} {K : Set M}
    (hab : a < b) (hc_nonneg : 0 ≤ c)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Ioo a b))
    (hSpeedBound : ∀ τ ∈ Set.Ioo a b,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ τ (1 : ℝ)‖ₑ ≤ ENNReal.ofReal c)
    (hSpeedSq : ∀ s ∈ Set.Ioo a b,
      (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ c ^ 2)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Ioo a b))
    (hK : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace K)
    (hγK : ∀ᶠ t in nhdsWithin b (Set.Iio b), γ t ∈ K) :
    ∃ (γ' : ℝ → M) (b' : ℝ), b < b' ∧
      IsGeodesicOn (I := I) g γ' (Set.Ioo a b') ∧
      ContinuousOn γ' (Set.Ioo a b') ∧
      (∀ t < b, γ' t = γ t) := by
  refine isGeodesicOn_Ioo_extend (I := I) g hab hγ hγ_smooth.continuousOn ?_
  exact endpointCont_compact (I := I) g hab hc_nonneg hγ_smooth hSpeedBound
    hSpeedSq hγ hK hγK

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] [I.Boundaryless] in
theorem isGeodesicOn_Ioi_of_endpointContinuation
    (g : SmoothRiemannianMetric I M) {γ₀ : ℝ → M} {a₀ b₀ : ℝ}
    (ha₀ : a₀ < 0) (hb₀ : 0 < b₀)
    (hγ₀ : IsGeodesicOn (I := I) g γ₀ (Set.Ioo a₀ b₀))
    (hγ₀_cont : ContinuousOn γ₀ (Set.Ioo a₀ b₀))
    (hcont : ∀ (γ : ℝ → M) (b : ℝ), 0 < b →
      IsGeodesicOn (I := I) g γ (Set.Ioo a₀ b) →
      ContinuousOn γ (Set.Ioo a₀ b) →
      (∀ t < b₀, t < b → γ t = γ₀ t) →
      HasEndpointContinuation (I := I) g γ b) :
    ∃ γ : ℝ → M,
      IsGeodesicOn (I := I) g γ (Set.Ioi a₀) ∧
      ContinuousOn γ (Set.Ioi a₀) ∧
      (∀ t, t < b₀ → γ t = γ₀ t) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have ha₀b₀ : a₀ < b₀ := lt_trans ha₀ hb₀
  let Good : (ℝ × (ℝ → M)) → Prop := fun br =>
    b₀ ≤ br.1 ∧ IsGeodesicOn (I := I) g br.2 (Set.Ioo a₀ br.1) ∧
      ContinuousOn br.2 (Set.Ioo a₀ br.1) ∧
      (∀ t < b₀, br.2 t = γ₀ t)
  let Rec := {br : ℝ × (ℝ → M) // Good br}
  let R : Rec → Rec → Prop := fun a a' =>
    a.1.1 ≤ a'.1.1 ∧ (∀ t < a.1.1, a'.1.2 t = a.1.2 t)
  have hGood_r₀ : Good (b₀, γ₀) := ⟨le_refl _, hγ₀, hγ₀_cont, fun t _ => rfl⟩
  let r₀ : Rec := ⟨(b₀, γ₀), hGood_r₀⟩
  have hchain0 : IsChain R {r₀} := by
    intro a ha b hb hab
    rw [Set.mem_singleton_iff] at ha hb; exact absurd (ha.trans hb.symm) hab
  obtain ⟨Mc, hMc_max, hMc_sub⟩ := hchain0.exists_maxChain
  have hr₀_mem : r₀ ∈ Mc := hMc_sub (Set.mem_singleton _)
  have hMc_chain : IsChain R Mc := hMc_max.1
  have hconsist : ∀ a ∈ Mc, ∀ a' ∈ Mc, ∀ t, t < a.1.1 → t < a'.1.1 →
      a.1.2 t = a'.1.2 t := by
    intro a ha a' ha' t hta hta'
    rcases eq_or_ne a a' with rfl | hne
    · rfl
    · rcases hMc_chain ha ha' hne with hR | hR
      · exact (hR.2 t hta).symm
      · exact hR.2 t hta'
  let Γ : ℝ → M := fun t =>
    if h : ∃ a : Rec, a ∈ Mc ∧ t < a.1.1 then (h.choose.1.2 t) else γ₀ t
  have hΓ_val : ∀ a ∈ Mc, ∀ t, t < a.1.1 → Γ t = a.1.2 t := by
    intro a ha t hta
    have hex : ∃ a : Rec, a ∈ Mc ∧ t < a.1.1 := ⟨a, ha, hta⟩
    change (if h : ∃ a : Rec, a ∈ Mc ∧ t < a.1.1 then (h.choose.1.2 t)
      else γ₀ t) = a.1.2 t
    rw [dite_eq_left hex]
    obtain ⟨hb_mem, hb_lt⟩ := hex.choose_spec
    exact hconsist _ hb_mem a ha t hb_lt hta
  have hΓ_agree : ∀ t, t < b₀ → Γ t = γ₀ t := by
    intro t ht
    have := hΓ_val r₀ hr₀_mem t ht
    simpa [r₀] using this
  have hΓ_geo_at : ∀ a ∈ Mc, ∀ t, a₀ < t → t < a.1.1 →
      HasGeodesicEquationAt (I := I) g Γ t := by
    intro a ha t hta_lo hta
    have hIoo_nhds : Set.Ioo a₀ a.1.1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨hta_lo, hta⟩
    have heq : Γ =ᶠ[𝓝 t] a.1.2 := by
      filter_upwards [hIoo_nhds] with s hs
      exact hΓ_val a ha s hs.2
    exact hasGeodesicEquationAt_congr_of_eventuallyEq (g := g) heq
      (a.2.2.1 t ⟨hta_lo, hta⟩)
  have hΓ_cont_at : ∀ a ∈ Mc, ∀ t, a₀ < t → t < a.1.1 →
      ContinuousWithinAt Γ (Set.Ioi a₀) t := by
    intro a ha t hta_lo hta
    have htmem : t ∈ Set.Ioo a₀ a.1.1 := ⟨hta_lo, hta⟩
    have heq : Γ =ᶠ[𝓝[Set.Ioi a₀] t] a.1.2 := by
      have hnhds : Set.Iio a.1.1 ∈ 𝓝 t := isOpen_Iio.mem_nhds hta
      filter_upwards [nhdsWithin_le_nhds hnhds] with s hs
      exact hΓ_val a ha s (mem_Iio.mp hs)
    have hmem_at : ContinuousWithinAt a.1.2 (Set.Ioi a₀) t := by
      refine ((a.2.2.2.1 t htmem)).mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds htmem)
    exact hmem_at.congr_of_eventuallyEq heq (hΓ_val a ha t hta)
  let S : Set ℝ := (fun a : Rec => a.1.1) '' Mc
  have hS_ne : S.Nonempty := ⟨b₀, ⟨r₀, hr₀_mem, rfl⟩⟩
  by_cases hbdd : BddAbove S
  · exfalso
    let s := sSup S
    have hb₀_le_s : b₀ ≤ s := le_csSup hbdd ⟨r₀, hr₀_mem, rfl⟩
    have hs_pos : 0 < s := lt_of_lt_of_le hb₀ hb₀_le_s
    have ha₀_lt_s : a₀ < s := lt_of_lt_of_le ha₀b₀ hb₀_le_s
    have hΓ_geo_Ioos : IsGeodesicOn (I := I) g Γ (Set.Ioo a₀ s) := by
      intro t ht
      obtain ⟨b, hbS, htb⟩ := exists_lt_of_lt_csSup hS_ne ht.2
      obtain ⟨a, ha, hab⟩ := hbS
      exact hΓ_geo_at a ha t ht.1 (lt_of_lt_of_eq htb hab.symm)
    have hΓ_cont_Ioos : ContinuousOn Γ (Set.Ioo a₀ s) := by
      intro t ht
      obtain ⟨b, hbS, htb⟩ := exists_lt_of_lt_csSup hS_ne ht.2
      obtain ⟨a, ha, hab⟩ := hbS
      have hcw := hΓ_cont_at a ha t ht.1 (lt_of_lt_of_eq htb hab.symm)
      exact hcw.mono (fun u hu => hu.1)
    have hagree_s : ∀ t < b₀, t < s → Γ t = γ₀ t := fun t ht _ => hΓ_agree t ht
    have hcont_s : HasEndpointContinuation (I := I) g Γ s :=
      hcont Γ s hs_pos hΓ_geo_Ioos hΓ_cont_Ioos hagree_s
    obtain ⟨Γ', s', hss', hΓ'_geo, hΓ'_cont, hΓ'_agree⟩ :=
      isGeodesicOn_Ioo_extend (I := I) g ha₀_lt_s hΓ_geo_Ioos hΓ_cont_Ioos hcont_s
    have hGood' : Good (s', Γ') := by
      refine ⟨le_trans hb₀_le_s hss'.le, hΓ'_geo, hΓ'_cont, ?_⟩
      intro t ht
      have ht_s : t < s := lt_of_lt_of_le ht hb₀_le_s
      change Γ' t = γ₀ t
      rw [hΓ'_agree t ht_s]; exact hΓ_agree t ht
    let r' : Rec := ⟨(s', Γ'), hGood'⟩
    have hr'_notMem : r' ∉ Mc := by
      intro hmem
      have hmemS : s' ∈ S := ⟨r', hmem, rfl⟩
      exact absurd (le_csSup hbdd hmemS) (not_le.mpr hss')
    have hchain' : IsChain R (insert r' Mc) := by
      refine hMc_chain.insert ?_
      intro a ha _
      right
      have ha_mem_S : a.1.1 ∈ S := ⟨a, ha, rfl⟩
      have ha_le_s : a.1.1 ≤ s := le_csSup hbdd ha_mem_S
      refine ⟨?_, ?_⟩
      · change a.1.1 ≤ s'
        exact le_trans ha_le_s hss'.le
      · intro t hta
        have ht_s : t < s := lt_of_lt_of_le hta ha_le_s
        change Γ' t = a.1.2 t
        rw [hΓ'_agree t ht_s]; exact hΓ_val a ha t hta
    have heq_chain : Mc = insert r' Mc :=
      hMc_max.2 hchain' (Set.subset_insert _ _)
    exact hr'_notMem (heq_chain ▸ Set.mem_insert _ _)
  · refine ⟨Γ, ?_, ?_, hΓ_agree⟩
    · intro t ht
      rw [not_bddAbove_iff] at hbdd
      obtain ⟨b, hbS, htb⟩ := hbdd t
      obtain ⟨a, ha, hab⟩ := hbS
      exact hΓ_geo_at a ha t ht (lt_of_lt_of_eq htb hab.symm)
    · intro t ht
      rw [not_bddAbove_iff] at hbdd
      obtain ⟨b, hbS, htb⟩ := hbdd t
      obtain ⟨a, ha, hab⟩ := hbS
      exact hΓ_cont_at a ha t ht (lt_of_lt_of_eq htb hab.symm)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
    [IsRiemannianManifold I M] [CompleteSpace M] [I.Boundaryless] in
theorem isGeodesicOn_Ioo_of_endpointContinuation
    (g : SmoothRiemannianMetric I M) {γ₀ : ℝ → M} {a₀ b₀ B : ℝ}
    (ha₀ : a₀ < 0) (hb₀ : 0 < b₀)
    (hγ₀ : IsGeodesicOn (I := I) g γ₀ (Set.Ioo a₀ b₀))
    (hγ₀_cont : ContinuousOn γ₀ (Set.Ioo a₀ b₀))
    (hcont : ∀ (γ : ℝ → M) (b : ℝ), 0 < b → b < B →
      IsGeodesicOn (I := I) g γ (Set.Ioo a₀ b) →
      ContinuousOn γ (Set.Ioo a₀ b) →
      (∀ t < b₀, t < b → γ t = γ₀ t) →
      HasEndpointContinuation (I := I) g γ b) :
    ∃ γ : ℝ → M,
      IsGeodesicOn (I := I) g γ (Set.Ioo a₀ B) ∧
      ContinuousOn γ (Set.Ioo a₀ B) ∧
      (∀ t, t < b₀ → t < B → γ t = γ₀ t) := by
  classical
  by_contra htarget
  have hcont' : ∀ (γ : ℝ → M) (b : ℝ), 0 < b →
      IsGeodesicOn (I := I) g γ (Set.Ioo a₀ b) →
      ContinuousOn γ (Set.Ioo a₀ b) →
      (∀ t < b₀, t < b → γ t = γ₀ t) →
      HasEndpointContinuation (I := I) g γ b := by
    intro γ b hb hγ hγ_cont hagree
    by_cases hbB : b < B
    · exact hcont γ b hb hbB hγ hγ_cont hagree
    · have hBb : B ≤ b := le_of_not_gt hbB
      exact (htarget ⟨γ, hγ.mono (fun _ ht => ⟨ht.1, lt_of_lt_of_le ht.2 hBb⟩),
        hγ_cont.mono (fun _ ht => ⟨ht.1, lt_of_lt_of_le ht.2 hBb⟩),
        fun t htb₀ htB => hagree t htb₀ (lt_of_lt_of_le htB hBb)⟩).elim
  obtain ⟨γ, hγ, hγ_cont, hagree⟩ :=
    isGeodesicOn_Ioi_of_endpointContinuation (I := I) g ha₀ hb₀ hγ₀ hγ₀_cont hcont'
  exact htarget ⟨γ, hγ.mono (fun _ ht => ht.1), hγ_cont.mono (fun _ ht => ht.1),
    fun t htb₀ _ => hagree t htb₀⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem isGeodesicOn_Ici_of_complete_Ioo
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) {γ₀ : ℝ → M} {a₀ b₀ : ℝ}
    (ha₀ : a₀ < 0) (hb₀ : 0 < b₀)
    (hγ₀ : IsGeodesicOn (I := I) g γ₀ (Set.Ioo a₀ b₀))
    (hγ₀_cont : ContinuousOn γ₀ (Set.Ioo a₀ b₀))
    (hreg : ∀ (γ : ℝ → M) (b : ℝ), 0 < b → IsGeodesicOn (I := I) g γ (Set.Ioo a₀ b) →
      ContinuousOn γ (Set.Ioo a₀ b) →
      (∀ t, a₀ < t → t < b₀ → t < b → γ t = γ₀ t) →
      ∃ c : ℝ, 0 ≤ c ∧ ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Ioo a₀ b) ∧
        (∀ τ ∈ Set.Ioo a₀ b, ‖mfderiv 𝓘(ℝ, ℝ) I γ τ 1‖ₑ ≤ ENNReal.ofReal c) ∧
        (∀ s ∈ Set.Ioo a₀ b, (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)
          (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ c ^ 2)) :
    ∃ γ : ℝ → M, IsGeodesicOn (I := I) g γ (Set.Ioi a₀) ∧
      (∀ t, t < b₀ → γ t = γ₀ t) := by
  have hcont : ∀ (γ : ℝ → M) (b : ℝ), 0 < b →
      IsGeodesicOn (I := I) g γ (Set.Ioo a₀ b) →
      ContinuousOn γ (Set.Ioo a₀ b) →
      (∀ t < b₀, t < b → γ t = γ₀ t) →
      HasEndpointContinuation (I := I) g γ b := by
    intro γ b hb hγ hγ_cont hagree
    obtain ⟨c, hc_nonneg, hγ_smooth, hSpeedBound, hSpeedSq⟩ :=
      hreg γ b hb hγ hγ_cont (fun t _ ht_b₀ ht_b => hagree t ht_b₀ ht_b)
    exact hasEndpointContinuation_of_complete (I := I) g (lt_trans ha₀ hb)
      hc_nonneg hγ_smooth hSpeedBound hSpeedSq hγ
  obtain ⟨γ, hgeo, _hcontΓ, hagreeΓ⟩ :=
    isGeodesicOn_Ioi_of_endpointContinuation (I := I) g ha₀ hb₀ hγ₀ hγ₀_cont hcont
  exact ⟨γ, hgeo, hagreeΓ⟩

end GeodesicCompleteness

end HopfRinow
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/HopfRinow/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Exponential/Intrinsic/Geodesic/Basic.lean ======
section


open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.HopfRinow
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma velocity_enorm_le_of_speedSq_le
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {x : M} {w : TangentSpace I x} {c : ℝ}
    (hc : 0 ≤ c) (hle : g.inner x w w ≤ c ^ 2) :
    ‖w‖ₑ ≤ ENNReal.ofReal c := by
  rw [hEnorm x w]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.sqrt (g.inner x w w) ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hle
    _ = c := by rw [Real.sqrt_sq hc]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
private lemma isGeodesicOn_hreg_record
    [PseudoEMetricSpace M] [hriemannian : IsRiemannianManifold I M]
    [hcomplete : CompleteSpace M]
    [hcontinuous : IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {η γ : ℝ → M} {a₀ δ b c : ℝ}
    (ha₀ : a₀ < 0) (hδ : 0 < δ) (hc_nonneg : 0 ≤ c)
    (hηspeed : (g.inner (η 0)) (mfderiv 𝓘(ℝ, ℝ) I η 0 1)
      (mfderiv 𝓘(ℝ, ℝ) I η 0 1) ≤ c ^ 2)
    (hγ : IsGeodesicOn (I := I) g γ (Set.Ioo a₀ b))
    (hγ_cont : ContinuousOn γ (Set.Ioo a₀ b)) (hb : 0 < b)
    (hagree : ∀ t, a₀ < t → t < δ → t < b → γ t = η t) :
    ∃ c : ℝ, 0 ≤ c ∧ ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Ioo a₀ b) ∧
      (∀ τ ∈ Set.Ioo a₀ b, ‖mfderiv 𝓘(ℝ, ℝ) I γ τ 1‖ₑ ≤ ENNReal.ofReal c) ∧
      (∀ s ∈ Set.Ioo a₀ b, (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)
        (mfderiv 𝓘(ℝ, ℝ) I γ s 1) ≤ c ^ 2) := by
  let _ := hriemannian
  let _ := hcomplete
  let _ := hcontinuous
  have hagree_nhds : γ =ᶠ[nhds (0 : ℝ)] η := by
    have hwin_open : IsOpen (Set.Ioo a₀ (min δ b)) := isOpen_Ioo
    have hwin_mem : (0 : ℝ) ∈ Set.Ioo a₀ (min δ b) := ⟨ha₀, lt_min hδ hb⟩
    refine Filter.eventually_of_mem (hwin_open.mem_nhds hwin_mem) ?_
    intro t ht
    exact hagree t ht.1 (lt_of_lt_of_le ht.2 (min_le_left _ _))
      (lt_of_lt_of_le ht.2 (min_le_right _ _))
  have hγ0 : γ 0 = η 0 := hagree_nhds.eq_of_nhds
  have hmfderiv0 : mfderiv 𝓘(ℝ, ℝ) I γ 0 = mfderiv 𝓘(ℝ, ℝ) I η 0 :=
    hagree_nhds.mfderiv_eq
  have hγ_C1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Set.Ioo a₀ b) :=
    HopfRinow.isGeodesicOn_contMDiffOn_one (I := I) g isOpen_Ioo hγ hγ_cont
  have hspeedSq : ∀ s ∈ Set.Ioo a₀ b,
      (g.inner (γ s)) (mfderiv 𝓘(ℝ, ℝ) I γ s 1) (mfderiv 𝓘(ℝ, ℝ) I γ s 1)
        ≤ c ^ 2 := by
    intro s hs
    have h0 : (0 : ℝ) ∈ Set.Ioo a₀ b := ⟨ha₀, hb⟩
    have hIcc : Set.Icc (min 0 s) (max 0 s) ⊆ Set.Ioo a₀ b := by
      have hmin : min (0 : ℝ) s ∈ Set.Ioo a₀ b := by
        rcases le_total (0 : ℝ) s with h | h
        · rwa [min_eq_left h]
        · rwa [min_eq_right h]
      have hmax : max (0 : ℝ) s ∈ Set.Ioo a₀ b := by
        rcases le_total (0 : ℝ) s with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      exact (Set.ordConnected_Ioo).out hmin hmax
    have hconst := HopfRinow.isGeodesicOn_speedSq_const (I := I) g (t₀ := 0) (t₁ := s)
      isOpen_Ioo hγ hγ_C1 hIcc
    rw [← hconst, hγ0, hmfderiv0]
    exact hηspeed
  refine ⟨c, hc_nonneg, hγ_C1, ?_, hspeedSq⟩
  intro τ hτ
  exact velocity_enorm_le_of_speedSq_le (I := I) g hEnorm hc_nonneg (hspeedSq τ hτ)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_complete_geodesic_at_velocity
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) :
    ∃ Γ : ℝ → M, IsGeodesic (I := I) g Γ ∧ Γ 0 = p ∧
      (mfderiv 𝓘(ℝ, ℝ) I Γ 0 (1 : ℝ) : E) = (v : E) ∧ Continuous Γ := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨η, δ, hδ, hη0, _hηcont0, hηv, hη_mdiff, _hη_source, hη_geo⟩ :=
    HopfRinow.exists_isGeodesicOn_Ioo_at_velocity (I := I) g p v
  have hη_cont : ContinuousOn η (Set.Ioo (-δ) δ) :=
    fun t ht => (hη_mdiff t ht).continuousAt.continuousWithinAt
  have h0_mem_seed : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hη_mdiff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I η 0 := hη_mdiff 0 h0_mem_seed
  set a₀ : ℝ := -δ / 2 with ha₀_def
  have ha₀_neg : a₀ < 0 := by rw [ha₀_def]; linarith
  have ha₀_gt : -δ < a₀ := by rw [ha₀_def]; linarith
  set c : ℝ := Real.sqrt ((g.inner (η 0)) (mfderiv 𝓘(ℝ, ℝ) I η 0 1)
    (mfderiv 𝓘(ℝ, ℝ) I η 0 1)) with hc_def
  have hspeed0_nonneg : 0 ≤ (g.inner (η 0)) (mfderiv 𝓘(ℝ, ℝ) I η 0 1)
      (mfderiv 𝓘(ℝ, ℝ) I η 0 1) := by
    rcases eq_or_ne (mfderiv 𝓘(ℝ, ℝ) I η 0 1) 0 with hz | hz
    · rw [hz]; simp
    · exact (g.pos (η 0) _ hz).le
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c ^ 2 = (g.inner (η 0)) (mfderiv 𝓘(ℝ, ℝ) I η 0 1)
      (mfderiv 𝓘(ℝ, ℝ) I η 0 1) := by
    rw [hc_def, Real.sq_sqrt hspeed0_nonneg]
  have hηspeed_le : (g.inner (η 0)) (mfderiv 𝓘(ℝ, ℝ) I η 0 1)
      (mfderiv 𝓘(ℝ, ℝ) I η 0 1) ≤ c ^ 2 := le_of_eq hc_sq.symm
  have hη_geo' : IsGeodesicOn (I := I) g η (Set.Ioo a₀ δ) :=
    hη_geo.mono (fun t ht => ⟨lt_trans ha₀_gt ht.1, ht.2⟩)
  have hη_cont' : ContinuousOn η (Set.Ioo a₀ δ) :=
    hη_cont.mono (fun t ht => ⟨lt_trans ha₀_gt ht.1, ht.2⟩)
  obtain ⟨Γf, hΓf_geo, hΓf_cont, hΓf_agree⟩ :=
    HopfRinow.isGeodesicOn_Ioi_of_endpointContinuation (I := I) g ha₀_neg hδ
      hη_geo' hη_cont'
      (fun γ b hb hγ hγ_cont hagree => by
        obtain ⟨c', hc'_nonneg, hγ_smooth, hSpeedBound, hSpeedSq⟩ :=
          isGeodesicOn_hreg_record (I := I) g hEnorm ha₀_neg hδ hc_nonneg hηspeed_le
            hγ hγ_cont hb (fun t _ht_a₀ ht_δ ht_b => hagree t ht_δ ht_b)
        exact HopfRinow.hasEndpointContinuation_of_complete (I := I) g
          (lt_trans ha₀_neg hb) hc'_nonneg hγ_smooth hSpeedBound hSpeedSq hγ)
  set ηr : ℝ → M := fun t => η (-t) with hηr_def
  have hηr_geo_full : IsGeodesicOn (I := I) g ηr (Set.Ioo (-δ) δ) := by
    have h := isGeodesicOn_comp_neg (I := I) (g := g) (γ := η) (s := Set.Ioo (-δ) δ) hη_geo
    refine h.mono ?_
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hηr_geo' : IsGeodesicOn (I := I) g ηr (Set.Ioo a₀ δ) :=
    hηr_geo_full.mono (fun t ht => ⟨lt_trans ha₀_gt ht.1, ht.2⟩)
  have hηr_cont' : ContinuousOn ηr (Set.Ioo a₀ δ) := by
    refine ContinuousOn.comp hη_cont (continuous_neg.continuousOn) ?_
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1, ha₀_gt]⟩
  have hηr0 : ηr 0 = p := by simp [hηr_def, neg_zero, hη0]
  have hηr_mfderiv : mfderiv 𝓘(ℝ, ℝ) I ηr 0
      = (mfderiv 𝓘(ℝ, ℝ) I η 0).comp
        (- ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) := by
    have hneg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => -s)
        (0 : ℝ) (- ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) := by
      exact ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ)).neg).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    have hη_at : HasMFDerivAt 𝓘(ℝ, ℝ) I η (-(0 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I η 0) := by
      rw [neg_zero]; exact hη_mdiff0.hasMFDerivAt
    have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) I ηr 0
        ((mfderiv 𝓘(ℝ, ℝ) I η 0).comp
          (- ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)))) :=
      hη_at.comp 0 hneg
    exact hcomp.mfderiv
  have hηr_val : mfderiv 𝓘(ℝ, ℝ) I ηr 0 1 = -(mfderiv 𝓘(ℝ, ℝ) I η 0 1) := by
    rw [hηr_mfderiv]
    change (mfderiv 𝓘(ℝ, ℝ) I η 0)
      ((- ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))) 1)
        = -(mfderiv 𝓘(ℝ, ℝ) I η 0 1)
    rw [neg_apply, ContinuousLinearMap.id_apply]
    exact map_neg (mfderiv 𝓘(ℝ, ℝ) I η 0) 1
  have hηr_speed0 : (g.inner (ηr 0)) (mfderiv 𝓘(ℝ, ℝ) I ηr 0 1)
      (mfderiv 𝓘(ℝ, ℝ) I ηr 0 1)
      = (g.inner (η 0)) (mfderiv 𝓘(ℝ, ℝ) I η 0 1) (mfderiv 𝓘(ℝ, ℝ) I η 0 1) := by
    rw [hηr_val, hηr0, hη0]
    simp only [map_neg, neg_apply, neg_neg]
  have hηr_speed_le : (g.inner (ηr 0)) (mfderiv 𝓘(ℝ, ℝ) I ηr 0 1)
      (mfderiv 𝓘(ℝ, ℝ) I ηr 0 1) ≤ c ^ 2 := by rw [hηr_speed0]; exact hηspeed_le
  obtain ⟨Γrf, hΓrf_geo, hΓrf_cont, hΓrf_agree⟩ :=
    HopfRinow.isGeodesicOn_Ioi_of_endpointContinuation (I := I) g ha₀_neg hδ
      hηr_geo' hηr_cont'
      (fun γ b hb hγ hγ_cont hagree => by
        obtain ⟨c', hc'_nonneg, hγ_smooth, hSpeedBound, hSpeedSq⟩ :=
          isGeodesicOn_hreg_record (I := I) g hEnorm ha₀_neg hδ hc_nonneg hηr_speed_le
            hγ hγ_cont hb (fun t _ht_a₀ ht_δ ht_b => hagree t ht_δ ht_b)
        exact HopfRinow.hasEndpointContinuation_of_complete (I := I) g
          (lt_trans ha₀_neg hb) hc'_nonneg hγ_smooth hSpeedBound hSpeedSq hγ)
  set Γb : ℝ → M := fun t => Γrf (-t) with hΓb_def
  have hΓb_geo : IsGeodesicOn (I := I) g Γb (Set.Iio (-a₀)) := by
    have h := isGeodesicOn_comp_neg (I := I) (g := g) (γ := Γrf) (s := Set.Ioi a₀)
      hΓrf_geo
    refine h.mono ?_
    intro t ht
    simp only [Set.mem_preimage, Set.mem_Ioi]
    linarith [Set.mem_Iio.mp ht]
  have hΓb_cont : ContinuousOn Γb (Set.Iio (-a₀)) := by
    refine ContinuousOn.comp hΓrf_cont continuous_neg.continuousOn ?_
    intro t ht
    simp only [Set.mem_Ioi]
    linarith [Set.mem_Iio.mp ht]
  have hΓb_agree : ∀ t, -δ < t → Γb t = η t := by
    intro t ht
    have hlt : -t < δ := by linarith
    change Γrf (-t) = η t
    rw [hΓrf_agree (-t) hlt]
    change η (- -t) = η t
    rw [neg_neg]
  have hΓf_agree' : ∀ t, t < δ → Γf t = η t := hΓf_agree
  have hma₀ : -a₀ = δ / 2 := by rw [ha₀_def]; ring
  have hδ2_pos : (0 : ℝ) < δ / 2 := by linarith
  set Γ : ℝ → M := fun t => if t < 0 then Γb t else Γf t with hΓ_def
  have hΓ_eq_η : ∀ t, -δ < t → t < δ → Γ t = η t := by
    intro t ht_lo ht_hi
    rcases lt_trichotomy t 0 with hlt | heq | hgt
    · rw [hΓ_def]; simp only [ite_eq_left hlt]; exact hΓb_agree t ht_lo
    · subst heq; rw [hΓ_def]; simp only [lt_irrefl, ite_false]
      exact hΓf_agree' 0 hδ
    · rw [hΓ_def]; simp only [ite_eq_right (not_lt.mpr hgt.le)]; exact hΓf_agree' t ht_hi
  have h0_win : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith [hδ], hδ⟩
  have hΓ_nhds_η : Γ =ᶠ[nhds (0 : ℝ)] η := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_win) ?_
    intro t ht; exact hΓ_eq_η t ht.1 ht.2
  have hΓ_geo : IsGeodesic (I := I) g Γ := by
    intro t
    rcases lt_trichotomy t 0 with hlt | heq | hgt
    · have hΓΓb : Γ =ᶠ[nhds t] Γb := by
        refine Filter.eventually_of_mem (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr hlt)) ?_
        intro s hs; rw [hΓ_def]; simp only [ite_eq_left (Set.mem_Iio.mp hs)]
      refine HasGeodesicEquationAt.congr_of_eventuallyEq_at (γ' := Γb) ?_ hΓΓb ?_
      · rw [hΓ_def]; simp only [ite_eq_left hlt]
      · exact hΓb_geo t (Set.mem_Iio.mpr (by rw [hma₀]; linarith))
    · subst heq
      refine HasGeodesicEquationAt.congr_of_eventuallyEq_at (γ' := η)
        hΓ_nhds_η.eq_of_nhds hΓ_nhds_η ?_
      exact hη_geo 0 h0_mem_seed
    · have hΓΓf : Γ =ᶠ[nhds t] Γf := by
        refine Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hgt)) ?_
        intro s hs; rw [hΓ_def]; simp only [ite_eq_right (not_lt.mpr (le_of_lt (Set.mem_Ioi.mp hs)))]
      refine HasGeodesicEquationAt.congr_of_eventuallyEq_at (γ' := Γf) ?_ hΓΓf ?_
      · rw [hΓ_def]; simp only [ite_eq_right (not_lt.mpr hgt.le)]
      · exact hΓf_geo t (Set.mem_Ioi.mpr (lt_trans ha₀_neg hgt))
  have hΓb0 : Γb 0 = p := by
    have := hΓb_agree 0 (by linarith [hδ]); rw [this, hη0]
  have hΓf0 : Γf 0 = p := by
    have := hΓf_agree' 0 hδ; rw [this, hη0]
  have hΓb_cont_Iic : ContinuousOn Γb {x : ℝ | x ≤ 0} := by
    refine hΓb_cont.mono ?_
    intro x hx; exact Set.mem_Iio.mpr (lt_of_le_of_lt hx (by rw [hma₀]; exact hδ2_pos))
  have hΓf_cont_Ici : ContinuousOn Γf {x : ℝ | (0 : ℝ) ≤ x} := by
    refine hΓf_cont.mono ?_
    intro x hx; exact Set.mem_Ioi.mpr (lt_of_lt_of_le ha₀_neg hx)
  have hΓ_cont : Continuous Γ := by
    have hsplice : ∀ x : ℝ, (fun t : ℝ => t) x = (fun _ : ℝ => (0 : ℝ)) x →
        Γb x = Γf x := by
      intro x hx
      have hx0 : x = 0 := hx
      rw [hx0, hΓb0, hΓf0]
    have hglue : Continuous (fun t : ℝ => if t ≤ 0 then Γb t else Γf t) := by
      have := continuous_if_le (f := fun t : ℝ => t) (g := fun _ : ℝ => (0 : ℝ))
        (f' := Γb) (g' := Γf) continuous_id continuous_const
        hΓb_cont_Iic hΓf_cont_Ici hsplice
      simpa using this
    refine hglue.congr (fun t => ?_)
    have hΓt : Γ t = if t < 0 then Γb t else Γf t := by rw [hΓ_def]
    rw [hΓt]
    rcases lt_trichotomy t 0 with hlt | heq | hgt
    · rw [ite_eq_left hlt.le, ite_eq_left hlt]
    · subst heq; rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl 0), hΓf0, hΓb0]
    · rw [ite_eq_right (not_le.mpr hgt), ite_eq_right (not_lt.mpr hgt.le)]
  refine ⟨Γ, hΓ_geo, ?_, ?_, hΓ_cont⟩
  · rw [hΓ_nhds_η.eq_of_nhds, hη0]
  · rw [show mfderiv 𝓘(ℝ, ℝ) I Γ 0 = mfderiv 𝓘(ℝ, ℝ) I η 0 from hΓ_nhds_η.mfderiv_eq]
    exact hηv

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
def intrinsicGeodesic
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) : ℝ → M :=
  Classical.choose (exists_complete_geodesic_at_velocity (I := I) g hEnorm p v)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsicGeodesic_isGeodesic
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) :
    IsGeodesic (I := I) g (intrinsicGeodesic (I := I) g hEnorm p v) :=
  (Classical.choose_spec (exists_complete_geodesic_at_velocity (I := I) g hEnorm p v)).1

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
@[simp] theorem intrinsicGeodesic_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) :
    intrinsicGeodesic (I := I) g hEnorm p v 0 = p :=
  (Classical.choose_spec (exists_complete_geodesic_at_velocity (I := I) g hEnorm p v)).2.1

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsicGeodesic_mfderiv_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) :
    (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic (I := I) g hEnorm p v) 0 (1 : ℝ) : E)
      = (v : E) :=
  (Classical.choose_spec (exists_complete_geodesic_at_velocity (I := I) g hEnorm p v)).2.2.1

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
def expMapIntrinsic
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) : M :=
  intrinsicGeodesic (I := I) g hEnorm p v 1

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
@[simp] theorem expMapIntrinsic_def
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) :
    expMapIntrinsic (I := I) g hEnorm p v = intrinsicGeodesic (I := I) g hEnorm p v 1 := rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsicGeodesic_continuous
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) :
    Continuous (intrinsicGeodesic (I := I) g hEnorm p v) :=
  (Classical.choose_spec (exists_complete_geodesic_at_velocity (I := I) g hEnorm p v)).2.2.2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsicGeodesic_contMDiffOn
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (v : TangentSpace I p) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 (intrinsicGeodesic (I := I) g hEnorm p v) Set.univ := by
  refine HopfRinow.isGeodesicOn_contMDiffOn_one (I := I) g isOpen_univ ?_ ?_
  · exact (intrinsicGeodesic_isGeodesic (I := I) g hEnorm p v).isGeodesicOn Set.univ
  · exact (intrinsicGeodesic_continuous (I := I) g hEnorm p v).continuousOn

section AgreementBridge

open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [NeZero (Module.finrank ℝ E)] in
theorem chartPhase_eventually_of_geodesicOn
    (g : SmoothRiemannianMetric I M) (q : M) {γ : ℝ → M} {O : Set ℝ} {t : ℝ}
    (hO_open : IsOpen O) (htO : t ∈ O)
    (hγ_cont : ContinuousOn γ O)
    (hsrc : ∀ s ∈ O, γ s ∈ (chartAt H q).source)
    (hgeo : ∀ s ∈ O, Geodesic.HasGeodesicEquationAt (I := I) g γ s) :
    ∀ᶠ s in 𝓝 t,
      HasDerivAt (fun r => (chartCurve (I := I) q γ r, deriv (chartCurve (I := I) q γ) r))
        (Geodesic.chartPhaseVF (I := I) g q
          (chartCurve (I := I) q γ s, deriv (chartCurve (I := I) q γ) s)) s ∧
      (chartCurve (I := I) q γ s, deriv (chartCurve (I := I) q γ) s)
        ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E) := by
  classical
  set w : ℝ → E := chartCurve (I := I) q γ with hw_def
  have hO_nhds : O ∈ 𝓝 t := hO_open.mem_nhds htO
  have hsrc_ev : ∀ᶠ s in 𝓝 t, γ s ∈ (chartAt H q).source := by
    filter_upwards [hO_nhds] with s hs; exact hsrc s hs
  have hγ_contAt : ContinuousAt γ t :=
    (hγ_cont t htO).continuousAt hO_nhds
  have hev_first : ∀ᶠ s in 𝓝 t, HasDerivAt w (deriv w s) s :=
    Geodesic.hasGeodesicEquationAt_fixedChart_eventually_hasDerivAt (I := I) g q
      hγ_contAt (hsrc t htO) (hgeo t htO)
  have hgeo_ev : ∀ᶠ s in 𝓝 t, Geodesic.HasGeodesicEquationAt (I := I) g γ s := by
    filter_upwards [hO_nhds] with s hs; exact hgeo s hs
  have hcontAt_ev : ∀ᶠ s in 𝓝 t, ContinuousAt γ s := by
    filter_upwards [hO_nhds] with s hs
    exact (hγ_cont s hs).continuousAt (hO_open.mem_nhds hs)
  have hev_second : ∀ᶠ s in 𝓝 t,
      HasDerivAt (deriv w)
        (- Geodesic.chartChristoffelContraction (I := I) g q (deriv w s) (deriv w s)
            (w s)) s := by
    filter_upwards [hsrc_ev, hgeo_ev, hcontAt_ev] with s hsrcs hgeos hcs
    exact Geodesic.hasGeodesicEquationAt_fixedChart_hasDerivAt_velocity (I := I) g q
      hcs hsrcs hgeos
  filter_upwards [hev_first, hev_second, hsrc_ev] with s hf hsd hsrcs
  refine ⟨?_, ?_⟩
  · have hpair : HasDerivAt (fun r => (w r, deriv w r))
        ((deriv w s,
          - Geodesic.chartChristoffelContraction (I := I) g q (deriv w s) (deriv w s)
              (w s))) s := hf.prodMk hsd
    have hrhs : Geodesic.chartPhaseVF (I := I) g q (w s, deriv w s) =
        (deriv w s,
          - Geodesic.chartChristoffelContraction (I := I) g q (deriv w s) (deriv w s)
              (w s)) := by
      simp only [Geodesic.chartPhaseVF_apply]
    rw [hrhs]; exact hpair
  · refine ⟨?_, Set.mem_univ _⟩
    have hp_ext_source : γ s ∈ (extChartAt I q).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hsrcs
    have hp_target : extChartAt I q (γ s) ∈ (extChartAt I q).target :=
      (extChartAt I q).map_source hp_ext_source
    have hws : w s = extChartAt I q (γ s) := by rw [hw_def, chartCurve_def]
    rw [hws]
    exact
      Integral.DivergenceTheorem.extChartAt_target_subset_interior_of_boundaryless
      (I := I) q hp_target

omit [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem chartPhaseVF_orbit_uniqueness_at
    {g : SmoothRiemannianMetric I M} {q : M}
    {c₁ c₂ : ℝ → E × E} {z₀ : E × E} {t : ℝ}
    (hz₀ : z₀ ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E))
    (h1 : c₁ t = z₀) (h2 : c₂ t = z₀)
    (hd1 : ∀ᶠ s in 𝓝 t,
      HasDerivAt c₁ (Geodesic.chartPhaseVF (I := I) g q (c₁ s)) s ∧
        c₁ s ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E))
    (hd2 : ∀ᶠ s in 𝓝 t,
      HasDerivAt c₂ (Geodesic.chartPhaseVF (I := I) g q (c₂ s)) s ∧
        c₂ s ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E)) :
    c₁ =ᶠ[𝓝 t] c₂ := by
  classical
  set d₁ : ℝ → E × E := fun s => c₁ (s + t) with hd₁_def
  set d₂ : ℝ → E × E := fun s => c₂ (s + t) with hd₂_def
  have hshift : Filter.Tendsto (fun s : ℝ => s + t) (𝓝 0) (𝓝 t) := by
    have h := (continuous_add_const t).tendsto (0 : ℝ)
    simpa using h
  have he1 : d₁ 0 = z₀ := by simp [hd₁_def, h1]
  have he2 : d₂ 0 = z₀ := by simp [hd₂_def, h2]
  have hdd1 : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt d₁ (Geodesic.chartPhaseVF (I := I) g q (d₁ s)) s ∧
        d₁ s ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E) := by
    filter_upwards [hshift.eventually hd1] with s hs
    obtain ⟨hder, hmem⟩ := hs
    refine ⟨?_, hmem⟩
    have hadd : HasDerivAt (fun r : ℝ => r + t) 1 s := by
      simpa using (hasDerivAt_id s).add_const t
    have hcomp := HasDerivAt.scomp s hder hadd
    change HasDerivAt (c₁ ∘ fun r : ℝ => r + t)
      (Geodesic.chartPhaseVF (I := I) g q (c₁ (s + t))) s
    simpa [Function.comp_def, mul_one] using hcomp
  have hdd2 : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt d₂ (Geodesic.chartPhaseVF (I := I) g q (d₂ s)) s ∧
        d₂ s ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E) := by
    filter_upwards [hshift.eventually hd2] with s hs
    obtain ⟨hder, hmem⟩ := hs
    refine ⟨?_, hmem⟩
    have hadd : HasDerivAt (fun r : ℝ => r + t) 1 s := by
      simpa using (hasDerivAt_id s).add_const t
    have hcomp := HasDerivAt.scomp s hder hadd
    change HasDerivAt (c₂ ∘ fun r : ℝ => r + t)
      (Geodesic.chartPhaseVF (I := I) g q (c₂ (s + t))) s
    simpa [Function.comp_def, mul_one] using hcomp
  have hdeq : d₁ =ᶠ[𝓝 (0 : ℝ)] d₂ :=
    chartPhaseVF_orbit_uniqueness (I := I) (g := g) (α := q) hz₀ he1 he2 hdd1 hdd2
  have hshift2 : Filter.Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by
    have h := (continuous_add_const (-t)).tendsto t
    simpa [sub_eq_add_neg] using h
  filter_upwards [hshift2.eventually hdeq] with s hs
  simp only [hd₁_def, hd₂_def] at hs
  simpa using hs

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [NeZero (Module.finrank ℝ E)] in
private theorem chartPhase_continuousAt_of_geodesicOn
    (g : SmoothRiemannianMetric I M) (q : M) {γ : ℝ → M} {O : Set ℝ} {t : ℝ}
    (hO_open : IsOpen O) (htO : t ∈ O)
    (hγ_cont : ContinuousOn γ O)
    (hsrc : ∀ s ∈ O, γ s ∈ (chartAt H q).source)
    (hgeo : ∀ s ∈ O, Geodesic.HasGeodesicEquationAt (I := I) g γ s) :
    ContinuousAt
      (fun r => (chartCurve (I := I) q γ r, deriv (chartCurve (I := I) q γ) r)) t := by
  have hev := chartPhase_eventually_of_geodesicOn (I := I) g q hO_open htO hγ_cont hsrc hgeo
  exact (hev.self_of_nhds.1).continuousAt

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [NeZero (Module.finrank ℝ E)] in
private theorem geodesic_eventuallyEq_of_chartPhase_eq
    (g : SmoothRiemannianMetric I M) (q : M) {γ₁ γ₂ : ℝ → M} {O : Set ℝ} {t : ℝ}
    (hO_open : IsOpen O) (htO : t ∈ O)
    (hγ₁_cont : ContinuousOn γ₁ O) (hγ₂_cont : ContinuousOn γ₂ O)
    (hsrc₁ : ∀ s ∈ O, γ₁ s ∈ (chartAt H q).source)
    (hsrc₂ : ∀ s ∈ O, γ₂ s ∈ (chartAt H q).source)
    (hgeo₁ : ∀ s ∈ O, Geodesic.HasGeodesicEquationAt (I := I) g γ₁ s)
    (hgeo₂ : ∀ s ∈ O, Geodesic.HasGeodesicEquationAt (I := I) g γ₂ s)
    (hphase :
      (chartCurve (I := I) q γ₁ t, deriv (chartCurve (I := I) q γ₁) t)
        = (chartCurve (I := I) q γ₂ t, deriv (chartCurve (I := I) q γ₂) t)) :
    γ₁ =ᶠ[𝓝 t] γ₂ := by
  classical
  set c₁ : ℝ → E × E :=
    fun s => (chartCurve (I := I) q γ₁ s, deriv (chartCurve (I := I) q γ₁) s) with hc₁_def
  set c₂ : ℝ → E × E :=
    fun s => (chartCurve (I := I) q γ₂ s, deriv (chartCurve (I := I) q γ₂) s) with hc₂_def
  have hd1 := chartPhase_eventually_of_geodesicOn (I := I) g q hO_open htO hγ₁_cont hsrc₁ hgeo₁
  have hd2 := chartPhase_eventually_of_geodesicOn (I := I) g q hO_open htO hγ₂_cont hsrc₂ hgeo₂
  set z₀ : E × E := c₁ t with hz₀_def
  have hz₀_mem : z₀ ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E) :=
    (hd1.self_of_nhds).2
  have h1 : c₁ t = z₀ := rfl
  have h2 : c₂ t = z₀ := by rw [hz₀_def]; exact hphase.symm
  have hceq : c₁ =ᶠ[𝓝 t] c₂ :=
    chartPhaseVF_orbit_uniqueness_at (I := I) (g := g) (q := q) hz₀_mem h1 h2 hd1 hd2
  have hsrc₁_ev : ∀ᶠ s in 𝓝 t, γ₁ s ∈ (chartAt H q).source := by
    filter_upwards [hO_open.mem_nhds htO] with s hs; exact hsrc₁ s hs
  have hsrc₂_ev : ∀ᶠ s in 𝓝 t, γ₂ s ∈ (chartAt H q).source := by
    filter_upwards [hO_open.mem_nhds htO] with s hs; exact hsrc₂ s hs
  filter_upwards [hceq, hsrc₁_ev, hsrc₂_ev] with s hs hs₁ hs₂
  have hfst : extChartAt I q (γ₁ s) = extChartAt I q (γ₂ s) := by
    have := congrArg Prod.fst hs
    simpa [hc₁_def, hc₂_def, chartCurve_def] using this
  have hγ₁_es : γ₁ s ∈ (extChartAt I q).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hs₁
  have hγ₂_es : γ₂ s ∈ (extChartAt I q).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hs₂
  exact (extChartAt I q).injOn hγ₁_es hγ₂_es hfst

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem chartCurve_deriv_zero_eq
    (q : M) {γ : ℝ → M} {v : E}
    (hγ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0)
    (hγ0 : γ 0 = q) (hv : (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) = v) :
    deriv (chartCurve (I := I) q γ) 0 =
      ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ q) v := by
  classical
  have hsrc : γ 0 ∈ (chartAt H q).source := by rw [hγ0]; exact mem_chart_source H q
  have hbridge := MFDerivAlongCurve.chartCoord_mfderiv_along_curve_eq_fderiv_of_mdifferentiableAt
    (I := I) (γ := γ) (t := 0) hγ_mdiff q hsrc
  have hcc : chartCurve (I := I) q γ = (extChartAt I q) ∘ γ := by
    funext s; rw [chartCurve_def]; rfl
  have hderiv_eq : deriv (chartCurve (I := I) q γ) 0
      = (fderiv ℝ ((extChartAt I q) ∘ γ) 0 : ℝ →L[ℝ] E) (1 : ℝ) := by
    rw [hcc]
    exact (fderiv_apply_one_eq_deriv (f := (extChartAt I q) ∘ γ) (x := (0 : ℝ))).symm
  rw [hderiv_eq]
  rw [hγ0] at hbridge
  rw [← hbridge]
  exact congrArg _ hv

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem expMapIntrinsic_eq_expMap_of_geodesicOn
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q : M) (v : TangentSpace I q) {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    (hcont_M : ContinuousOn (fun s => maximalGeodesic (I := I) g q v s) (Set.Ioo a b))
    (hgeo_M : ∀ t ∈ Set.Ioo a b,
      Geodesic.HasGeodesicEquationAt (I := I) g
        (fun s => maximalGeodesic (I := I) g q v s) t)
    (hvel_M : (mfderiv 𝓘(ℝ, ℝ) I (fun s => maximalGeodesic (I := I) g q v s) 0 (1 : ℝ)
        : E) = (v : E))
    (hsrc_M : ∀ t ∈ Set.Ioo a b,
      maximalGeodesic (I := I) g q v t ∈ (chartAt H q).source)
    (hsrc_I : ∀ t ∈ Set.Ioo a b,
      intrinsicGeodesic (I := I) g hEnorm q v t ∈ (chartAt H q).source) :
    expMapIntrinsic (I := I) g hEnorm q v = expMap (I := I) g q v := by
  classical
  set γM : ℝ → M := fun s => maximalGeodesic (I := I) g q v s with hγM_def
  set γI : ℝ → M := fun s => intrinsicGeodesic (I := I) g hEnorm q v s with hγI_def
  set O : Set ℝ := Set.Ioo a b with hO_def
  have hO_open : IsOpen O := isOpen_Ioo
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ O := by
    intro x hx; exact ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
  have hγI_geoAll : ∀ s, Geodesic.HasGeodesicEquationAt (I := I) g γI s :=
    fun s => (intrinsicGeodesic_isGeodesic (I := I) g hEnorm q v) s
  have hγI_cont : Continuous γI := intrinsicGeodesic_continuous (I := I) g hEnorm q v
  have hγI_geo : ∀ t ∈ O, Geodesic.HasGeodesicEquationAt (I := I) g γI t :=
    fun t _ => hγI_geoAll t
  have hγI_contOn : ContinuousOn γI O := hγI_cont.continuousOn
  have hγM_geo : ∀ t ∈ O, Geodesic.HasGeodesicEquationAt (I := I) g γM t := hgeo_M
  have hγM_contOn : ContinuousOn γM O := hcont_M
  have hsrcM : ∀ t ∈ O, γM t ∈ (chartAt H q).source := hsrc_M
  have hsrcI : ∀ t ∈ O, γI t ∈ (chartAt H q).source := hsrc_I
  have hγM0 : γM 0 = q := by
    rw [hγM_def]; exact maximalGeodesic_zero (I := I) g q v
  have hγI0 : γI 0 = q := by
    rw [hγI_def]; exact intrinsicGeodesic_zero (I := I) g hEnorm q v
  set cM : ℝ → E × E :=
    fun s => (chartCurve (I := I) q γM s, deriv (chartCurve (I := I) q γM) s) with hcM_def
  set cI : ℝ → E × E :=
    fun s => (chartCurve (I := I) q γI s, deriv (chartCurve (I := I) q γI) s) with hcI_def
  have h0O : (0 : ℝ) ∈ O := hIcc_sub ⟨le_refl _, by norm_num⟩
  have hγM_mdiff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I γM 0 := by
    have hC1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γM O :=
      HopfRinow.isGeodesicOn_contMDiffOn_one (I := I) g hO_open hγM_geo hγM_contOn
    exact (hC1.contMDiffAt (hO_open.mem_nhds h0O)).mdifferentiableAt (by norm_num)
  have hγI_mdiff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I γI 0 :=
    (((intrinsicGeodesic_contMDiffOn (I := I) g hEnorm q v).contMDiffAt
      (Filter.univ_mem)).mdifferentiableAt (by norm_num))
  have hvM : (mfderiv 𝓘(ℝ, ℝ) I γM 0 (1 : ℝ) : E) = (v : E) := hvel_M
  have hvI : (mfderiv 𝓘(ℝ, ℝ) I γI 0 (1 : ℝ) : E) = (v : E) := by
    rw [hγI_def]; exact intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm q v
  have hcM0 : cM 0 = cI 0 := by
    have hfst : chartCurve (I := I) q γM 0 = chartCurve (I := I) q γI 0 := by
      rw [chartCurve_def, chartCurve_def, hγM0, hγI0]
    have hsnd : deriv (chartCurve (I := I) q γM) 0 = deriv (chartCurve (I := I) q γI) 0 := by
      rw [chartCurve_deriv_zero_eq (I := I) q hγM_mdiff0 hγM0 hvM,
        chartCurve_deriv_zero_eq (I := I) q hγI_mdiff0 hγI0 hvI]
    change (chartCurve (I := I) q γM 0, deriv (chartCurve (I := I) q γM) 0)
      = (chartCurve (I := I) q γI 0, deriv (chartCurve (I := I) q γI) 0)
    rw [hfst, hsnd]
  set A : Set ℝ := {s | s ∈ Set.Icc (0 : ℝ) 1 ∧ cM s = cI s} with hA_def
  have hcM_contOn : ContinuousOn cM O := by
    intro t ht
    exact (chartPhase_continuousAt_of_geodesicOn (I := I) g q hO_open ht hγM_contOn
      hsrcM hγM_geo).continuousWithinAt
  have hcI_contOn : ContinuousOn cI O := by
    intro t ht
    exact (chartPhase_continuousAt_of_geodesicOn (I := I) g q hO_open ht hγI_contOn
      hsrcI hγI_geo).continuousWithinAt
  have hA_closed : IsClosed (A : Set ℝ) := by
    have hcM_Icc : ContinuousOn cM (Set.Icc 0 1) := hcM_contOn.mono hIcc_sub
    have hcI_Icc : ContinuousOn cI (Set.Icc 0 1) := hcI_contOn.mono hIcc_sub
    have hpair : ContinuousOn (fun s => (cM s, cI s)) (Set.Icc (0 : ℝ) 1) :=
      hcM_Icc.prodMk hcI_Icc
    have hclosed_diag : IsClosed {p : (E × E) × (E × E) | p.1 = p.2} :=
      isClosed_diagonal
    have hpre := hpair.preimage_isClosed_of_isClosed isClosed_Icc hclosed_diag
    have hEq : A = Set.Icc (0 : ℝ) 1 ∩
        ((fun s => (cM s, cI s)) ⁻¹' {p : (E × E) × (E × E) | p.1 = p.2}) := by
      ext s
      simp only [hA_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    rw [hEq]; exact hpre
  have hA_openIn : ∀ t ∈ A, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      U ∩ Set.Icc (0 : ℝ) 1 ⊆ A := by
    intro t ht
    obtain ⟨ht_Icc, ht_phase⟩ := ht
    have htO : t ∈ O := hIcc_sub ht_Icc
    have hdM := chartPhase_eventually_of_geodesicOn (I := I) g q hO_open htO hγM_contOn
      hsrcM hγM_geo
    have hdI := chartPhase_eventually_of_geodesicOn (I := I) g q hO_open htO hγI_contOn
      hsrcI hγI_geo
    set z₀ : E × E := cM t with hz₀_def
    have hz₀_mem : z₀ ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E) :=
      (hdM.self_of_nhds).2
    have h1 : cM t = z₀ := rfl
    have h2 : cI t = z₀ := by rw [hz₀_def]; exact ht_phase.symm
    have hceq : cM =ᶠ[𝓝 t] cI :=
      chartPhaseVF_orbit_uniqueness_at (I := I) (g := g) (q := q) hz₀_mem h1 h2 hdM hdI
    rcases Filter.eventually_iff_exists_mem.mp hceq with ⟨U, hU_nhds, hU_eq⟩
    rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hV_mem⟩
    refine ⟨V, hV_open, hV_mem, ?_⟩
    intro s hs
    refine ⟨hs.2, hU_eq s (hVU hs.1)⟩
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_refl _, by norm_num⟩, hcM0⟩
  have h1_mem : (1 : ℝ) ∈ A := by
    set S : Set ℝ := Set.Icc (0 : ℝ) 1 with hS_def
    have hS_conn : IsPreconnected S := (isPreconnected_Icc)
    have hA_sub_S : A ⊆ S := fun s hs => hs.1
    have : PreconnectedSpace (↥S) := isPreconnected_iff_preconnectedSpace.mp hS_conn
    set Asub : Set (↥S) := {x : ↥S | (x : ℝ) ∈ A} with hAsub_def
    have hAsub_clopen : IsClopen Asub := by
      constructor
      · exact hA_closed.preimage continuous_subtype_val
      · rw [isOpen_iff_mem_nhds]
        intro x hx
        obtain ⟨U, hU_open, hxU, hUsub⟩ := hA_openIn (x : ℝ) hx
        have hmem : (Subtype.val ⁻¹' U) ∈ nhds x :=
          (hU_open.preimage continuous_subtype_val).mem_nhds hxU
        refine Filter.mem_of_superset hmem ?_
        intro y hy
        have hyU : (y : ℝ) ∈ U := hy
        have hyS : (y : ℝ) ∈ S := y.2
        exact hUsub ⟨hyU, hyS⟩
    have hAsub_ne : Asub.Nonempty := by
      refine ⟨⟨0, ⟨le_refl _, by norm_num⟩⟩, ?_⟩
      exact h0A
    have hAsub_univ : Asub = Set.univ := hAsub_clopen.eq_univ hAsub_ne
    have h1S : (1 : ℝ) ∈ S := ⟨by norm_num, le_refl _⟩
    have : (⟨1, h1S⟩ : ↥S) ∈ Asub := by rw [hAsub_univ]; exact Set.mem_univ _
    exact this
  obtain ⟨_, h1_phase⟩ := h1_mem
  have h1O : (1 : ℝ) ∈ O := hIcc_sub ⟨by norm_num, le_refl _⟩
  have hfst1 : extChartAt I q (γM 1) = extChartAt I q (γI 1) := by
    have := congrArg Prod.fst h1_phase
    simpa [hcM_def, hcI_def, chartCurve_def] using this
  have hγM1_es : γM 1 ∈ (extChartAt I q).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hsrcM 1 h1O
  have hγI1_es : γI 1 ∈ (extChartAt I q).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hsrcI 1 h1O
  have hγ1 : γM 1 = γI 1 := (extChartAt I q).injOn hγM1_es hγI1_es hfst1
  have hgoal : γI 1 = γM 1 := hγ1.symm
  simpa [expMapIntrinsic, expMap, hγI_def, hγM_def] using hgoal

omit [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_maximalGeodesic_local_properties
    [T2Space (TangentBundle I M)]
    (g : SmoothRiemannianMetric I M) (q : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {v : TangentSpace I q}, ‖(v : E)‖ < ρ →
      ∃ a b : ℝ, a < 0 ∧ 1 < b ∧
        ContinuousOn (fun s => maximalGeodesic (I := I) g q v s) (Set.Ioo a b) ∧
        ((mfderiv 𝓘(ℝ, ℝ) I (fun s => maximalGeodesic (I := I) g q v s) 0 (1 : ℝ)
            : E) = (v : E)) ∧
        (∀ t ∈ Set.Ioo a b,
          maximalGeodesic (I := I) g q v t ∈ (chartAt H q).source) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨ρ₀, T, Φ, hρ₀_pos, hT_pos, hΦ_initial, hΦ_target, hΦ_phase, _hF⟩ :=
    Exponential.exists_uniform_existence_interval (I := I) (g := g) (p := q)
  set t' : ℝ := T / 2 with ht'_def
  have ht'_pos : 0 < t' := by rw [ht'_def]; linarith
  have ht'_lt_T : t' < T := by rw [ht'_def]; linarith
  refine ⟨t' * ρ₀, mul_pos ht'_pos hρ₀_pos, ?_⟩
  intro v hv
  set w : E := (v : E) with hw_def
  have ht'_ne : t' ≠ 0 := ne_of_gt ht'_pos
  set vb : E := (1 / t') • w with hvb_def
  have hvb_resc : t' • vb = (v : E) := by
    rw [hvb_def, smul_smul, mul_one_div, div_self ht'_ne, one_smul, hw_def]
  have hw_norm : ‖w‖ < t' * ρ₀ := by rw [hw_def]; exact hv
  have hvb_ball : vb ∈ Metric.ball (0 : E) ρ₀ := by
    rw [Metric.mem_ball, dist_zero_right, hvb_def, norm_smul]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / t')]
    rw [one_div, ← div_eq_inv_mul, div_lt_iff₀ ht'_pos]
    linarith [hw_norm, mul_comm t' ρ₀]
  have hT_div : T / t' = 2 := by rw [ht'_def]; field_simp
  refine ⟨-T / t', T / t', ?_, ?_, ?_, ?_, ?_⟩
  · rw [neg_div, hT_div]; norm_num
  · rw [hT_div]; norm_num
  · intro s hs
    have hF_int := Exponential.chartFlowOrbitLiftRescaled_isMIntegralCurveOn_Ioo
      (I := I) g q vb ht'_pos (hΦ_target vb hvb_ball) (hΦ_phase vb hvb_ball)
    have hπ_cont : Continuous (Bundle.TotalSpace.proj : TangentBundle I M → M) :=
      FiberBundle.continuous_proj E (TangentSpace I)
    have hproj_cont : ContinuousOn
        (fun r => (Exponential.chartFlowOrbitLiftRescaled (I := I) Φ q t' vb r).proj)
        (Set.Ioo (-T / t') (T / t')) :=
      hπ_cont.comp_continuousOn hF_int.continuousOn
    have hEq : Set.EqOn (fun r => maximalGeodesic (I := I) g q v r)
        (fun r => (Exponential.chartFlowOrbitLiftRescaled (I := I) Φ q t' vb r).proj)
        (Set.Ioo (-T / t') (T / t')) := by
      intro r hr
      have h := Exponential.chartFlowOrbitLiftRescaled_proj_eq_maximalGeodesic_on_Ioo
        (I := I) (g := g) (p := q) (v := vb) (T := T) (t' := t') ht'_pos
        (hΦ_initial vb hvb_ball) (hΦ_target vb hvb_ball) (hΦ_phase vb hvb_ball) (s := r) hr
      rw [show (t' • vb : TangentSpace I q) = v from hvb_resc] at h
      exact h.symm
    exact (hproj_cont.congr hEq) s hs
  · have hF_int := Exponential.chartFlowOrbitLiftRescaled_isMIntegralCurveOn_Ioo
      (I := I) g q vb ht'_pos (hΦ_target vb hvb_ball) (hΦ_phase vb hvb_ball)
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-T / t') (T / t') := by
      rw [neg_div, hT_div]; norm_num
    have hF0 : Exponential.chartFlowOrbitLiftRescaled (I := I) Φ q t' vb 0
        = (⟨q, v⟩ : TangentBundle I M) := by
      rw [Exponential.chartFlowOrbitLiftRescaled_zero (I := I) q vb t'
        (hΦ_initial vb hvb_ball)]
      rw [show (t' • vb : TangentSpace I q) = v from hvb_resc]
    have hF_at : IsMIntegralCurveAt (Exponential.chartFlowOrbitLiftRescaled (I := I) Φ q t' vb)
        (Geodesic.geodesicVectorFieldChart (I := I) g q) 0 :=
      hF_int.isMIntegralCurveAt (isOpen_Ioo.mem_nhds h0_mem)
    have hF0_source : (Exponential.chartFlowOrbitLiftRescaled (I := I) Φ q t' vb 0).proj
        ∈ (chartAt H q).source := by
      rw [hF0]; exact mem_chart_source H q
    have hmfd := Geodesic.IsMIntegralCurveAt.mfderiv_proj_one (I := I) hF_at hF0_source
    have hEqnhds : (fun s => maximalGeodesic (I := I) g q v s)
        =ᶠ[𝓝 (0 : ℝ)] (fun r => (Exponential.chartFlowOrbitLiftRescaled (I := I) Φ q t' vb
          r).proj) := by
      refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem) ?_
      intro r hr
      have h := Exponential.chartFlowOrbitLiftRescaled_proj_eq_maximalGeodesic_on_Ioo
        (I := I) (g := g) (p := q) (v := vb) (T := T) (t' := t') ht'_pos
        (hΦ_initial vb hvb_ball) (hΦ_target vb hvb_ball) (hΦ_phase vb hvb_ball) (s := r) hr
      rw [show (t' • vb : TangentSpace I q) = v from hvb_resc] at h
      exact h.symm
    have hmfd_eq : mfderiv 𝓘(ℝ, ℝ) I (fun s => maximalGeodesic (I := I) g q v s) 0
        = mfderiv 𝓘(ℝ, ℝ) I
          (fun r => (Exponential.chartFlowOrbitLiftRescaled (I := I) Φ q t' vb r).proj) 0 :=
      hEqnhds.mfderiv_eq
    have hchain : mfderiv 𝓘(ℝ, ℝ) I (fun s => maximalGeodesic (I := I) g q v s) 0 (1 : ℝ)
        = (Exponential.chartFlowOrbitLiftRescaled (I := I) Φ q t' vb 0).snd := by
      rw [hmfd_eq]; exact hmfd
    rw [hchain, hF0]
  · intro t ht
    have hts_Icc : t' * t ∈ Set.Icc (-T) T := by
      rw [Set.mem_Ioo, neg_div, hT_div] at ht
      obtain ⟨ht0, ht1⟩ := ht
      refine ⟨?_, ?_⟩
      · nlinarith [ht'_pos.le, hT_pos.le]
      · nlinarith [ht'_lt_T.le, ht'_pos.le]
    have hΦ_target_tt := hΦ_target vb hvb_ball (t' * t) hts_Icc
    have hsrc' := Exponential.chartFlowOrbitLiftRescaled_proj_mem_chartAt_source
      (I := I) q vb t' t hΦ_target_tt
    have hEq := Exponential.chartFlowOrbitLiftRescaled_proj_eq_maximalGeodesic_on_Ioo
      (I := I) (g := g) (p := q) (v := vb) (T := T) (t' := t') ht'_pos
      (hΦ_initial vb hvb_ball) (hΦ_target vb hvb_ball) (hΦ_phase vb hvb_ball) (s := t) ht
    rw [show (t' • vb : TangentSpace I q) = v from hvb_resc] at hEq
    rw [← hEq]; exact hsrc'

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
 [RiemannianBundle (fun x : M => TangentSpace I x)] in
private lemma gq_coercive (g : SmoothRiemannianMetric I M) (q : M) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ^ 2 ≤ g.inner q x x := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_rclike (K := ℝ) (E := E)
  set B : E →L[ℝ] E →L[ℝ] ℝ := g.inner q with hB_def
  set Q : E → ℝ := fun x => B x x with hQ
  have hQcont : Continuous Q := by
    have : Continuous (fun x : E => B x x) :=
      (B.continuous₂).comp (continuous_id.prodMk continuous_id)
    simpa [hQ] using this
  have hsphere : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hQpos : ∀ x ∈ Metric.sphere (0 : E) 1, (0 : ℝ) < Q x := by
    intro x hx
    have hxne : x ≠ 0 := by
      intro h; rw [h] at hx
      simp only [mem_sphere_zero_iff_norm, norm_zero] at hx
      exact (zero_ne_one hx)
    exact g.pos q x hxne
  obtain ⟨c, hc_pos, hc_le⟩ :=
    hsphere.exists_forall_le' hQcont.continuousOn hQpos
  refine ⟨c, hc_pos, fun x => ?_⟩
  change c * ‖x‖ ^ 2 ≤ B x x
  rcases eq_or_ne x 0 with hx0 | hx0
  · subst hx0
    rw [ContinuousLinearMap.map_zero₂, norm_zero]
    simp
  · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set u : E := ‖x‖⁻¹ • x with hu_def
    have hu_sphere : u ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, hu_def, norm_smul]
      simp only [norm_inv, Real.norm_eq_abs, abs_of_pos hnx_pos]
      exact inv_mul_cancel₀ (ne_of_gt hnx_pos)
    have hcu : c ≤ B u u := hc_le u hu_sphere
    have hx_eq : x = ‖x‖ • u := by
      rw [hu_def, smul_smul, mul_inv_cancel₀ (ne_of_gt hnx_pos), one_smul]
    have hQscale : B x x = ‖x‖ ^ 2 * B u u := by
      nth_rewrite 1 [hx_eq]
      nth_rewrite 2 [hx_eq]
      rw [ContinuousLinearMap.map_smul₂, ContinuousLinearMap.map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hQscale]
    have hsq_nn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    calc c * ‖x‖ ^ 2 = ‖x‖ ^ 2 * c := by ring
      _ ≤ ‖x‖ ^ 2 * B u u := mul_le_mul_of_nonneg_left hcu hsq_nn

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsicGeodesic_foot_in_source_of_small
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T2Space (TangentBundle I M)]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {v : TangentSpace I q},
      Real.sqrt (g.inner q (v : E) (v : E)) < ρ →
      ∀ t ∈ Set.Ioo (-1 : ℝ) 2,
        intrinsicGeodesic (I := I) g hEnorm q v t ∈ (chartAt H q).source := by
  classical
  obtain ⟨c, hc_pos, hcoerc⟩ := gq_coercive (I := I) g q
  obtain ⟨ρ₁, hρ₁_pos, hdata⟩ := exists_maximalGeodesic_local_properties (I := I) g q
  obtain ⟨ρ₂, hρ₂_pos, hMdata⟩ :=
    DifferentialGeometry.Geometry.Riemannian.radial_maximalGeodesic_cont_and_foot_in_source_of_small
      (I := I) g q
  set R : ℝ := min (min ρ₁ ρ₂)
    (DifferentialGeometry.Geometry.Riemannian.expMapC2Radius (I := I) g q) with hR_def
  have hR_pos : 0 < R :=
    lt_min (lt_min hρ₁_pos hρ₂_pos)
      (DifferentialGeometry.Geometry.Riemannian.expMapC2Radius_pos (I := I) g q)
  refine ⟨Real.sqrt c * R, mul_pos (Real.sqrt_pos.mpr hc_pos) hR_pos, ?_⟩
  intro v hv t ht
  set vE : E := (v : E) with hvE_def
  have hvE : ‖vE‖ < R := by
    have hsq : g.inner q vE vE < (Real.sqrt c * R) ^ 2 := by
      have := Real.lt_sq_of_sqrt_lt (x := g.inner q vE vE) hv
      simpa using this
    have hRsq : (Real.sqrt c * R) ^ 2 = c * R ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc_pos.le]
    rw [hRsq] at hsq
    have hcoerc_v : c * ‖vE‖ ^ 2 ≤ g.inner q vE vE := hcoerc vE
    have hlt : c * ‖vE‖ ^ 2 < c * R ^ 2 := lt_of_le_of_lt hcoerc_v hsq
    have hsq_lt : ‖vE‖ ^ 2 < R ^ 2 := lt_of_mul_lt_mul_left hlt hc_pos.le
    nlinarith [norm_nonneg vE, hsq_lt, hR_pos]
  have hv₁ : ‖vE‖ < ρ₁ := lt_of_lt_of_le hvE (le_trans (min_le_left _ _) (min_le_left _ _))
  have hv₂' : ‖vE‖ < ρ₂ := lt_of_lt_of_le hvE (le_trans (min_le_left _ _) (min_le_right _ _))
  have hv₂ : ‖vE‖ <
      DifferentialGeometry.Geometry.Riemannian.expMapC2Radius (I := I) g q :=
    lt_of_lt_of_le hvE (min_le_right _ _)
  obtain ⟨_a₀, _b₀, _ha₀, _hb₀, _hcont_M, hvel_M, _hsrcM₀⟩ := hdata hv₁
  obtain ⟨hcont_M12, hsrcM12⟩ := hMdata hv₂'
  set O : Set ℝ := Set.Ioo (-1 : ℝ) 2 with hO_def
  have hO_open : IsOpen O := isOpen_Ioo
  have hO_conn : IsPreconnected O := isPreconnected_Ioo
  have ha : (-1 : ℝ) < 0 := by norm_num
  have hb : (1 : ℝ) < 2 := by norm_num
  have hO_sub_12 : O ⊆ Set.Ioo (-1 : ℝ) 2 := le_refl _
  set γM : ℝ → M := fun s => maximalGeodesic (I := I) g q v s with hγM_def
  set γI : ℝ → M := fun s => intrinsicGeodesic (I := I) g hEnorm q v s with hγI_def
  have hγI_cont : Continuous γI := intrinsicGeodesic_continuous (I := I) g hEnorm q v
  have hγI_contOn : ContinuousOn γI O := hγI_cont.continuousOn
  have hγM_contOn : ContinuousOn γM O := hcont_M12
  have hγI_geoAll : ∀ s, Geodesic.HasGeodesicEquationAt (I := I) g γI s :=
    fun s => (intrinsicGeodesic_isGeodesic (I := I) g hEnorm q v) s
  have hγI_geo : ∀ s ∈ O, Geodesic.HasGeodesicEquationAt (I := I) g γI s :=
    fun s _ => hγI_geoAll s
  have hγM_geo : ∀ s ∈ O, Geodesic.HasGeodesicEquationAt (I := I) g γM s := by
    intro s hs
    exact DifferentialGeometry.Geometry.Riemannian.radial_hasGeodesicEquationAt_of_norm_lt_radius
      (I := I) g q hv₂ s (hO_sub_12 hs)
  have hsrcM : ∀ s ∈ O, γM s ∈ (chartAt H q).source := hsrcM12
  have hγM0 : γM 0 = q := by rw [hγM_def]; exact maximalGeodesic_zero (I := I) g q v
  have hγI0 : γI 0 = q := by rw [hγI_def]; exact intrinsicGeodesic_zero (I := I) g hEnorm q v
  have h0O : (0 : ℝ) ∈ O := ⟨ha, by linarith⟩
  have hγM_mdiff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I γM 0 := by
    have hC1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γM O :=
      HopfRinow.isGeodesicOn_contMDiffOn_one (I := I) g hO_open hγM_geo hγM_contOn
    exact (hC1.contMDiffAt (hO_open.mem_nhds h0O)).mdifferentiableAt (by norm_num)
  have hγI_mdiff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I γI 0 :=
    (((intrinsicGeodesic_contMDiffOn (I := I) g hEnorm q v).contMDiffAt
      (Filter.univ_mem)).mdifferentiableAt (by norm_num))
  have hvM : (mfderiv 𝓘(ℝ, ℝ) I γM 0 (1 : ℝ) : E) = (v : E) := hvel_M
  have hvI : (mfderiv 𝓘(ℝ, ℝ) I γI 0 (1 : ℝ) : E) = (v : E) := by
    rw [hγI_def]; exact intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm q v
  set cM : ℝ → E × E :=
    fun s => (chartCurve (I := I) q γM s, deriv (chartCurve (I := I) q γM) s) with hcM_def
  set cI : ℝ → E × E :=
    fun s => (chartCurve (I := I) q γI s, deriv (chartCurve (I := I) q γI) s) with hcI_def
  have hcM0 : cM 0 = cI 0 := by
    have hfst : chartCurve (I := I) q γM 0 = chartCurve (I := I) q γI 0 := by
      rw [chartCurve_def, chartCurve_def, hγM0, hγI0]
    have hsnd : deriv (chartCurve (I := I) q γM) 0 = deriv (chartCurve (I := I) q γI) 0 := by
      rw [chartCurve_deriv_zero_eq (I := I) q hγM_mdiff0 hγM0 hvM,
        chartCurve_deriv_zero_eq (I := I) q hγI_mdiff0 hγI0 hvI]
    change (chartCurve (I := I) q γM 0, deriv (chartCurve (I := I) q γM) 0)
      = (chartCurve (I := I) q γI 0, deriv (chartCurve (I := I) q γI) 0)
    rw [hfst, hsnd]
  set A : Set ℝ := {s | s ∈ O ∧ cM s = cI s ∧ γI s ∈ (chartAt H q).source} with hA_def
  have hcM_contOn : ContinuousOn cM O := fun t ht =>
    (chartPhase_continuousAt_of_geodesicOn (I := I) g q hO_open ht hγM_contOn
      hsrcM hγM_geo).continuousWithinAt
  have hA_openIn : ∀ s ∈ A, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧ U ⊆ O ∧ U ⊆ A := by
    intro s hs
    obtain ⟨hsO, hsphase, hsI_source⟩ := hs
    have hsrcI_nhds : ∀ᶠ r in 𝓝 s, γI r ∈ (chartAt H q).source := by
      have hopen : IsOpen (γI ⁻¹' (chartAt H q).source) :=
        (chartAt H q).open_source.preimage hγI_cont
      exact hopen.mem_nhds hsI_source
    obtain ⟨O'', hO''_sub, hO''_open, hsO''⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem (hsrcI_nhds) (hO_open.mem_nhds hsO))
    set O' : Set ℝ := O'' with hO'_def
    have hO'_open : IsOpen O' := hO''_open
    have hsO' : s ∈ O' := hsO''
    have hO'_sub_O : O' ⊆ O := fun r hr => (hO''_sub hr).2
    have hsrcI' : ∀ r ∈ O', γI r ∈ (chartAt H q).source := fun r hr => (hO''_sub hr).1
    have hγM_contOn' : ContinuousOn γM O' := hγM_contOn.mono hO'_sub_O
    have hγI_contOn' : ContinuousOn γI O' := hγI_cont.continuousOn
    have hsrcM' : ∀ r ∈ O', γM r ∈ (chartAt H q).source := fun r hr => hsrcM r (hO'_sub_O hr)
    have hγM_geo' : ∀ r ∈ O', Geodesic.HasGeodesicEquationAt (I := I) g γM r :=
      fun r hr => hγM_geo r (hO'_sub_O hr)
    have hγI_geo' : ∀ r ∈ O', Geodesic.HasGeodesicEquationAt (I := I) g γI r :=
      fun r hr => hγI_geo r (hO'_sub_O hr)
    have hphase_eq :
        (chartCurve (I := I) q γM s, deriv (chartCurve (I := I) q γM) s)
          = (chartCurve (I := I) q γI s, deriv (chartCurve (I := I) q γI) s) := hsphase
    have hev_eq : γM =ᶠ[𝓝 s] γI :=
      geodesic_eventuallyEq_of_chartPhase_eq (I := I) g q hO'_open hsO'
        hγM_contOn' hγI_contOn' hsrcM' hsrcI' hγM_geo' hγI_geo' hphase_eq
    have hcM_ev : ∀ᶠ r in 𝓝 s,
        HasDerivAt (fun u => (chartCurve (I := I) q γM u, deriv (chartCurve (I := I) q γM) u))
          (Geodesic.chartPhaseVF (I := I) g q
            (chartCurve (I := I) q γM r, deriv (chartCurve (I := I) q γM) r)) r ∧
        (chartCurve (I := I) q γM r, deriv (chartCurve (I := I) q γM) r)
          ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E) :=
      chartPhase_eventually_of_geodesicOn (I := I) g q hO'_open hsO'
        hγM_contOn' hsrcM' hγM_geo'
    have hcI_ev : ∀ᶠ r in 𝓝 s,
        HasDerivAt (fun u => (chartCurve (I := I) q γI u, deriv (chartCurve (I := I) q γI) u))
          (Geodesic.chartPhaseVF (I := I) g q
            (chartCurve (I := I) q γI r, deriv (chartCurve (I := I) q γI) r)) r ∧
        (chartCurve (I := I) q γI r, deriv (chartCurve (I := I) q γI) r)
          ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E) :=
      chartPhase_eventually_of_geodesicOn (I := I) g q hO'_open hsO'
        hγI_contOn' hsrcI' hγI_geo'
    set z₀ : E × E := cM s with hz₀_def
    have hz₀_mem : z₀ ∈ (interior (extChartAt I q).target) ×ˢ (Set.univ : Set E) :=
      (hcM_ev.self_of_nhds).2
    have h1z : cM s = z₀ := rfl
    have h2z : cI s = z₀ := by rw [hz₀_def, hcM_def, hcI_def]; exact hsphase.symm
    have hcphase_ev : cM =ᶠ[𝓝 s] cI :=
      chartPhaseVF_orbit_uniqueness_at (I := I) (g := g) (q := q) hz₀_mem h1z h2z
        hcM_ev hcI_ev
    have hW_mem : (O' ∩ {r | cM r = cI r ∧ γI r ∈ (chartAt H q).source}) ∈ 𝓝 s := by
      refine Filter.inter_mem (hO'_open.mem_nhds hsO') ?_
      filter_upwards [hcphase_ev, hsrcI_nhds] with r hr hr_source
      exact ⟨hr, hr_source⟩
    obtain ⟨W, hW_sub, hW_open, hsW⟩ := mem_nhds_iff.mp hW_mem
    refine ⟨W, hW_open, hsW, ?_, ?_⟩
    · intro r hr; exact hO'_sub_O (hW_sub hr).1
    · intro r hr
      obtain ⟨hrO', hrphase, hr_source⟩ := hW_sub hr
      exact ⟨hO'_sub_O hrO', hrphase, hr_source⟩
  have : PreconnectedSpace (↥O) := isPreconnected_iff_preconnectedSpace.mp hO_conn
  set Asub : Set (↥O) := {x : ↥O | (x : ℝ) ∈ A} with hAsub_def
  have hAsub_open : IsOpen Asub := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU_open, hxU, _hUO, hUA⟩ := hA_openIn (x : ℝ) hx
    have hmem : (Subtype.val ⁻¹' U) ∈ nhds x :=
      (hU_open.preimage continuous_subtype_val).mem_nhds hxU
    refine Filter.mem_of_superset hmem ?_
    intro y hy
    exact hUA hy
  have hAeq_curve : ∀ s ∈ A, γM s = γI s := by
    intro s hs
    obtain ⟨_hsO, hsphase, hsI_source⟩ := hs
    have hfst : extChartAt I q (γM s) = extChartAt I q (γI s) := by
      have := congrArg Prod.fst hsphase
      simpa [hcM_def, hcI_def, chartCurve_def] using this
    have hγM_es : γM s ∈ (extChartAt I q).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hsrcM s _hsO
    have hγI_es : γI s ∈ (extChartAt I q).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hsI_source
    exact (extChartAt I q).injOn hγM_es hγI_es hfst
  set P : Set (↥O) := {x : ↥O | γM (x : ℝ) = γI (x : ℝ)} with hP_def
  have hPclosed : IsClosed P := by
    have hγM_sub : Continuous (fun x : ↥O => γM (x : ℝ)) :=
      hγM_contOn.comp_continuous continuous_subtype_val (fun x => x.2)
    have hγI_sub : Continuous (fun x : ↥O => γI (x : ℝ)) :=
      hγI_cont.comp continuous_subtype_val
    exact isClosed_eq hγM_sub hγI_sub
  have hAsub_closed : IsClosed Asub := by
    rw [isClosed_iff_clusterPt]
    intro x hx
    have hxO : (x : ℝ) ∈ O := x.2
    have hAsub_sub_P : Asub ⊆ P := fun y hy => hAeq_curve (y : ℝ) hy
    have hxP : x ∈ P :=
      hPclosed.closure_subset (mem_closure_iff_clusterPt.mpr
        (hx.mono (Filter.principal_mono.mpr hAsub_sub_P)))
    have hγeq_x : γM (x : ℝ) = γI (x : ℝ) := hxP
    have hxsrc : γI (x : ℝ) ∈ (chartAt H q).source := by
      rw [← hγeq_x]; exact hsrcM (x : ℝ) hxO
    have hsrcI_nhds : ∀ᶠ r in 𝓝 (x : ℝ), γI r ∈ (chartAt H q).source := by
      have hopen : IsOpen (γI ⁻¹' (chartAt H q).source) :=
        (chartAt H q).open_source.preimage hγI_cont
      exact hopen.mem_nhds hxsrc
    obtain ⟨O'', hO''_sub, hO''_open, hxO''⟩ :=
      mem_nhds_iff.mp (Filter.inter_mem hsrcI_nhds (hO_open.mem_nhds hxO))
    have hO'_open : IsOpen O'' := hO''_open
    have hxO' : (x : ℝ) ∈ O'' := hxO''
    have hO'_sub_O : O'' ⊆ O := fun r hr => (hO''_sub hr).2
    have hsrcI' : ∀ r ∈ O'', γI r ∈ (chartAt H q).source := fun r hr => (hO''_sub hr).1
    have hcI_catx : ContinuousAt cI (x : ℝ) :=
      chartPhase_continuousAt_of_geodesicOn (I := I) g q hO'_open hxO'
        (hγI_cont.continuousOn) hsrcI' (fun r _ => hγI_geoAll r)
    have hcM_catx : ContinuousAt cM (x : ℝ) :=
      chartPhase_continuousAt_of_geodesicOn (I := I) g q hO_open hxO hγM_contOn
        hsrcM hγM_geo
    have hpair_catx : ContinuousAt (fun r => (cM r, cI r)) (x : ℝ) :=
      hcM_catx.prodMk hcI_catx
    have hphase_x : cM (x : ℝ) = cI (x : ℝ) := by
      by_contra hne
      have hdiag_open : IsOpen {p : (E × E) × (E × E) | p.1 ≠ p.2} :=
        isOpen_compl_iff.mpr isClosed_diagonal
      have hxmem : ((cM (x : ℝ), cI (x : ℝ))) ∈ {p : (E × E) × (E × E) | p.1 ≠ p.2} := hne
      have hnhds : (fun r => (cM r, cI r)) ⁻¹' {p : (E × E) × (E × E) | p.1 ≠ p.2}
          ∈ 𝓝 (x : ℝ) := hpair_catx.preimage_mem_nhds (hdiag_open.mem_nhds hxmem)
      have hnhds_sub : (Subtype.val ⁻¹'
          ((fun r => (cM r, cI r)) ⁻¹' {p : (E × E) × (E × E) | p.1 ≠ p.2})) ∈ 𝓝 x :=
        continuousAt_subtype_val.preimage_mem_nhds hnhds
      have hdisj : Disjoint (𝓝 x) (Filter.principal Asub) := by
        rw [Filter.disjoint_principal_right]
        refine Filter.mem_of_superset hnhds_sub ?_
        intro y hy
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hy
        intro hyAsub
        exact hy (hyAsub.2.1)
      exact (clusterPt_iff_not_disjoint.mp hx) hdisj
    exact ⟨hxO, hphase_x, hxsrc⟩
  have hAsub_clopen : IsClopen Asub := ⟨hAsub_closed, hAsub_open⟩
  have hAsub_ne : Asub.Nonempty := by
    refine ⟨⟨0, h0O⟩, ?_⟩
    exact ⟨h0O, hcM0, by rw [hγI0]; exact mem_chart_source H q⟩
  have hAsub_univ : Asub = Set.univ := hAsub_clopen.eq_univ hAsub_ne
  have htO : t ∈ O := ht
  have : (⟨t, htO⟩ : ↥O) ∈ Asub := by rw [hAsub_univ]; exact Set.mem_univ _
  exact (this.2).2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem expMapIntrinsic_eq_expMap_of_small
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T2Space (TangentBundle I M)]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {v : TangentSpace I q},
      Real.sqrt (g.inner q (v : E) (v : E)) < ρ →
      (∀ t ∈ Set.Ioo (-1 : ℝ) 2,
        intrinsicGeodesic (I := I) g hEnorm q v t ∈ (chartAt H q).source) →
      expMapIntrinsic (I := I) g hEnorm q v = expMap (I := I) g q v := by
  classical
  obtain ⟨c, hc_pos, hcoerc⟩ := gq_coercive (I := I) g q
  obtain ⟨ρ₁, hρ₁_pos, hdata⟩ := exists_maximalGeodesic_local_properties (I := I) g q
  set R : ℝ := min ρ₁ (DifferentialGeometry.Geometry.Riemannian.expMapC2Radius (I := I) g q)
    with hR_def
  have hR_pos : 0 < R :=
    lt_min hρ₁_pos (DifferentialGeometry.Geometry.Riemannian.expMapC2Radius_pos (I := I) g q)
  refine ⟨Real.sqrt c * R, mul_pos (Real.sqrt_pos.mpr hc_pos) hR_pos, ?_⟩
  intro v hv hsrc_I
  set vE : E := (v : E) with hvE_def
  have hvE : ‖vE‖ < R := by
    have hsq : g.inner q vE vE < (Real.sqrt c * R) ^ 2 := by
      have := Real.lt_sq_of_sqrt_lt (x := g.inner q vE vE) hv
      simpa using this
    have hRsq : (Real.sqrt c * R) ^ 2 = c * R ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc_pos.le]
    rw [hRsq] at hsq
    have hcoerc_v : c * ‖vE‖ ^ 2 ≤ g.inner q vE vE := hcoerc vE
    have hlt : c * ‖vE‖ ^ 2 < c * R ^ 2 := lt_of_le_of_lt hcoerc_v hsq
    have hsq_lt : ‖vE‖ ^ 2 < R ^ 2 := lt_of_mul_lt_mul_left hlt hc_pos.le
    nlinarith [norm_nonneg vE, hsq_lt, hR_pos]
  have hv₁ : ‖vE‖ < ρ₁ := lt_of_lt_of_le hvE (min_le_left _ _)
  have hv₂ : ‖vE‖ <
      DifferentialGeometry.Geometry.Riemannian.expMapC2Radius (I := I) g q :=
    lt_of_lt_of_le hvE (min_le_right _ _)
  obtain ⟨a, b, ha, hb, hcont_M, hvel_M, hsrcM⟩ := hdata hv₁
  set a' : ℝ := max a (-1) with ha'_def
  set b' : ℝ := min b 2 with hb'_def
  have ha' : a' < 0 := by rw [ha'_def]; exact max_lt ha (by norm_num)
  have hb' : 1 < b' := by rw [hb'_def]; exact lt_min hb (by norm_num)
  have hIoo'_sub_ab : Set.Ioo a' b' ⊆ Set.Ioo a b := by
    intro x hx
    exact ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
  have hIoo'_sub_12 : Set.Ioo a' b' ⊆ Set.Ioo (-1 : ℝ) 2 := by
    intro x hx
    exact ⟨lt_of_le_of_lt (le_max_right _ _) hx.1, lt_of_lt_of_le hx.2 (min_le_right _ _)⟩
  refine expMapIntrinsic_eq_expMap_of_geodesicOn (I := I) g hEnorm q v ha' hb'
    (hcont_M.mono hIoo'_sub_ab) ?_ hvel_M ?_ ?_
  · intro t ht
    exact DifferentialGeometry.Geometry.Riemannian.radial_hasGeodesicEquationAt_of_norm_lt_radius
      (I := I) g q hv₂ t (hIoo'_sub_12 ht)
  · intro t ht
    exact hsrcM t (hIoo'_sub_ab ht)
  · intro t ht
    exact hsrc_I t (hIoo'_sub_12 ht)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exp_eq_intr_of_small
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T2Space (TangentBundle I M)]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q : M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {v : TangentSpace I q},
      Real.sqrt (g.inner q (v : E) (v : E)) < ρ →
      expMap (I := I) g q v = expMapIntrinsic (I := I) g hEnorm q v := by
  classical
  obtain ⟨ρ₁, hρ₁_pos, heq⟩ := expMapIntrinsic_eq_expMap_of_small (I := I) g hEnorm q
  obtain ⟨ρ₂, hρ₂_pos, hsrc⟩ := intrinsicGeodesic_foot_in_source_of_small (I := I) g hEnorm q
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁_pos hρ₂_pos, ?_⟩
  intro v hv
  exact (heq (lt_of_lt_of_le hv (min_le_left _ _))
    (hsrc (lt_of_lt_of_le hv (min_le_right _ _)))).symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
 [RiemannianBundle (fun x : M => TangentSpace I x)] in
private theorem hasGeodesicEquationAt_comp_const_smul
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} (c t : ℝ)
    (hgeo : Geodesic.HasGeodesicEquationAt (I := I) g γ (c * t)) :
    Geodesic.HasGeodesicEquationAt (I := I) g (fun s => γ (c * s)) t := by
  classical
  obtain ⟨v, a, hv, hev, ha, hid⟩ := hgeo
  set η : ℝ → M := fun s => γ (c * s) with hη_def
  have hηt : η t = γ (c * t) := rfl
  have hcl_eq : Geodesic.chartLocalCurve (I := I) η t
      = (Geodesic.chartLocalCurve (I := I) γ (c * t)) ∘ (fun s => c * s) := by
    funext s
    simp only [Geodesic.chartLocalCurve_def, Function.comp_apply, hη_def]
  set w : ℝ → E := Geodesic.chartLocalCurve (I := I) γ (c * t) with hw_def
  have haff : ∀ s : ℝ, HasDerivAt (fun r : ℝ => c * r) c s := fun s => by
    simpa using (hasDerivAt_id s).const_mul c
  have hv' : HasDerivAt (Geodesic.chartLocalCurve (I := I) η t) (c • v) t := by
    rw [hcl_eq]
    have hcomp : HasDerivAt (w ∘ (fun s => c * s)) (c • v) t := by
      have := (hv).scomp t (haff t)
      simpa [hw_def] using this
    exact hcomp
  have hev' : ∀ᶠ s in 𝓝 t,
      HasDerivAt (Geodesic.chartLocalCurve (I := I) η t)
        (deriv (Geodesic.chartLocalCurve (I := I) η t) s) s := by
    have hpb : Filter.Tendsto (fun s : ℝ => c * s) (𝓝 t) (𝓝 (c * t)) := by
      have := (haff t).continuousAt
      simpa [hη_def] using this.tendsto
    filter_upwards [hpb.eventually hev] with s hs
    have hcomp : HasDerivAt (w ∘ (fun r => c * r)) (c • deriv w (c * s)) s :=
      hs.scomp s (haff s)
    have hcls : HasDerivAt (Geodesic.chartLocalCurve (I := I) η t)
        (c • deriv w (c * s)) s := by rw [hcl_eq]; exact hcomp
    rwa [hcls.deriv]
  have hderiv_eq : (fun s => deriv (Geodesic.chartLocalCurve (I := I) η t) s)
      =ᶠ[𝓝 t] (fun s => c • deriv w (c * s)) := by
    have hpb : Filter.Tendsto (fun s : ℝ => c * s) (𝓝 t) (𝓝 (c * t)) := by
      have := (haff t).continuousAt
      simpa using this.tendsto
    filter_upwards [hpb.eventually hev] with s hs
    have hcomp : HasDerivAt (w ∘ (fun r => c * r)) (c • deriv w (c * s)) s :=
      hs.scomp s (haff s)
    have hcls : HasDerivAt (Geodesic.chartLocalCurve (I := I) η t)
        (c • deriv w (c * s)) s := by rw [hcl_eq]; exact hcomp
    exact hcls.deriv
  have ha' : HasDerivAt (fun s => deriv (Geodesic.chartLocalCurve (I := I) η t) s)
      (c • (c • a)) t := by
    have hinner : HasDerivAt (fun s => deriv w (c * s)) (c • a) t := by
      have := ha.scomp t (haff t)
      simpa [hw_def, Function.comp_def] using this
    have houter : HasDerivAt (fun s => c • deriv w (c * s)) (c • (c • a)) t :=
      hinner.const_smul c
    exact houter.congr_of_eventuallyEq hderiv_eq
  have hfoot : (fun s => γ (c * s)) t = γ (c * t) := rfl
  have hbase : extChartAt I (η t) (η t) = extChartAt I (γ (c * t)) (γ (c * t)) := by
    rw [hηt]
  refine ⟨c • v, c • (c • a), hv', hev', ha', ?_⟩
  have hΓ : Geodesic.chartChristoffelContraction (I := I) g (η t) (c • v) (c • v)
        (extChartAt I (η t) (η t))
      = (c * c) • Geodesic.chartChristoffelContraction (I := I) g (γ (c * t)) v v
        (extChartAt I (γ (c * t)) (γ (c * t))) := by
    rw [hηt, hbase]
    exact Geodesic.chartChristoffelContraction_smul_smul (I := I) g (γ (c * t)) c v _
  rw [hΓ]
  have hcc : c • (c • a) = (c * c) • a := by rw [smul_smul]
  rw [hcc, ← smul_add, hid, smul_zero]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [NeZero (Module.finrank ℝ E)] in
private theorem geodesic_eventuallyEq_of_initial_local
    (g : SmoothRiemannianMetric I M) {γ₁ γ₂ : ℝ → M} {t₀ : ℝ}
    (hγ₁_cont : Continuous γ₁) (hγ₂_cont : Continuous γ₂)
    (hgeo₁ : Geodesic.IsGeodesic (I := I) g γ₁)
    (hgeo₂ : Geodesic.IsGeodesic (I := I) g γ₂)
    (h0 : γ₁ t₀ = γ₂ t₀)
    (hvel : deriv (chartCurve (I := I) (γ₁ t₀) γ₁) t₀
        = deriv (chartCurve (I := I) (γ₁ t₀) γ₂) t₀) :
    γ₁ =ᶠ[𝓝 t₀] γ₂ := by
  classical
  set q : M := γ₁ t₀ with hq_def
  set O : Set ℝ := γ₁ ⁻¹' (chartAt H q).source ∩ γ₂ ⁻¹' (chartAt H q).source with hO_def
  have hO_open : IsOpen O :=
    ((chartAt H q).open_source.preimage hγ₁_cont).inter
      ((chartAt H q).open_source.preimage hγ₂_cont)
  have hq_source : q ∈ (chartAt H q).source := mem_chart_source H q
  have htO : t₀ ∈ O := by
    refine ⟨?_, ?_⟩
    · change γ₁ t₀ ∈ (chartAt H q).source; exact hq_source
    · change γ₂ t₀ ∈ (chartAt H q).source; rw [← h0]; exact hq_source
  have hsrc₁ : ∀ s ∈ O, γ₁ s ∈ (chartAt H q).source := fun s hs => hs.1
  have hsrc₂ : ∀ s ∈ O, γ₂ s ∈ (chartAt H q).source := fun s hs => hs.2
  have hgeo₁' : ∀ s ∈ O, Geodesic.HasGeodesicEquationAt (I := I) g γ₁ s :=
    fun s _ => hgeo₁ s
  have hgeo₂' : ∀ s ∈ O, Geodesic.HasGeodesicEquationAt (I := I) g γ₂ s :=
    fun s _ => hgeo₂ s
  have hphase :
      (chartCurve (I := I) q γ₁ t₀, deriv (chartCurve (I := I) q γ₁) t₀)
        = (chartCurve (I := I) q γ₂ t₀, deriv (chartCurve (I := I) q γ₂) t₀) := by
    have hfst : chartCurve (I := I) q γ₁ t₀ = chartCurve (I := I) q γ₂ t₀ := by
      rw [chartCurve_def, chartCurve_def, ← hq_def, h0]
    have hsnd : deriv (chartCurve (I := I) q γ₁) t₀ = deriv (chartCurve (I := I) q γ₂) t₀ := by
      rw [hq_def]; exact hvel
    rw [hfst, hsnd]
  exact geodesic_eventuallyEq_of_chartPhase_eq (I := I) g q hO_open htO
    hγ₁_cont.continuousOn hγ₂_cont.continuousOn hsrc₁ hsrc₂ hgeo₁' hgeo₂' hphase

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [NeZero (Module.finrank ℝ E)] in
theorem isGeodesic_eq_of_initial
    (g : SmoothRiemannianMetric I M) {Γ₁ Γ₂ : ℝ → M}
    (h₁ : Geodesic.IsGeodesic (I := I) g Γ₁) (h₂ : Geodesic.IsGeodesic (I := I) g Γ₂)
    (hc₁ : Continuous Γ₁) (hc₂ : Continuous Γ₂)
    (h0 : Γ₁ 0 = Γ₂ 0)
    (hv : (mfderiv 𝓘(ℝ, ℝ) I Γ₁ 0 (1 : ℝ) : E) = (mfderiv 𝓘(ℝ, ℝ) I Γ₂ 0 (1 : ℝ) : E)) :
    Γ₁ = Γ₂ := by
  classical
  have hC1₁ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 Γ₁ Set.univ :=
    HopfRinow.isGeodesicOn_contMDiffOn_one (I := I) g isOpen_univ
      (h₁.isGeodesicOn Set.univ) hc₁.continuousOn
  have hC1₂ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 Γ₂ Set.univ :=
    HopfRinow.isGeodesicOn_contMDiffOn_one (I := I) g isOpen_univ
      (h₂.isGeodesicOn Set.univ) hc₂.continuousOn
  have hmdiff₁ : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I Γ₁ t :=
    fun t => (hC1₁.contMDiffAt (Filter.univ_mem)).mdifferentiableAt (by norm_num)
  have hmdiff₂ : ∀ t, MDifferentiableAt 𝓘(ℝ, ℝ) I Γ₂ t :=
    fun t => (hC1₂.contMDiffAt (Filter.univ_mem)).mdifferentiableAt (by norm_num)
  set S : Set ℝ := {t | Γ₁ =ᶠ[𝓝 t] Γ₂} with hS_def
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    rcases Filter.eventually_iff_exists_mem.mp ht with ⟨U, hU_nhds, hU_eq⟩
    rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, htV⟩
    refine Filter.mem_of_superset (hV_open.mem_nhds htV) ?_
    intro s hsV
    exact Filter.eventually_iff_exists_mem.mpr
      ⟨V, hV_open.mem_nhds hsV, fun r hrV => hU_eq r (hVU hrV)⟩
  have hfeet_closed : IsClosed {t : ℝ | Γ₁ t = Γ₂ t} :=
    isClosed_eq hc₁ hc₂
  have hS_sub_feet : S ⊆ {t : ℝ | Γ₁ t = Γ₂ t} := by
    intro t ht; exact ht.self_of_nhds
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro t ht
    have hfeet_t : Γ₁ t = Γ₂ t := by
      have : t ∈ closure {s : ℝ | Γ₁ s = Γ₂ s} :=
        closure_mono hS_sub_feet ht
      rwa [hfeet_closed.closure_eq] at this
    set q : M := Γ₁ t with hq_def
    set O : Set ℝ := Γ₁ ⁻¹' (chartAt H q).source ∩ Γ₂ ⁻¹' (chartAt H q).source with hO_def
    have hO_open : IsOpen O :=
      ((chartAt H q).open_source.preimage hc₁).inter
        ((chartAt H q).open_source.preimage hc₂)
    have hq_source : q ∈ (chartAt H q).source := mem_chart_source H q
    have htO : t ∈ O := by
      refine ⟨?_, ?_⟩
      · change Γ₁ t ∈ (chartAt H q).source; exact hq_source
      · change Γ₂ t ∈ (chartAt H q).source; rw [← hfeet_t]; exact hq_source
    have hsrc₁ : ∀ s ∈ O, Γ₁ s ∈ (chartAt H q).source := fun s hs => hs.1
    have hsrc₂ : ∀ s ∈ O, Γ₂ s ∈ (chartAt H q).source := fun s hs => hs.2
    have hgeo₁ : ∀ s ∈ O, Geodesic.HasGeodesicEquationAt (I := I) g Γ₁ s :=
      fun s _ => h₁ s
    have hgeo₂ : ∀ s ∈ O, Geodesic.HasGeodesicEquationAt (I := I) g Γ₂ s :=
      fun s _ => h₂ s
    set c₁ : ℝ → E × E :=
      fun s => (chartCurve (I := I) q Γ₁ s, deriv (chartCurve (I := I) q Γ₁) s) with hc₁_def
    set c₂ : ℝ → E × E :=
      fun s => (chartCurve (I := I) q Γ₂ s, deriv (chartCurve (I := I) q Γ₂) s) with hc₂_def
    have hc₁_contOn : ContinuousOn c₁ O := fun s hs =>
      (chartPhase_continuousAt_of_geodesicOn (I := I) g q hO_open hs hc₁.continuousOn
        hsrc₁ hgeo₁).continuousWithinAt
    have hc₂_contOn : ContinuousOn c₂ O := fun s hs =>
      (chartPhase_continuousAt_of_geodesicOn (I := I) g q hO_open hs hc₂.continuousOn
        hsrc₂ hgeo₂).continuousWithinAt
    have hc_eqOn : Set.EqOn c₁ c₂ (S ∩ O) := by
      intro s hs
      have hloc : Γ₁ =ᶠ[𝓝 s] Γ₂ := hs.1
      have hcc : chartCurve (I := I) q Γ₁ =ᶠ[𝓝 s] chartCurve (I := I) q Γ₂ := by
        filter_upwards [hloc] with r hr
        rw [chartCurve_def, chartCurve_def, hr]
      have hfst : chartCurve (I := I) q Γ₁ s = chartCurve (I := I) q Γ₂ s := by
        rw [chartCurve_def, chartCurve_def, hloc.self_of_nhds]
      have hsnd : deriv (chartCurve (I := I) q Γ₁) s = deriv (chartCurve (I := I) q Γ₂) s :=
        Filter.EventuallyEq.deriv_eq hcc
      simp only [hc₁_def, hc₂_def, hfst, hsnd]
    have ht_closSO : t ∈ closure (S ∩ O) := by
      rw [mem_closure_iff_nhds]
      intro u hu
      have huO : u ∩ O ∈ 𝓝 t := Filter.inter_mem hu (hO_open.mem_nhds htO)
      rcases (mem_closure_iff_nhds.mp ht) (u ∩ O) huO with ⟨z, hz_uO, hz_S⟩
      exact ⟨z, hz_uO.1, hz_S, hz_uO.2⟩
    have hc_t : c₁ t = c₂ t := by
      set W : Set ℝ := (S ∩ O) ∪ {t} with hW_def
      have hW_sub_O : W ⊆ O := by
        rintro s (hs | hs)
        · exact hs.2
        · rw [Set.mem_singleton_iff.mp hs]; exact htO
      have hSO_sub_W : (S ∩ O) ⊆ W := Set.subset_union_left
      have hW_sub_clos : W ⊆ closure (S ∩ O) := by
        rintro s (hs | hs)
        · exact subset_closure hs
        · rw [Set.mem_singleton_iff.mp hs]; exact ht_closSO
      have heqW : Set.EqOn c₁ c₂ W :=
        hc_eqOn.of_subset_closure (hc₁_contOn.mono hW_sub_O) (hc₂_contOn.mono hW_sub_O)
          hSO_sub_W hW_sub_clos
      exact heqW (Set.mem_union_right _ rfl)
    have hvel_t : deriv (chartCurve (I := I) q Γ₁) t = deriv (chartCurve (I := I) q Γ₂) t := by
      have := congrArg Prod.snd hc_t
      simpa [hc₁_def, hc₂_def] using this
    have : Γ₁ =ᶠ[𝓝 t] Γ₂ :=
      geodesic_eventuallyEq_of_initial_local (I := I) g hc₁ hc₂ h₁ h₂ hfeet_t
        (by rw [hq_def] at hvel_t; exact hvel_t)
    exact this
  have h0S : (0 : ℝ) ∈ S := by
    set q : M := Γ₁ 0 with hq_def
    have hv₁ : deriv (chartCurve (I := I) q Γ₁) 0
        = ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ q)
            (mfderiv 𝓘(ℝ, ℝ) I Γ₁ 0 (1 : ℝ) : E) :=
      chartCurve_deriv_zero_eq (I := I) q (hmdiff₁ 0) rfl rfl
    have hv₂ : deriv (chartCurve (I := I) q Γ₂) 0
        = ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ q)
            (mfderiv 𝓘(ℝ, ℝ) I Γ₂ 0 (1 : ℝ) : E) :=
      chartCurve_deriv_zero_eq (I := I) q (hmdiff₂ 0) h0.symm rfl
    have hvel0 : deriv (chartCurve (I := I) q Γ₁) 0
        = deriv (chartCurve (I := I) q Γ₂) 0 := by
      rw [hv₁, hv₂, hv]
    exact geodesic_eventuallyEq_of_initial_local (I := I) g hc₁ hc₂ h₁ h₂ h0
      (by rw [hq_def] at hvel0; exact hvel0)
  have hS_clopen : IsClopen S := ⟨hS_closed, hS_open⟩
  have hS_univ : S = Set.univ := hS_clopen.eq_univ ⟨0, h0S⟩
  funext t
  have htS : t ∈ S := by rw [hS_univ]; exact Set.mem_univ t
  exact htS.self_of_nhds

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] in
theorem geo_eqOn_of_initial
    (g : SmoothRiemannianMetric I M) {Γ₁ Γ₂ : ℝ → M} {O : Set ℝ}
    (hO_open : IsOpen O) (hO_conn : IsPreconnected O) (h0O : (0 : ℝ) ∈ O)
    (h₁ : Geodesic.IsGeodesicOn (I := I) g Γ₁ O)
    (h₂ : Geodesic.IsGeodesicOn (I := I) g Γ₂ O)
    (hc₁ : ContinuousOn Γ₁ O) (hc₂ : ContinuousOn Γ₂ O)
    (h0 : Γ₁ 0 = Γ₂ 0)
    (hv : (mfderiv 𝓘(ℝ, ℝ) I Γ₁ 0 (1 : ℝ) : E) =
      (mfderiv 𝓘(ℝ, ℝ) I Γ₂ 0 (1 : ℝ) : E)) :
    Set.EqOn Γ₁ Γ₂ O := by
  classical
  have hC1₁ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 Γ₁ O :=
    (Geodesic.isGeodesicOn_contMDiffOn_infty (I := I) g hO_open h₁ hc₁).of_le
      (ENat.LEInfty.out (m := (1 : WithTop ℕ∞)))
  have hC1₂ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 Γ₂ O :=
    (Geodesic.isGeodesicOn_contMDiffOn_infty (I := I) g hO_open h₂ hc₂).of_le
      (ENat.LEInfty.out (m := (1 : WithTop ℕ∞)))
  have hmdiff₁ : ∀ t ∈ O, MDifferentiableAt 𝓘(ℝ, ℝ) I Γ₁ t := fun t ht =>
    (hC1₁.contMDiffAt (hO_open.mem_nhds ht)).mdifferentiableAt (by norm_num)
  have hmdiff₂ : ∀ t ∈ O, MDifferentiableAt 𝓘(ℝ, ℝ) I Γ₂ t := fun t ht =>
    (hC1₂.contMDiffAt (hO_open.mem_nhds ht)).mdifferentiableAt (by norm_num)
  set S : Set (↥O) :=
    {x | Γ₁ =ᶠ[𝓝 (x : ℝ)] Γ₂} with hS_def
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases Filter.eventually_iff_exists_mem.mp hx with ⟨U, hU_nhds, hU_eq⟩
    rcases mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hxV⟩
    have hmem : Subtype.val ⁻¹' V ∈ 𝓝 x :=
      (hV_open.preimage continuous_subtype_val).mem_nhds hxV
    refine Filter.mem_of_superset hmem ?_
    intro y hy
    exact Filter.eventually_iff_exists_mem.mpr
      ⟨V, hV_open.mem_nhds hy, fun r hr => hU_eq r (hVU hr)⟩
  have hP_closed : IsClosed {x : ↥O | Γ₁ (x : ℝ) = Γ₂ (x : ℝ)} := by
    have hΓ₁_sub : Continuous (fun x : ↥O => Γ₁ (x : ℝ)) :=
      hc₁.comp_continuous continuous_subtype_val (fun x => x.2)
    have hΓ₂_sub : Continuous (fun x : ↥O => Γ₂ (x : ℝ)) :=
      hc₂.comp_continuous continuous_subtype_val (fun x => x.2)
    exact isClosed_eq hΓ₁_sub hΓ₂_sub
  have hS_closed : IsClosed S := by
    rw [isClosed_iff_clusterPt]
    intro x hx
    have hx_closure : x ∈ closure S := mem_closure_iff_clusterPt.mpr hx
    have hS_sub_P : S ⊆ {y : ↥O | Γ₁ (y : ℝ) = Γ₂ (y : ℝ)} := by
      intro y hy
      exact hy.self_of_nhds
    have hfeet : Γ₁ (x : ℝ) = Γ₂ (x : ℝ) :=
      hP_closed.closure_subset (closure_mono hS_sub_P hx_closure)
    set q : M := Γ₁ (x : ℝ) with hq_def
    have hq_source : q ∈ (chartAt H q).source := mem_chart_source H q
    have hΓ₁_contAt : ContinuousAt Γ₁ (x : ℝ) :=
      (hc₁ (x : ℝ) x.2).continuousAt (hO_open.mem_nhds x.2)
    have hΓ₂_contAt : ContinuousAt Γ₂ (x : ℝ) :=
      (hc₂ (x : ℝ) x.2).continuousAt (hO_open.mem_nhds x.2)
    have hsrc₁_nhds : Γ₁ ⁻¹' (chartAt H q).source ∈ 𝓝 (x : ℝ) :=
      hΓ₁_contAt (by rw [hq_def]; exact (chartAt H q).open_source.mem_nhds hq_source)
    have hsrc₂_nhds : Γ₂ ⁻¹' (chartAt H q).source ∈ 𝓝 (x : ℝ) :=
      hΓ₂_contAt ((chartAt H q).open_source.mem_nhds (by
        rw [← hfeet]
        exact hq_source))
    have hnbhd : O ∩ (Γ₁ ⁻¹' (chartAt H q).source ∩
        Γ₂ ⁻¹' (chartAt H q).source) ∈ 𝓝 (x : ℝ) :=
      Filter.inter_mem (hO_open.mem_nhds x.2) (Filter.inter_mem hsrc₁_nhds hsrc₂_nhds)
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hnbhd
    have hU_sub_O : U ⊆ O := fun y hy => (hU_sub hy).1
    have hsrc₁ : ∀ y ∈ U, Γ₁ y ∈ (chartAt H q).source :=
      fun y hy => (hU_sub hy).2.1
    have hsrc₂ : ∀ y ∈ U, Γ₂ y ∈ (chartAt H q).source :=
      fun y hy => (hU_sub hy).2.2
    have hphase₁ : ContinuousAt
        (fun r => (chartCurve (I := I) q Γ₁ r,
          deriv (chartCurve (I := I) q Γ₁) r)) (x : ℝ) :=
      chartPhase_continuousAt_of_geodesicOn (I := I) g q hU_open hxU
        (hc₁.mono hU_sub_O) hsrc₁ (fun y hy => h₁ y (hU_sub_O hy))
    have hphase₂ : ContinuousAt
        (fun r => (chartCurve (I := I) q Γ₂ r,
          deriv (chartCurve (I := I) q Γ₂) r)) (x : ℝ) :=
      chartPhase_continuousAt_of_geodesicOn (I := I) g q hU_open hxU
        (hc₂.mono hU_sub_O) hsrc₂ (fun y hy => h₂ y (hU_sub_O hy))
    set c₁ : ↥O → E × E := fun y =>
      (chartCurve (I := I) q Γ₁ (y : ℝ), deriv (chartCurve (I := I) q Γ₁) (y : ℝ))
      with hc₁_def
    set c₂ : ↥O → E × E := fun y =>
      (chartCurve (I := I) q Γ₂ (y : ℝ), deriv (chartCurve (I := I) q Γ₂) (y : ℝ))
      with hc₂_def
    have hc₁_cont : ContinuousAt c₁ x := by
      rw [hc₁_def]
      exact hphase₁.comp continuousAt_subtype_val
    have hc₂_cont : ContinuousAt c₂ x := by
      rw [hc₂_def]
      exact hphase₂.comp continuousAt_subtype_val
    have hc_eq : ∀ y ∈ S, c₁ y = c₂ y := by
      intro y hy
      have hcc : chartCurve (I := I) q Γ₁ =ᶠ[𝓝 (y : ℝ)]
          chartCurve (I := I) q Γ₂ := by
        filter_upwards [hy] with r hr
        simp only [chartCurve_def, hr]
      have hfst : chartCurve (I := I) q Γ₁ (y : ℝ) =
          chartCurve (I := I) q Γ₂ (y : ℝ) := hcc.self_of_nhds
      have hsnd : deriv (chartCurve (I := I) q Γ₁) (y : ℝ) =
          deriv (chartCurve (I := I) q Γ₂) (y : ℝ) :=
        Filter.EventuallyEq.deriv_eq hcc
      simp only [hc₁_def, hc₂_def, hfst, hsnd]
    let l : Filter (↥O) := 𝓝 x ⊓ 𝓟 S
    let : NeBot l := hx
    have hS_mem : S ∈ l := by
      rw [show l = 𝓝 x ⊓ 𝓟 S by rfl]
      exact Filter.mem_inf_of_right (by simp)
    have hc_event : c₁ =ᶠ[l] c₂ := by
      filter_upwards [hS_mem] with y hy
      exact hc_eq y hy
    have hc_at : c₁ x = c₂ x :=
      tendsto_nhds_unique_of_eventuallyEq
        (hc₁_cont.mono_left inf_le_left) (hc₂_cont.mono_left inf_le_left) hc_event
    have hphase :
        (chartCurve (I := I) q Γ₁ (x : ℝ), deriv (chartCurve (I := I) q Γ₁) (x : ℝ)) =
          (chartCurve (I := I) q Γ₂ (x : ℝ), deriv (chartCurve (I := I) q Γ₂) (x : ℝ)) := by
      simpa [hc₁_def, hc₂_def] using hc_at
    exact geodesic_eventuallyEq_of_chartPhase_eq (I := I) g q hU_open hxU
      (hc₁.mono hU_sub_O) (hc₂.mono hU_sub_O) hsrc₁ hsrc₂
      (fun y hy => h₁ y (hU_sub_O hy)) (fun y hy => h₂ y (hU_sub_O hy)) hphase
  have h0S : (⟨0, h0O⟩ : ↥O) ∈ S := by
    set q : M := Γ₁ 0 with hq_def
    have hv₁ : deriv (chartCurve (I := I) q Γ₁) 0 =
        ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ q)
          (mfderiv 𝓘(ℝ, ℝ) I Γ₁ 0 (1 : ℝ) : E) :=
      chartCurve_deriv_zero_eq (I := I) q (hmdiff₁ 0 h0O) rfl rfl
    have hv₂ : deriv (chartCurve (I := I) q Γ₂) 0 =
        ((trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ q)
          (mfderiv 𝓘(ℝ, ℝ) I Γ₂ 0 (1 : ℝ) : E) :=
      chartCurve_deriv_zero_eq (I := I) q (hmdiff₂ 0 h0O) h0.symm rfl
    have hvel : deriv (chartCurve (I := I) q Γ₁) 0 =
        deriv (chartCurve (I := I) q Γ₂) 0 := by rw [hv₁, hv₂, hv]
    have hq_source : q ∈ (chartAt H q).source := mem_chart_source H q
    have hΓ₁_contAt : ContinuousAt Γ₁ 0 :=
      (hc₁ 0 h0O).continuousAt (hO_open.mem_nhds h0O)
    have hΓ₂_contAt : ContinuousAt Γ₂ 0 :=
      (hc₂ 0 h0O).continuousAt (hO_open.mem_nhds h0O)
    have hsrc₁_nhds : Γ₁ ⁻¹' (chartAt H q).source ∈ 𝓝 (0 : ℝ) :=
      hΓ₁_contAt (by rw [hq_def]; exact (chartAt H q).open_source.mem_nhds hq_source)
    have hsrc₂_nhds : Γ₂ ⁻¹' (chartAt H q).source ∈ 𝓝 (0 : ℝ) :=
      hΓ₂_contAt ((chartAt H q).open_source.mem_nhds (by
        rw [← h0]
        exact hq_source))
    have hnbhd : O ∩ (Γ₁ ⁻¹' (chartAt H q).source ∩
        Γ₂ ⁻¹' (chartAt H q).source) ∈ 𝓝 (0 : ℝ) :=
      Filter.inter_mem (hO_open.mem_nhds h0O) (Filter.inter_mem hsrc₁_nhds hsrc₂_nhds)
    obtain ⟨U, hU_sub, hU_open, h0U⟩ := mem_nhds_iff.mp hnbhd
    have hU_sub_O : U ⊆ O := fun y hy => (hU_sub hy).1
    have hsrc₁ : ∀ y ∈ U, Γ₁ y ∈ (chartAt H q).source :=
      fun y hy => (hU_sub hy).2.1
    have hsrc₂ : ∀ y ∈ U, Γ₂ y ∈ (chartAt H q).source :=
      fun y hy => (hU_sub hy).2.2
    have hphase :
        (chartCurve (I := I) q Γ₁ 0, deriv (chartCurve (I := I) q Γ₁) 0) =
          (chartCurve (I := I) q Γ₂ 0, deriv (chartCurve (I := I) q Γ₂) 0) := by
      have hfst : chartCurve (I := I) q Γ₁ 0 = chartCurve (I := I) q Γ₂ 0 := by
        simpa only [chartCurve_def] using congrArg (extChartAt I q) h0
      rw [hfst, hvel]
    exact geodesic_eventuallyEq_of_chartPhase_eq (I := I) g q hU_open h0U
      (hc₁.mono hU_sub_O) (hc₂.mono hU_sub_O) hsrc₁ hsrc₂
      (fun y hy => h₁ y (hU_sub_O hy)) (fun y hy => h₂ y (hU_sub_O hy)) hphase
  have : PreconnectedSpace (↥O) := isPreconnected_iff_preconnectedSpace.mp hO_conn
  have hS_univ : S = Set.univ := (show IsClopen S from ⟨hS_closed, hS_open⟩).eq_univ
    ⟨⟨0, h0O⟩, h0S⟩
  intro t ht
  have htS : (⟨t, ht⟩ : ↥O) ∈ S := by rw [hS_univ]; exact Set.mem_univ _
  exact htS.self_of_nhds

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem geo_end_eq_intr
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q : M) (v : TangentSpace I q) {Γ : ℝ → M}
    (hcont : ContinuousOn Γ (Set.Icc (-1 : ℝ) 1))
    (hgeo : Geodesic.IsGeodesicOn (I := I) g Γ (Set.Ioo (-1 : ℝ) 1))
    (h0 : Γ 0 = q)
    (hv : (mfderiv 𝓘(ℝ, ℝ) I Γ 0 (1 : ℝ) : E) = (v : E)) :
    Γ 1 = expMapIntrinsic (I := I) g hEnorm q v := by
  let γI : ℝ → M := intrinsicGeodesic (I := I) g hEnorm q v
  have hO_sub : Set.Ioo (-1 : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 := fun _ ht =>
    ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hEq : Set.EqOn Γ γI (Set.Ioo (-1 : ℝ) 1) := by
    apply geo_eqOn_of_initial (I := I) g isOpen_Ioo isPreconnected_Ioo
      (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num) hgeo
      ((intrinsicGeodesic_isGeodesic (I := I) g hEnorm q v).isGeodesicOn _)
      (hcont.mono hO_sub)
      (intrinsicGeodesic_continuous (I := I) g hEnorm q v).continuousOn
    · simp [h0]
    · have hγv : (mfderiv 𝓘(ℝ, ℝ) I γI 0 (1 : ℝ) : E) = (v : E) := by
        exact intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm q v
      exact hv.trans hγv.symm
  have h1_closure : (1 : ℝ) ∈ closure (Set.Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    norm_num
  let : NeBot (𝓝[Set.Ioo (-1 : ℝ) 1] (1 : ℝ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp h1_closure
  have hΓ_lim : Filter.Tendsto Γ (𝓝[Set.Ioo (-1 : ℝ) 1] (1 : ℝ)) (𝓝 (Γ 1)) :=
    (hcont 1 (by norm_num)).mono hO_sub
  have hγI_lim : Filter.Tendsto γI (𝓝[Set.Ioo (-1 : ℝ) 1] (1 : ℝ)) (𝓝 (γI 1)) :=
    (intrinsicGeodesic_continuous (I := I) g hEnorm q v).continuousAt.continuousWithinAt
  have hevent : Γ =ᶠ[𝓝[Set.Ioo (-1 : ℝ) 1] (1 : ℝ)] γI := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hEq ht
  have : Γ 1 = γI 1 := tendsto_nhds_unique_of_eventuallyEq hΓ_lim hγI_lim hevent
  simpa [γI, expMapIntrinsic] using this

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsicGeodesic_smul
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : TangentSpace I p) (t : ℝ) :
    intrinsicGeodesic (I := I) g hEnorm p (t • u) 1
      = intrinsicGeodesic (I := I) g hEnorm p u t := by
  classical
  set φ : ℝ → M := intrinsicGeodesic (I := I) g hEnorm p u with hφ_def
  set Γrep : ℝ → M := fun s => φ (t * s) with hΓrep_def
  have hφ_geo : Geodesic.IsGeodesic (I := I) g φ :=
    intrinsicGeodesic_isGeodesic (I := I) g hEnorm p u
  have hφ_cont : Continuous φ := intrinsicGeodesic_continuous (I := I) g hEnorm p u
  have hφ0 : φ 0 = p := intrinsicGeodesic_zero (I := I) g hEnorm p u
  have hφ_mdiff0 : MDifferentiableAt 𝓘(ℝ, ℝ) I φ 0 :=
    ((intrinsicGeodesic_contMDiffOn (I := I) g hEnorm p u).contMDiffAt
      (Filter.univ_mem)).mdifferentiableAt (by norm_num)
  have hφv : (mfderiv 𝓘(ℝ, ℝ) I φ 0 (1 : ℝ) : E) = (u : E) :=
    intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm p u
  have hΓrep_geo : Geodesic.IsGeodesic (I := I) g Γrep := by
    intro s
    exact hasGeodesicEquationAt_comp_const_smul (I := I) g t s (hφ_geo (t * s))
  have hΓrep_cont : Continuous Γrep := hφ_cont.comp (by fun_prop)
  have hΓrep0 : Γrep 0 = p := by rw [hΓrep_def]; simp only [mul_zero]; exact hφ0
  have hscale_fderiv : HasFDerivAt (fun s : ℝ => t * s)
      (t • ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) := by
    simpa [mul_comm] using ((hasFDerivAt_id (0 : ℝ)).const_mul t)
  have hscale_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun s : ℝ => t * s) 0 :=
    hscale_fderiv.differentiableAt.mdifferentiableAt
  have hφ_at : HasMFDerivAt 𝓘(ℝ, ℝ) I φ (t * (0 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I φ 0) := by
    rw [mul_zero]; exact hφ_mdiff0.hasMFDerivAt
  have hΓrep_mfderiv : mfderiv 𝓘(ℝ, ℝ) I Γrep 0
      = (mfderiv 𝓘(ℝ, ℝ) I φ 0).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t * s) 0) := by
    rw [hΓrep_def]
    exact (hφ_at.comp 0 hscale_mdiff.hasMFDerivAt).mfderiv
  have hΓrep_velocity : (mfderiv 𝓘(ℝ, ℝ) I Γrep 0 (1 : ℝ) : E) = ((t • u : TangentSpace I p) : E) := by
    have h1 : mfderiv 𝓘(ℝ, ℝ) I Γrep 0 (1 : ℝ)
        = (mfderiv 𝓘(ℝ, ℝ) I φ 0)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t * s) 0 (1 : ℝ)) := by
      rw [hΓrep_mfderiv]; rfl
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t * s) 0 (1 : ℝ) =
        t • (1 : ℝ) := by
      rw [mfderiv_eq_fderiv, hscale_fderiv.fderiv]
      with_unfolding_all rfl
    have happ : mfderiv 𝓘(ℝ, ℝ) I Γrep 0 (1 : ℝ)
        = t • (mfderiv 𝓘(ℝ, ℝ) I φ 0) (1 : ℝ) := by
      rw [h1, h2]
      exact ContinuousLinearMap.map_smul (mfderiv 𝓘(ℝ, ℝ) I φ 0) t (1 : ℝ)
    rw [happ]
    exact congrArg (t • ·) hφv
  have hψ_geo : Geodesic.IsGeodesic (I := I) g (intrinsicGeodesic (I := I) g hEnorm p (t • u)) :=
    intrinsicGeodesic_isGeodesic (I := I) g hEnorm p (t • u)
  have hψ_cont : Continuous (intrinsicGeodesic (I := I) g hEnorm p (t • u)) :=
    intrinsicGeodesic_continuous (I := I) g hEnorm p (t • u)
  have hψ0 : intrinsicGeodesic (I := I) g hEnorm p (t • u) 0 = p :=
    intrinsicGeodesic_zero (I := I) g hEnorm p (t • u)
  have hψv : (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic (I := I) g hEnorm p (t • u)) 0 (1 : ℝ) : E)
      = ((t • u : TangentSpace I p) : E) :=
    intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm p (t • u)
  have hfoot : Γrep 0 = intrinsicGeodesic (I := I) g hEnorm p (t • u) 0 := by
    rw [hΓrep0, hψ0]
  have hvel : (mfderiv 𝓘(ℝ, ℝ) I Γrep 0 (1 : ℝ) : E)
      = (mfderiv 𝓘(ℝ, ℝ) I (intrinsicGeodesic (I := I) g hEnorm p (t • u)) 0 (1 : ℝ) : E) := by
    rw [hΓrep_velocity, hψv]
  have heq : Γrep = intrinsicGeodesic (I := I) g hEnorm p (t • u) :=
    isGeodesic_eq_of_initial (I := I) g hΓrep_geo hψ_geo hΓrep_cont hψ_cont hfoot hvel
  have h1 : Γrep 1 = intrinsicGeodesic (I := I) g hEnorm p (t • u) 1 := by rw [heq]
  rw [hΓrep_def] at h1
  simp only [mul_one, hφ_def] at h1
  exact h1.symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem intrinsicGeo_smul_apply
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (x : M) (w : TangentSpace I x),
      ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (p : M) (u : TangentSpace I p) (c s : ℝ) :
    intrinsicGeodesic (I := I) g hEnorm p (c • u) s =
      intrinsicGeodesic (I := I) g hEnorm p u (c * s) := by
  calc
    intrinsicGeodesic (I := I) g hEnorm p (c • u) s =
        intrinsicGeodesic (I := I) g hEnorm p (s • (c • u)) 1 :=
      (intrinsicGeodesic_smul (I := I) g hEnorm p (c • u) s).symm
    _ = intrinsicGeodesic (I := I) g hEnorm p ((c * s) • u) 1 := by
      rw [smul_smul, mul_comm]
    _ = intrinsicGeodesic (I := I) g hEnorm p u (c * s) :=
      intrinsicGeodesic_smul (I := I) g hEnorm p u (c * s)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exp_radial_eq_intr
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T2Space (TangentBundle I M)]
    [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (q : M) (u : TangentSpace I q) :
    (fun s : ℝ => expMap (I := I) g q (s • u))
      =ᶠ[nhds (0 : ℝ)] intrinsicGeodesic (I := I) g hEnorm q u := by
  classical
  obtain ⟨ρ, hρ_pos, heq⟩ := exp_eq_intr_of_small (I := I) g hEnorm q
  have hlim : Tendsto
      (fun s : ℝ => Real.sqrt (g.inner q ((s • u : TangentSpace I q) : E)
        ((s • u : TangentSpace I q) : E))) (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
    have hcont : ContinuousAt
        (fun s : ℝ => Real.sqrt (g.inner q ((s • u : TangentSpace I q) : E)
          ((s • u : TangentSpace I q) : E))) 0 := by
      fun_prop
    change Tendsto _ (nhds 0) (nhds _) at hcont
    simpa using hcont
  have hsmall : {s : ℝ | Real.sqrt (g.inner q ((s • u : TangentSpace I q) : E)
        ((s • u : TangentSpace I q) : E)) < ρ} ∈ nhds (0 : ℝ) := by
    have hIio : Set.Iio ρ ∈ nhds (0 : ℝ) := isOpen_Iio.mem_nhds hρ_pos
    exact hlim hIio
  filter_upwards [hsmall] with s hs
  calc
    expMap (I := I) g q (s • u) =
        expMapIntrinsic (I := I) g hEnorm q (s • u) := heq hs
    _ = intrinsicGeodesic (I := I) g hEnorm q u s := by
        rw [expMapIntrinsic_def, intrinsicGeodesic_smul]


end AgreementBridge

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/Intrinsic/Geodesic/Basic.lean ======
