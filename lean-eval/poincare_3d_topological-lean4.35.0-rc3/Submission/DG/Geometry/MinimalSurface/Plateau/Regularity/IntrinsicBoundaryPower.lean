-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/BoundaryCapRange.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/IntrinsicCrosscut.lean, DifferentialGeometry/Geometry/Metric/LoopNeighborhood.lean, DifferentialGeometry/Geometry/Metric/CompactSourceNeighborhood.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/IntrinsicBoundaryCap.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/IntrinsicBoundaryEnergy.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/IntrinsicBoundaryPower.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Euclidean.Replacement.BoundaryCap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.IntrinsicPolar
import Submission.DG.Analysis.Integration.PolarAnnulus.Centered
import Submission.DG.Analysis.Integration.Integral.LogRadiusSelection
import Submission.DG.Analysis.Complex.CircleArc
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Lipschitz
import Submission.DG.Geometry.Measure.Area.ManifoldRademacherSource
import Submission.DG.Analysis.Integration.PolarAnnulus
import Submission.DG.Topology.Manifold.Embedding.CompactRetraction
import Submission.DG.Geometry.Metric.LoopEmbedding
import Submission.DG.Analysis.Sobolev.Interval.ArcEnergy
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothTraceLift
import Submission.DG.Geometry.Metric.SmoothLipschitz
import Submission.DG.Analysis.Calculus.Periodic.Affine
import Submission.DG.Topology.LoopSpace.Regular
import Submission.DG.Topology.Manifold.AddCircle.ParameterDerivative
import Mathlib.Topology.MetricSpace.Thickening
import Submission.DG.Geometry.Metric.CompactSourceDerivative
import Submission.DG.Geometry.Metric.ConvexSourceLipschitz
import Submission.DG.Geometry.Metric.Pullback.Coefficients
import Submission.DG.Topology.MetricSpace.BallPasting
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.MinimizingSequence
import Submission.DG.Geometry.Metric.CurveEnergy.Lipschitz
import Submission.DG.Analysis.Asymptotics.LimsupDecay
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Rotation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/BoundaryCapRange.lean ======
section


section

noncomputable section

open Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem periodicLoopCone_mapsTo_closedBall (p : F) {a : ℝ → F}
    (ha : Function.Periodic a 1) {η : ℝ} (hbound : ∀ t, ‖a t - p‖ ≤ η) :
    MapsTo (periodicLoopCone p ha) (closedBall (0 : ℂ) 1) (closedBall p η) := by
  have hη : 0 ≤ η := (norm_nonneg (a 0 - p)).trans (hbound 0)
  have hcircle (z : Circle) : ‖periodicCircleMap ha z - p‖ ≤ η := by
    let ξ : loopCircle := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z +
      ((1 / 2 : ℝ) : loopCircle)
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective ξ
    change ‖ha.lift ξ - p‖ ≤ η
    rw [← ht, Function.Periodic.lift_coe]
    exact hbound t
  intro z hz
  rw [mem_closedBall, dist_eq_norm]
  change ‖(p + ‖z‖ • (periodicCircleMap ha (radialDirection z) - p)) - p‖ ≤ η
  rw [add_sub_cancel_left, norm_smul, norm_norm]
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
  exact (mul_le_mul_of_nonneg_left (hcircle _) (norm_nonneg _)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hz1 hη)

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_boundary_cap_in_ball_of_short_lift_increment
    (Γ : ℝ → F) {KΓ J : ℝ≥0} (hΓ : LipschitzWith KΓ Γ)
    (hperiod : Function.Periodic Γ 1)
    (hInv : AntilipschitzWith J (hperiod.lift : loopCircle → F))
    (f : ℂ → F) {Kf : ℝ≥0} (hf : LipschitzWith Kf f)
    (ψ : CircleDeg1Lift) (hψ : Continuous ψ)
    (htrace : ∀ t : ℝ, f (circleMap 0 1 (2 * Real.pi * t)) = Γ (ψ t))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hshort : ψ (1 - Real.arccos (ρ / 2) / Real.pi) -
      ψ (Real.arccos (ρ / 2) / Real.pi) ≤ 2 / 3) {η : ℝ}
    (hsmall : (1 + 2 * (KΓ : ℝ) * (J : ℝ)) * Real.sqrt
      (∫ s in Icc (0 : ℝ) 1, ‖deriv (fun s => f (circleMap (-1) ρ
        (-Real.arccos (ρ / 2) + 2 * Real.arccos (ρ / 2) * s))) s‖ ^ 2) ≤ η) :
    let a₀ := Real.arccos (ρ / 2) / Real.pi
    let b₀ := 1 - a₀
    let a : ℝ → F := fun s => f (circleMap (-1) ρ
      (-Real.arccos (ρ / 2) + 2 * Real.arccos (ρ / 2) * s))
    let b : ℝ → F := fun s => Γ ((1 - s) * ψ a₀ + s * ψ b₀)
    ∃ (ψbar : CircleDeg1Lift) (h : ℂ ≃ₜ ℂ) (q : ℂ → F),
      Continuous ψbar ∧
      EqOn ψbar ψ (⋃ k : ℤ, Ioo (a₀ + k) (b₀ + k))ᶜ ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        ψbar (a₀ + s * (b₀ - a₀)) = (1 - s) * ψ a₀ + s * ψ b₀) ∧
      h '' closedBall (0 : ℂ) 1 = boundaryLens ρ ∧
      (∀ t : ℝ, h (circleMap 0 1 (2 * Real.pi * t - Real.pi)) = lensBoundaryLoop ρ t) ∧
      q = periodicLoopCone (a 0) (joinedLoop_periodic a b) ∘ h.symm ∧
      (∃ Cq : ℝ≥0, LipschitzWith Cq q) ∧
      MapsTo q (boundaryLens ρ) (closedBall (a 0) η) ∧
      EqOn q f (closedBall (0 : ℂ) 1 ∩ sphere (-1) ρ) ∧
      (∀ t : ℝ, attachBoundaryCap f q ρ (circleMap 0 1 (2 * Real.pi * t)) = Γ (ψbar t)) ∧
      (∫ z in boundaryLens ρ,
        (‖fderiv ℝ q z 1‖ ^ 2 + ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2) ≤
        2 * (144 * (16 * Real.pi + 1) * (18 * Real.pi ^ 2 + 1)) ^ 2 *
          ((Real.pi / 2) * (1 + 2 * (KΓ : ℝ) * (J : ℝ)) ^ 2 +
            (2 + 8 * (KΓ : ℝ) ^ 2 * (J : ℝ) ^ 2) / (8 * Real.pi)) *
          (∫ s in Icc (0 : ℝ) 1, ‖deriv a s‖ ^ 2) := by
  intro a₀ b₀ a b
  obtain ⟨ψbar, h, q, hψbar, hsame, hline, himage, hboundary, hq, hqLip, _, hseam,
      hcapTrace, hqEnergy⟩ := exists_boundary_cap_of_short_lift_increment
    (K := univ) (U := closedBall (a 0) η) Γ hΓ hperiod hInv (subset_univ _) f hf
    (mapsTo_univ _ _) ψ hψ htrace hρ hρ1 hshort (by simpa only [a, mul_zero, add_zero] using
      (Subset.rfl : closedBall (a 0) η ⊆ closedBall (a 0) η)) hsmall
    id differentiable_id (LT := 1) (fun _ => by
      rw [fderiv_id]
      exact ContinuousLinearMap.norm_id_le) (mapsTo_univ _ _)
      (fun _ _ => rfl)
  have hqeq : q = periodicLoopCone (a 0) (joinedLoop_periodic a b) ∘ h.symm := by
    simpa only [Function.id_comp] using hq
  let α := Real.arccos (ρ / 2)
  have hα : 0 < α := Real.arccos_pos.mpr (by linarith)
  have hαhalf : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by linarith)
  have ha₀b₀ : a₀ ≤ b₀ := by
    have hh : α / Real.pi < 1 / 2 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith)
    dsimp only [a₀, b₀]
    linarith
  have ha0 : a 0 = Γ (ψ b₀) := by
    change f (circleMap (-1) ρ (-α + 2 * α * 0)) = Γ (ψ b₀)
    rw [mul_zero, add_zero,
      circleMap_neg_one_neg_arccos (by linarith : -2 ≤ ρ) (by linarith : ρ ≤ 2)]
    have he : 2 * Real.pi - 2 * α = 2 * Real.pi * b₀ := by
      dsimp only [b₀, a₀, α]
      field_simp
    rw [he]
    exact htrace b₀
  have ha1 : a 1 = Γ (ψ a₀) := by
    change f (circleMap (-1) ρ (-α + 2 * α * 1)) = Γ (ψ a₀)
    rw [show -α + 2 * α * 1 = α by ring,
      circleMap_neg_one_arccos (by linarith : -2 ≤ ρ) (by linarith : ρ ≤ 2)]
    have he : 2 * α = 2 * Real.pi * a₀ := by
      dsimp only [a₀, α]
      field_simp
    rw [he]
    exact htrace a₀
  have haLip : LipschitzWith (Kf * (Real.nnabs ρ * Real.nnabs (2 * α))) a := by
    have hparam : LipschitzWith (Real.nnabs (2 * α)) (fun s : ℝ => -α + 2 * α * s) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, Real.coe_nnabs]
      exact le_rfl
    exact hf.comp ((lipschitzWith_circleMap (-1) ρ).comp hparam)
  have hprofile := joinedLoop_affine_arc_energy_and_norm_bound a Γ haLip hΓ hperiod hInv
    (ψ.monotone ha₀b₀) hshort ha0 ha1
  have hrange : MapsTo (periodicLoopCone (a 0) (joinedLoop_periodic a b))
      (closedBall (0 : ℂ) 1) (closedBall (a 0) η) :=
    periodicLoopCone_mapsTo_closedBall (a 0) (joinedLoop_periodic a b)
      (fun t => (hprofile.2.2.2.2.2.2.1 t).trans hsmall)
  refine ⟨ψbar, h, q, hψbar, hsame, hline, himage, hboundary, hqeq, hqLip, ?_,
    hseam, hcapTrace, ?_⟩
  · intro z hz
    rw [hqeq]
    obtain ⟨w, hw, rfl⟩ := himage.symm ▸ hz
    simpa only [Function.comp_apply, h.symm_apply_apply] using hrange hw
  · simpa only [NNReal.coe_one, one_pow, mul_one] using hqEnergy

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/BoundaryCapRange.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/IntrinsicCrosscut.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Manifold Metric
open DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

private def maskedCircleDirectionalEnergy
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℂ → M) (Ω : Set ℂ) (c : ℂ)
    (ρ : ℝ) : ℝ :=
  ∫ θ in Icc (-Real.pi) Real.pi, ρ⁻¹ *
    Ω.indicator (diskMapDirectionalEnergyDensity g u (fun z => (z - c) * Complex.I))
      (circleMap c ρ θ)

private theorem integrableOn_maskedCircleDirectionalEnergy_and_integral_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : ℂ → M} {K : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (K : ℝ≥0∞) * edist z w)
    {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (c : ℂ)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    IntegrableOn (maskedCircleDirectionalEnergy g u Ω c) (Icc r R) ∧
      (∫ ρ in Icc r R, maskedCircleDirectionalEnergy g u Ω c ρ) ≤
        2 * ∫ z in {z : ℂ | dist z c ∈ Icc r R} ∩ Ω, diskMapEnergyDensity g u z := by
  classical
  let Q := Ω.indicator
    (diskMapDirectionalEnergyDensity g u (fun z => (z - c) * Complex.I))
  let H := Ω.indicator (diskMapEnergyDensity g u)
  let A : ℝ × ℝ → ℝ := fun p => p.1⁻¹ * Q (circleMap c p.1 p.2)
  let D : ℝ × ℝ → ℝ := fun p => 2 * p.1 * H (circleMap c p.1 p.2)
  have huc := continuous_of_riemannian_lipschitz g hu
  have hQm : Measurable Q :=
    (measurable_diskMapDirectionalEnergyDensity g huc (by fun_prop)).indicator hΩ
  have hHm : Measurable H := (measurable_diskMapEnergyDensity g huc).indicator hΩ
  have hcm : Measurable (fun p : ℝ × ℝ => circleMap c p.1 p.2) := by
    unfold circleMap
    fun_prop
  have hAm : Measurable A := measurable_fst.inv.mul (hQm.comp hcm)
  have hDm : Measurable D := (measurable_const.mul measurable_fst).mul (hHm.comp hcm)
  have hHnonneg (z : ℂ) : 0 ≤ H z := by
    by_cases hz : z ∈ Ω
    · simp only [H, indicator_of_mem hz, diskMapEnergyDensity]
      exact div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _)
        (metric_inner_self_nonneg g _ _)) (by norm_num)
    · simp only [H, indicator_of_notMem hz, le_refl]
  have hQnonneg (z : ℂ) : 0 ≤ Q z := by
    by_cases hz : z ∈ Ω
    · simpa only [Q, indicator_of_mem hz] using
        diskMapDirectionalEnergyDensity_nonneg g u (fun z => (z - c) * Complex.I) z
    · simp only [Q, indicator_of_notMem hz, le_refl]
  have hHbound (z : ℂ) : H z ≤ (K : ℝ) ^ 2 := by
    by_cases hz : z ∈ Ω
    · simpa only [H, indicator_of_mem hz] using diskMapEnergyDensity_le_of_lipschitz g hu z
    · simpa only [H, indicator_of_notMem hz] using sq_nonneg (K : ℝ)
  have hAD (p : ℝ × ℝ) (hp : 0 < p.1) : A p ≤ D p := by
    by_cases hz : circleMap c p.1 p.2 ∈ Ω
    · have hq := diskMapPartial_inner_self_le g u (circleMap c p.1 p.2)
        ((circleMap c p.1 p.2 - c) * Complex.I)
      have hvnorm : ‖(circleMap c p.1 p.2 - c) * Complex.I‖ ^ 2 = p.1 ^ 2 := by
        simp [circleMap, abs_of_pos hp]
      rw [hvnorm] at hq
      change diskMapDirectionalEnergyDensity g u (fun z => (z - c) * Complex.I)
        (circleMap c p.1 p.2) ≤ _ at hq
      dsimp only [A, D, Q, H]
      rw [indicator_of_mem hz, indicator_of_mem hz]
      apply (mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hp.le)).trans_eq
      field_simp
    · simp only [A, D, Q, H, indicator_of_notMem hz, mul_zero, le_refl]
  have hDi : IntegrableOn D (Icc (r, -Real.pi) (R, Real.pi)) := by
    apply (integrableOn_const (C := 2 * R * (K : ℝ) ^ 2)
      isCompact_Icc.measure_ne_top).mono' hDm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    have hp0 : 0 ≤ p.1 := (hr.trans_le hp.1.1).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hHnonneg _))]
    exact mul_le_mul (by nlinarith [hp.2.1]) (hHbound _)
      (hHnonneg _) (by nlinarith [hr.trans_le hrR])
  have hAi : IntegrableOn A (Icc (r, -Real.pi) (R, Real.pi)) := by
    apply hDi.mono' hAm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
    have hp0 := hr.trans_le hp.1.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le) (hQnonneg _))]
    exact hAD p hp0
  have hAprod : Integrable A
      ((volume.restrict (Icc r R)).prod (volume.restrict (Icc (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Icc_prod_Icc]
    exact hAi
  refine ⟨hAprod.integral_prod_left, ?_⟩
  change (∫ ρ in Icc r R, ∫ θ in Icc (-Real.pi) Real.pi, A (ρ, θ)) ≤ _
  have hleft : (∫ p in Icc (r, -Real.pi) (R, Real.pi), A p) =
      ∫ ρ in Icc r R, ∫ θ in Icc (-Real.pi) Real.pi, A (ρ, θ) := by
    rw [← Icc_prod_Icc, Measure.volume_eq_prod]
    exact setIntegral_prod A (by rwa [← Measure.volume_eq_prod, Icc_prod_Icc])
  rw [← hleft]
  have hright : (∫ p in Icc (r, -Real.pi) (R, Real.pi), D p) =
      2 * ∫ z in {z : ℂ | dist z c ∈ Icc r R} ∩ Ω, diskMapEnergyDensity g u z := by
    simp only [D, mul_assoc, integral_const_mul]
    have hp := integral_annulus_eq_circleMap H c (R := R) hr
    simp only [smul_eq_mul] at hp
    rw [← hp, setIntegral_indicator hΩ]
  rw [← hright]
  apply integral_mono_ae hAi hDi
  filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
  exact hAD p (hr.trans_le hp.1.1)

private theorem integral_affine_parameter_sq (q : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Icc (0 : ℝ) 1, (b - a) ^ 2 * q (a + (b - a) * t)) =
      (b - a) * ∫ θ in Icc a b, q θ := by
  rw [integral_const_mul]
  have h := intervalIntegral.smul_integral_comp_add_mul
    (a := (0 : ℝ)) (b := 1) q (b - a) a
  have hb : a + (b - a) * 1 = b := by ring
  simp only [mul_zero, add_zero, hb, smul_eq_mul] at h
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc] at h
  calc
    _ = (b - a) * ((b - a) * ∫ t in Icc (0 : ℝ) 1, q (a + (b - a) * t)) := by ring
    _ = _ := by rw [h]

private theorem integral_normalized_arc_speed_sq_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : ℂ → M} {K : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (K : ℝ≥0∞) * edist z w)
    {Ω : Set ℂ} (hΩ : MeasurableSet Ω) (c : ℂ) {ρ a b : ℝ} (hρ : 0 < ρ)
    (ha : a ∈ Icc (-Real.pi) Real.pi) (hb : b ∈ Icc (-Real.pi) Real.pi) (hab : a < b)
    (harc : MapsTo (circleMap c ρ) (Icc a b) Ω)
    (hdiff : ∀ᵐ θ ∂volume.restrict (Icc (-Real.pi) Real.pi),
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (circleMap c ρ θ)) :
    IntegrableOn (fun t => (riemannianCurveSpeed g
      (fun s => u (circleMap c ρ (a + (b - a) * s))) t) ^ 2) (Icc (0 : ℝ) 1) ∧
      (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g
        (fun s => u (circleMap c ρ (a + (b - a) * s))) t) ^ 2) ≤
        (b - a) * ρ * maskedCircleDirectionalEnergy g u Ω c ρ := by
  classical
  let Q := Ω.indicator
    (diskMapDirectionalEnergyDensity g u (fun z => (z - c) * Complex.I))
  let q : ℝ → ℝ := fun θ => Q (circleMap c ρ θ)
  have hqm : Measurable q :=
    ((measurable_diskMapDirectionalEnergyDensity g (continuous_of_riemannian_lipschitz g hu)
      (by fun_prop)).indicator hΩ).comp (continuous_circleMap c ρ).measurable
  have hq0 (θ : ℝ) : 0 ≤ q θ := by
    by_cases hz : circleMap c ρ θ ∈ Ω
    · simpa only [q, Q, indicator_of_mem hz] using
        diskMapDirectionalEnergyDensity_nonneg g u (fun z => (z - c) * Complex.I) _
    · simp only [q, Q, indicator_of_notMem hz, le_refl]
  have hqbound (θ : ℝ) : q θ ≤ ((K : ℝ) * ρ) ^ 2 := by
    by_cases hz : circleMap c ρ θ ∈ Ω
    · have h := diskMapDirectionalEnergyDensity_le_of_lipschitz g hu
        (fun z => (z - c) * Complex.I) (circleMap c ρ θ)
      simpa only [q, Q, indicator_of_mem hz] using (show
        diskMapDirectionalEnergyDensity g u (fun z => (z - c) * Complex.I)
          (circleMap c ρ θ) ≤ ((K : ℝ) * ρ) ^ 2 by
        simpa [circleMap, norm_mul, abs_of_pos hρ] using h)
    · simpa only [q, Q, indicator_of_notMem hz] using sq_nonneg ((K : ℝ) * ρ)
  have hqi : IntegrableOn q (Icc (-Real.pi) Real.pi) := by
    apply (integrableOn_const (C := ((K : ℝ) * ρ) ^ 2)
      isCompact_Icc.measure_ne_top).mono' hqm.aestronglyMeasurable
    exact Eventually.of_forall fun θ => by
      rw [Real.norm_of_nonneg (hq0 θ)]
      exact hqbound θ
  let k := b - a
  have hk : 0 < k := sub_pos.mpr hab
  let l : ℝ → ℝ := fun t => a + k * t
  have hlmap : MapsTo l (Icc (0 : ℝ) 1) (Icc a b) := by
    intro t ht
    dsimp only [l, k]
    constructor <;> nlinarith [ht.1, ht.2]
  have hql : Measure.QuasiMeasurePreserving l volume volume := by
    simpa only [l, smul_eq_mul, Function.comp_def] using
      ((measurePreserving_add_left (volume : Measure ℝ) a).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume hk.ne'))
  have hd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (circleMap c ρ (l t)) :=
    (hql.restrict (s := Icc (0 : ℝ) 1) (t := Icc (-Real.pi) Real.pi)
      (hlmap.mono_right (Icc_subset_Icc ha.1 hb.2))).ae hdiff
  have hspeed : (fun t => (riemannianCurveSpeed g
      (fun s => u (circleMap c ρ (a + (b - a) * s))) t) ^ 2) =ᵐ[
        volume.restrict (Icc (0 : ℝ) 1)] (fun t => k ^ 2 * q (l t)) := by
    filter_upwards [hd, ae_restrict_mem measurableSet_Icc] with t ht htI
    have hder : HasDerivAt (fun s => circleMap c ρ (l s))
        (k • (circleMap 0 ρ (l t) * Complex.I)) t := by
      simpa only [l, Function.comp_def, mul_one] using
        (hasDerivAt_circleMap c ρ (l t)).scomp t
          ((hasDerivAt_id t).const_mul k |>.const_add a)
    have hsp := riemannianCurveSpeed_comp g
      (r := u) (v := fun s => circleMap c ρ (l s)) (t := t) ht hder.differentiableAt
    have hvel : (circleMap c ρ (l t) - c) * Complex.I =
        circleMap 0 ρ (l t) * Complex.I := by simp [circleMap]
    erw [hder.deriv] at hsp
    change (riemannianCurveSpeed g (u ∘ fun s => circleMap c ρ (l s)) t) ^ 2 = _
    rw [hsp, Real.sq_sqrt (metric_inner_self_nonneg g _ _)]
    simp only [q, Q, indicator_of_mem (harc (hlmap htI)),
      diskMapDirectionalEnergyDensity, hvel]
    let L : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (circleMap c ρ (l t))
    let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner (u (circleMap c ρ (l t)))
    let v : ℂ := circleMap 0 ρ (l t) * Complex.I
    change B (L (k • v)) (L (k • v)) = k ^ 2 * B (L v) (L v)
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have htargeti : IntegrableOn (fun t => k ^ 2 * q (l t)) (Icc (0 : ℝ) 1) := by
    apply (integrableOn_const (C := k ^ 2 * ((K : ℝ) * ρ) ^ 2)
      isCompact_Icc.measure_ne_top).mono'
      ((measurable_const.mul (hqm.comp (by dsimp only [l]; fun_prop))).aestronglyMeasurable)
    exact Eventually.of_forall fun t => by
      change ‖k ^ 2 * q (l t)‖ ≤ k ^ 2 * ((K : ℝ) * ρ) ^ 2
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg k) (hq0 _))]
      exact mul_le_mul_of_nonneg_left (hqbound _) (sq_nonneg k)
  refine ⟨htargeti.congr hspeed.symm, ?_⟩
  rw [integral_congr_ae hspeed]
  change (∫ t in Icc (0 : ℝ) 1, (b - a) ^ 2 * q (a + (b - a) * t)) ≤ _
  rw [integral_affine_parameter_sq q hab.le]
  have hmono := setIntegral_mono_set hqi (Eventually.of_forall hq0)
    (Eventually.of_forall (Icc_subset_Icc ha.1 hb.2))
  have hmask : ρ * maskedCircleDirectionalEnergy g u Ω c ρ =
      ∫ θ in Icc (-Real.pi) Real.pi, q θ := by
    unfold maskedCircleDirectionalEnergy
    rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
  rw [mul_assoc, hmask]
  exact mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hab.le)

theorem exists_radius_normalized_crosscut_riemannian_energy_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : ℂ → M} {K : ℝ≥0}
    (hu : ∀ z w, riemannianEDistOf g (u z) (u w) ≤ (K : ℝ≥0∞) * edist z w)
    {r R B : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < 2)
    (henergy : (∫ z in {z : ℂ | dist z (-1) ∈ Icc r R} ∩
      closedBall (0 : ℂ) 1, diskMapEnergyDensity g u z) ≤ B) :
    ∃ ρ ∈ Ioo r R,
      let a := Real.arccos (ρ / 2)
      IntegrableOn (fun t => (riemannianCurveSpeed g
        (fun s => u (circleMap (-1) ρ (-a + (2 * a) * s))) t) ^ 2) (Icc (0 : ℝ) 1) ∧
      (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g
        (fun s => u (circleMap (-1) ρ (-a + (2 * a) * s))) t) ^ 2) ≤
          2 * Real.pi * B / Real.log (R / r) := by
  have htrans := (measurePreserving_add_left (volume : Measure ℂ) (-1)).quasiMeasurePreserving
  have hshift : ∀ᵐ z : ℂ, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u ((-1 : ℂ) + z) :=
    htrans.tendsto_ae.eventually
      (ae_mdifferentiableAt_of_metric_lipschitz g hu)
  have hdiff : ∀ᵐ ρ ∂volume.restrict (Ioo r R),
      ∀ᵐ θ ∂volume.restrict (Icc (-Real.pi) Real.pi),
        MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (circleMap (-1) ρ θ) := by
    have h := ae_restrict_of_ae_restrict_of_subset
      (show Ioo r R ⊆ Ioi (0 : ℝ) from fun x hx => hr.trans hx.1)
      (ae_ae_comp_circleMap hshift)
    simpa only [circleMap, zero_add] using h
  let N := {ρ : ℝ | ¬ ∀ᵐ θ ∂volume.restrict (Icc (-Real.pi) Real.pi),
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (circleMap (-1) ρ θ)}
  have hN : (volume.restrict (Ioo r R)) N = 0 := ae_iff.mp hdiff
  obtain ⟨hi, hbound⟩ := integrableOn_maskedCircleDirectionalEnergy_and_integral_le
    g hu measurableSet_closedBall (-1) hr hrR.le
  obtain ⟨ρ, hρ, hρN, hρenergy⟩ := exists_mul_le_div_log_notMem_null hr hrR hi hN
    (hbound.trans (mul_le_mul_of_nonneg_left henergy (by norm_num : (0 : ℝ) ≤ 2)))
  have hρdiff : ∀ᵐ θ ∂volume.restrict (Icc (-Real.pi) Real.pi),
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u (circleMap (-1) ρ θ) := by
    simpa only [N, mem_ofPred_eq, not_not] using hρN
  let a := Real.arccos (ρ / 2)
  have hρ0 : 0 < ρ := hr.trans hρ.1
  have hρ2 : ρ < 2 := hρ.2.trans hR
  have ha0 : 0 < a := Real.arccos_pos.mpr (by linarith)
  have haπ : a ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr (by positivity)
  have hma : -a ∈ Icc (-Real.pi) Real.pi := by constructor <;> nlinarith [Real.pi_pos]
  have hpa : a ∈ Icc (-Real.pi) Real.pi := by constructor <;> nlinarith [Real.pi_pos]
  obtain ⟨hinti, hle⟩ := integral_normalized_arc_speed_sq_le g hu measurableSet_closedBall (-1)
    hρ0 hma hpa (by linarith : -a < a)
    (fun θ hθ => Complex.circleMap_neg_one_mem_closedBall ρ hρ0.le hρ2.le hθ) hρdiff
  have hid : a - -a = 2 * a := by ring
  simp only [hid] at hinti hle
  refine ⟨ρ, hρ, hinti, ?_⟩
  have hm0 : 0 ≤ maskedCircleDirectionalEnergy g u (closedBall (0 : ℂ) 1) (-1) ρ := by
    unfold maskedCircleDirectionalEnergy
    apply integral_nonneg
    intro θ
    apply mul_nonneg (inv_nonneg.mpr hρ0.le)
    apply indicator_nonneg
    intro z hz
    exact diskMapDirectionalEnergyDensity_nonneg g u _ z
  calc
    _ ≤ (2 * a) * ρ * maskedCircleDirectionalEnergy g u (closedBall (0 : ℂ) 1) (-1) ρ := hle
    _ ≤ Real.pi * (ρ * maskedCircleDirectionalEnergy g u (closedBall (0 : ℂ) 1) (-1) ρ) := by
      have h := mul_le_mul_of_nonneg_right
        (show 2 * a ≤ Real.pi by linarith) (mul_nonneg hρ0.le hm0)
      simpa only [mul_assoc] using h
    _ ≤ Real.pi * ((2 * B) / Real.log (R / r)) :=
      mul_le_mul_of_nonneg_left hρenergy Real.pi_pos.le
    _ = _ := by ring

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/IntrinsicCrosscut.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/LoopNeighborhood.lean ======
section


section

noncomputable section

open Set Function Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_loop_neighborhood_embedding_retraction
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ) :
    ∃ (N : TopologicalSpace.Opens M) (n : ℕ)
      (e : M → EuclideanSpace ℝ (Fin n)) (r : EuclideanSpace ℝ (Fin n) → M)
      (U : Set (EuclideanSpace ℝ (Fin n))) (Ce Cγ J : ℝ≥0),
      range γ ⊆ N ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧
      HasCompactSupport e ∧ IsOpen U ∧ e '' (N : Set M) ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ r U ∧
      (∀ x ∈ N, r (e x) = x) ∧
      (∀ x y, edist (e x) (e y) ≤ (Ce : ℝ≥0∞) * riemannianEDistOf g x y) ∧
      LipschitzWith Cγ (fun t : ℝ => e (γ (t : loopCircle))) ∧
      AntilipschitzWith J (fun θ : loopCircle => e (γ θ)) := by
  obtain ⟨N, n, e, r, U, hN, he, hesupp, hemb, hi, hU, heU, hr, hleft⟩ :=
    exists_contMDiff_embedding_retraction_near_isCompact (I := 𝓘(ℝ, E))
      (isCompact_range γ.continuous) (range_nonempty γ)
  obtain ⟨Ce, _, hCe⟩ := exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport g
    (he.of_le (by simp)) hesupp
  let Γ : loopCircle → EuclideanSpace ℝ (Fin n) := fun θ => e (γ θ)
  let G : ℝ → EuclideanSpace ℝ (Fin n) := fun t => Γ (t : loopCircle)
  have hGs : ContDiff ℝ ∞ G := (he.comp hγ.smooth).contDiff
  have hΓs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Γ :=
    AddCircle.isLocalDiffeomorph_coe.contMDiff_of_comp_of_surjective
      QuotientAddGroup.mk_surjective hGs.contMDiff
  have hGi (t : ℝ) : Injective (fderiv ℝ G t) := by
    have hder : fderiv ℝ G t =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e (γ (t : loopCircle))).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s : ℝ => γ (s : loopCircle)) t) := by
      have h := mfderiv_comp t (he.mdifferentiableAt (by simp)) (hγ.smooth.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at h
      apply ContinuousLinearMap.ext
      intro v
      have hv := congrArg (fun D => NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (e (γ (t : loopCircle))) (D ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm v))) h
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply] using! hv
    rw [hder]
    exact (hi _ (hN (mem_range_self _))).comp
      (realContinuousLinearMap_injective_of_one_ne_zero _ (hγ.immersed t))
  have hΓi (θ : loopCircle) : Injective
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Γ θ) := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    let A : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun s : ℝ => (s : loopCircle)) t
    let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) Γ (t : loopCircle)
    change Injective D
    have hA : Surjective A := (AddCircle.bijective_mfderiv_coe t).2
    have hd : fderiv ℝ G t = D.comp A := by
      have h := mfderiv_comp t (hΓs.mdifferentiableAt (by simp))
        (AddCircle.contMDiff_coe.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at h
      apply ContinuousLinearMap.ext
      intro v
      have hv := congrArg (fun L => NormedSpace.fromTangentSpace (𝕜 := ℝ) (G t)
        (L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm v))) h
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply] using! hv
    intro x y hxy
    obtain ⟨a, ha⟩ := hA x
    obtain ⟨b, hb⟩ := hA y
    have heqab : fderiv ℝ G t a = fderiv ℝ G t b := by
      rw [hd]
      change D (A a) = D (A b)
      rw [ha, hb]
      exact hxy
    exact ha.symm.trans ((congrArg A (hGi t heqab)).trans hb)
  have hΓinj : Injective Γ := by
    intro x y hxy
    apply hγ.embedding.injective
    exact congrArg Subtype.val (hemb.injective (show
      e (⟨γ x, hN (mem_range_self x)⟩ : N) = e (⟨γ y, hN (mem_range_self y)⟩ : N) from hxy))
  have hΓemb : _root_.Topology.IsEmbedding Γ :=
    (hΓs.continuous.isClosedEmbedding hΓinj).isEmbedding
  obtain ⟨J, hJ⟩ := exists_antilipschitzWith_of_smooth_loop_embedding hΓs hΓemb hΓi
  have hper : Periodic G 1 := by
    intro t
    simp only [G, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have hdper : Periodic (deriv G) 1 := by
    simpa only [iteratedDeriv_one] using periodic_iteratedDeriv hper 1
  obtain ⟨B, hB, hbound⟩ := exists_bound_of_continuous_unit_periodic
    (hGs.continuous_deriv (by simp)) hdper
  let Cγ : ℝ≥0 := ⟨B, hB.le⟩
  have hCγ : LipschitzWith Cγ G :=
    lipschitzWith_of_nnnorm_deriv_le (hGs.differentiable (by simp))
      (fun t => by exact_mod_cast hbound t)
  exact ⟨N, n, e, r, U, Ce, Cγ, J, hN, he, hesupp, hU, heU, hr, hleft, hCe, hCγ, hJ⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/LoopNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/CompactSourceNeighborhood.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Metric Manifold
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem exists_uniform_local_source_metric_bound_near_compact
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {r : F → M} {U K : Set F}
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (η : ℝ) (C : ℝ≥0), 0 < η ∧ ∀ p ∈ K,
      closedBall p η ⊆ U ∧
      (∀ x ∈ closedBall p η, ∀ y ∈ closedBall p η,
        riemannianEDistOf g (r x) (r y) ≤ (C : ℝ≥0∞) * edist x y) ∧
      ∀ x ∈ closedBall p η, ∀ v : F,
        Real.sqrt (g.inner (r x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) r x v)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) r x v)) ≤ C * ‖v‖ := by
  obtain ⟨η, hη, hηU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hcompact : IsCompact (cthickening η K) := hK.cthickening
  obtain ⟨C, hC⟩ := exists_compact_source_mfderiv_bound g hU hr hcompact hηU
  refine ⟨η, C, hη, ?_⟩
  intro p hp
  have hball : closedBall p η ⊆ cthickening η K :=
    fun x hx => mem_cthickening_of_dist_le x p η K hp hx
  have hballU := hball.trans hηU
  refine ⟨hballU, ?_, fun x hx => hC x (hball hx)⟩
  intro x hx y hy
  exact riemannian_edist_le_on_convex_source g hU hr hballU (convex_closedBall p η)
    (fun z hz => hC z (hball hz)) hx hy

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/CompactSourceNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/IntrinsicBoundaryCap.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Metric Bundle Manifold
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

omit [FiniteDimensional ℝ E] [T3Space M] in
private theorem disk_energy_density_congr {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {f h : ℂ → M} {z : ℂ} (heq : f =ᶠ[𝓝 z] h) :
    diskMapEnergyDensity g f z = diskMapEnergyDensity g h z := by
  unfold diskMapEnergyDensity diskMapPartial
  rw [heq.mfderiv_eq, heq.eq_of_nhds]
  have hcast :
      (tangentSpaceCast 𝓘(ℝ, E) (h z) (h z) :
        TangentSpace 𝓘(ℝ, E) (h z) →L[ℝ] TangentSpace 𝓘(ℝ, E) (h z)) =
      ContinuousLinearMap.id ℝ _ := by
    ext w
    rfl
  rw [hcast]
  simp

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_disk_cap_replacement_of_eqOn_sphere
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M))
    {v : ℂ → M} {K L : ℝ≥0} {c : ℂ} {r : ℝ}
    (hu : ∀ z w : closedDisk,
      riemannianEDistOf g (u z) (u w) ≤ (K : ℝ≥0∞) * edist z w)
    (hv : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closedBall c r,
      ∀ w ∈ closedBall (0 : ℂ) 1 ∩ closedBall c r,
      riemannianEDistOf g (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w)
    (hseam : EqOn v (diskExtension u) (closedBall (0 : ℂ) 1 ∩ sphere c r)) :
    ∃ w : C(closedDisk, M),
      (∀ z z', riemannianEDistOf g (w z) (w z') ≤
        ((L + K : ℝ≥0) : ℝ≥0∞) * edist z z') ∧
      (∀ z : closedDisk, dist (z : ℂ) c ≤ r → w z = v z) ∧
      (∀ z : closedDisk, r ≤ dist (z : ℂ) c → w z = u z) ∧
      IntegrableOn (diskMapEnergyDensity g v) (closedBall (0 : ℂ) 1 ∩ closedBall c r) ∧
      riemannianDiskEnergy g w = riemannianDiskEnergy g u -
        (∫ z in closedBall (0 : ℂ) 1 ∩ closedBall c r,
          diskMapEnergyDensity g (diskExtension u) z) +
        ∫ z in closedBall (0 : ℂ) 1 ∩ closedBall c r, diskMapEnergyDensity g v z := by
  classical
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  let D : Set ℂ := closedBall 0 1
  let A : Set ℂ := closedBall c r
  let U := diskExtension u
  let f : ℂ → M := A.piecewise v U
  have hULip : LipschitzWith K U := diskExtension_riemannian_lipschitz g hu
  have hf : LipschitzOnWith (L + K) f D :=
    Analysis.lipschitzOnWith_piecewise_closedBall_of_eqOn_sphere
      (convex_closedBall (0 : ℂ) 1) hv hULip.lipschitzOnWith hseam
  let w : C(closedDisk, M) := ⟨fun z => f z, hf.continuousOn.domRestrict⟩
  have hwLip (z z' : closedDisk) : riemannianEDistOf g (w z) (w z') ≤
      ((L + K : ℝ≥0) : ℝ≥0∞) * edist z z' := hf z.property z'.property
  have hinner (z : closedDisk) (hz : dist (z : ℂ) c ≤ r) : w z = v z :=
    piecewise_eq_of_mem A v U (show (z : ℂ) ∈ A from hz)
  have houter (z : closedDisk) (hz : r ≤ dist (z : ℂ) c) : w z = u z := by
    by_cases heq : dist (z : ℂ) c = r
    · rw [hinner z heq.le, hseam ⟨z.property, heq⟩]
      exact diskExtension_coe u z
    · change A.piecewise v U z = _
      have hzA : (z : ℂ) ∉ A := not_le.mpr (lt_of_le_of_ne hz (Ne.symm heq))
      rw [piecewise_eq_of_notMem A v U hzA]
      exact diskExtension_coe u z
  have hext (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : diskExtension w =ᶠ[𝓝 z] f := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact diskExtension_coe w ⟨y, ball_subset_closedBall hy⟩
  have hin (z : ℂ) (hz : z ∈ ball c r) : f =ᶠ[𝓝 z] v := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact piecewise_eq_of_mem _ _ _ (ball_subset_closedBall hy)
  have hout (z : ℂ) (hz : z ∉ A) : f =ᶠ[𝓝 z] U := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
    exact piecewise_eq_of_notMem _ _ _ hy
  have hWI := integrable_diskMapEnergyDensity g hwLip
  have hUI := integrable_diskMapEnergyDensity g hu
  have hinside : diskMapEnergyDensity g (diskExtension w) =ᵐ[volume.restrict (D ∩ A)]
      diskMapEnergyDensity g v := by
    have hD : ∀ᵐ z ∂volume.restrict (D ∩ A), z ∈ ball (0 : ℂ) 1 :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left ae_disk_interior
    have hA : ∀ᵐ z ∂volume.restrict (D ∩ A), z ∈ ball c r :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
      (ae_mem_ball_of_measure_sphere_eq_zero (Measure.addHaar_sphere volume c r))
    filter_upwards [hD, hA] with z hzD hzA
    exact disk_energy_density_congr ((hext z hzD).trans (hin z hzA))
  have houtside : diskMapEnergyDensity g (diskExtension w) =ᵐ[volume.restrict (D \ A)]
      diskMapEnergyDensity g U := by
    have hD : ∀ᵐ z ∂volume.restrict (D \ A), z ∈ ball (0 : ℂ) 1 :=
      ae_restrict_of_ae_restrict_of_subset sdiff_subset ae_disk_interior
    filter_upwards [hD, ae_restrict_mem (measurableSet_closedBall.diff measurableSet_closedBall)]
      with z hzD hz
    exact disk_energy_density_congr ((hext z hzD).trans (hout z hz.2))
  have hVint : IntegrableOn (diskMapEnergyDensity g v) (D ∩ A) :=
    (hWI.mono_set inter_subset_left).congr hinside
  refine ⟨w, hwLip, hinner, houter, hVint, ?_⟩
  have hwdecomp := integral_inter_add_sdiff (t := A) measurableSet_closedBall hWI
  have hudecomp := integral_inter_add_sdiff (t := A) measurableSet_closedBall hUI
  have hieq := integral_congr_ae hinside
  have hoeq := integral_congr_ae houtside
  change (∫ z in D ∩ A, diskMapEnergyDensity g (diskExtension w) z) +
    (∫ z in D \ A, diskMapEnergyDensity g (diskExtension w) z) =
      riemannianDiskEnergy g w at hwdecomp
  change (∫ z in D ∩ A, diskMapEnergyDensity g U z) +
    (∫ z in D \ A, diskMapEnergyDensity g U z) = riemannianDiskEnergy g u at hudecomp
  rw [hieq, hoeq] at hwdecomp
  change riemannianDiskEnergy g w = riemannianDiskEnergy g u -
    (∫ z in D ∩ A, diskMapEnergyDensity g U z) + ∫ z in D ∩ A, diskMapEnergyDensity g v z
  linarith

theorem disk_cap_energy_le_add_minimizing_defect
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C(closedDisk, M))
    {v : ℂ → M} {K L : ℝ≥0} {c : ℂ} {r : ℝ}
    (hu : ∀ z w : closedDisk,
      riemannianEDistOf g (u z) (u w) ≤ (K : ℝ≥0∞) * edist z w)
    (hv : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ closedBall c r,
      ∀ w ∈ closedBall (0 : ℂ) 1 ∩ closedBall c r,
      riemannianEDistOf g (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w)
    (hseam : EqOn v (diskExtension u) (closedBall (0 : ℂ) 1 ∩ sphere c r))
    {γ : freeLoop M} {τ : C(loopCircle, loopCircle)} (hτ : IsWeaklyMonotoneOnce τ)
    (htraceIn : ∀ θ, dist (diskBoundary θ : ℂ) c ≤ r → v (diskBoundary θ) = γ (τ θ))
    (htraceOut : ∀ θ, r ≤ dist (diskBoundary θ : ℂ) c → u (diskBoundary θ) = γ (τ θ)) :
    (∫ z in closedBall (0 : ℂ) 1 ∩ closedBall c r,
      diskMapEnergyDensity g (diskExtension u) z) ≤
      (∫ z in closedBall (0 : ℂ) 1 ∩ closedBall c r, diskMapEnergyDensity g v z) +
        (riemannianDiskEnergy g u -
          sInf ((fun q : C(closedDisk, M) => riemannianDiskEnergy g q) ''
            weaklyMonotoneDiskCompetitors g γ)) := by
  obtain ⟨w, hwLip, hwin, hwout, _, henergy⟩ :=
    exists_disk_cap_replacement_of_eqOn_sphere g u hu hv hseam
  have hwtrace : diskTrace w = γ.comp τ := by
    ext θ
    change w (diskBoundary θ) = γ (τ θ)
    by_cases hθ : dist (diskBoundary θ : ℂ) c ≤ r
    · rw [hwin (diskBoundary θ) hθ]
      exact htraceIn θ hθ
    · rw [hwout (diskBoundary θ) (not_le.mp hθ).le]
      exact htraceOut θ (not_le.mp hθ).le
  have hw : w ∈ weaklyMonotoneDiskCompetitors g γ :=
    ⟨⟨τ, hτ, hwtrace⟩, L + K, hwLip⟩
  have hbound : BddBelow ((fun q : C(closedDisk, M) => riemannianDiskEnergy g q) ''
      weaklyMonotoneDiskCompetitors g γ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, _, rfl⟩
    exact riemannianDiskEnergy_nonneg g q
  have hinf := csInf_le hbound (mem_image_of_mem
    (fun q : C(closedDisk, M) => riemannianDiskEnergy g q) hw)
  rw [henergy] at hinf
  linarith

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Filter MeasureTheory Metric Manifold
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable [FiniteDimensional ℝ E] [T3Space M]

theorem exists_local_reconstructed_disk_cap_energy_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {r : F → M} {U K : Set F}
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (η : ℝ) (C : ℝ≥0), 0 < η ∧ ∀ p ∈ K,
      ∀ (u : C(closedDisk, M)) (q : ℂ → F) (L Lq : ℝ≥0) (c : ℂ) (s : ℝ),
      (∀ z w : closedDisk, riemannianEDistOf g (u z) (u w) ≤
        (L : ℝ≥0∞) * edist z w) → LipschitzWith Lq q →
      MapsTo q (closedBall (0 : ℂ) 1 ∩ closedBall c s) (closedBall p η) →
      EqOn (r ∘ q) (diskExtension u) (closedBall (0 : ℂ) 1 ∩ sphere c s) →
      ∀ (γ : freeLoop M) (τ : C(loopCircle, loopCircle)), IsWeaklyMonotoneOnce τ →
      (∀ θ, dist (diskBoundary θ : ℂ) c ≤ s → r (q (diskBoundary θ)) = γ (τ θ)) →
      (∀ θ, s ≤ dist (diskBoundary θ : ℂ) c → u (diskBoundary θ) = γ (τ θ)) →
      (∫ z in closedBall (0 : ℂ) 1 ∩ closedBall c s,
        diskMapEnergyDensity g (diskExtension u) z) ≤
        (C : ℝ) ^ 2 *
          (∫ z in closedBall (0 : ℂ) 1 ∩ closedBall c s,
            (‖fderiv ℝ q z 1‖ ^ 2 + ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2) +
          (riemannianDiskEnergy g u -
            sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
              weaklyMonotoneDiskCompetitors g γ)) := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  obtain ⟨η, C, hη, hlocal⟩ := exists_uniform_local_source_metric_bound_near_compact g hU hr hK hKU
  refine ⟨η, C, hη, ?_⟩
  intro p hp u q L Lq c s hu hq hqrange hseam γ τ hτ htraceIn htraceOut
  obtain ⟨hballU, hrlip, hrbound⟩ := hlocal p hp
  let A : Set ℂ := closedBall (0 : ℂ) 1 ∩ closedBall c s
  have hv : ∀ z ∈ A, ∀ w ∈ A, riemannianEDistOf g ((r ∘ q) z) ((r ∘ q) w) ≤
      ((C * Lq : ℝ≥0) : ℝ≥0∞) * edist z w := by
    intro z hz w hw
    apply (hrlip (q z) (hqrange hz) (q w) (hqrange hw)).trans
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' le_rfl (hq z w)
  obtain ⟨_, _, _, _, hvint, _⟩ := exists_disk_cap_replacement_of_eqOn_sphere g u hu hv hseam
  have hc : (∫ z in A, diskMapEnergyDensity g (diskExtension u) z) ≤
      (∫ z in A, diskMapEnergyDensity g (r ∘ q) z) +
        (riemannianDiskEnergy g u -
          sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
            weaklyMonotoneDiskCompetitors g γ)) :=
    disk_cap_energy_le_add_minimizing_defect g u hu hv hseam hτ htraceIn htraceOut
  have hdirint (v : ℂ) : IntegrableOn (fun z => ‖fderiv ℝ q z v‖ ^ 2) A := by
    apply (integrableOn_const (C := ((Lq : ℝ) * ‖v‖) ^ 2)
      ((isCompact_closedBall (0 : ℂ) 1).inter_right isClosed_closedBall).measure_ne_top).mono'
    · have heval : Continuous (fun A : ℂ →L[ℝ] F => A v) := by fun_prop
      exact ((heval.measurable.comp (measurable_fderiv ℝ q)).norm.pow_const 2).aestronglyMeasurable
    · filter_upwards [] with z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ q z).le_opNorm v |>.trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hq) (norm_nonneg v))) 2
  have hJint := ((hdirint 1).add (hdirint Complex.I)).div_const 2
  have hpoint : ∀ᵐ z ∂volume.restrict A,
      diskMapEnergyDensity g (r ∘ q) z ≤ (C : ℝ) ^ 2 *
        ((‖fderiv ℝ q z 1‖ ^ 2 + ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2) := by
    filter_upwards [ae_restrict_of_ae (hq.ae_differentiableAt (μ := volume)),
      ae_restrict_mem (measurableSet_closedBall.inter measurableSet_closedBall)] with z hz hzA
    have hrz : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) r (q z) :=
      (hr.contMDiffAt (hU.mem_nhds (hballU (hqrange hzA)))).mdifferentiableAt one_ne_zero
    have hd := mfderiv_comp z hrz hz.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at hd
    have hbound (v : ℂ) : g.inner (r (q z))
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) r (q z) (fderiv ℝ q z v))
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) r (q z) (fderiv ℝ q z v)) ≤
          (C : ℝ) ^ 2 * ‖fderiv ℝ q z v‖ ^ 2 := by
      have h := hrbound (q z) (hqrange hzA) (fderiv ℝ q z v)
      have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (metric_inner_self_nonneg g _ _), mul_pow] at hs
    unfold diskMapEnergyDensity diskMapPartial
    rw [hd]
    have h1 := hbound 1
    have hI := hbound Complex.I
    change (g.inner (r (q z))
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) r (q z) (fderiv ℝ q z 1))
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) r (q z) (fderiv ℝ q z 1)) +
      g.inner (r (q z))
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) r (q z) (fderiv ℝ q z Complex.I))
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) r (q z) (fderiv ℝ q z Complex.I))) / 2 ≤ _
    nlinarith
  have hb := integral_mono_ae hvint (hJint.const_mul ((C : ℝ) ^ 2)) hpoint
  rw [integral_const_mul] at hb
  exact hc.trans (add_le_add (by simpa only [Pi.add_apply] using hb) le_rfl)

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Filter Function MeasureTheory Metric Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_uniform_intrinsic_boundary_cap_energy_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (u : C(closedDisk, M)) (L : ℝ≥0),
      (∀ z w : closedDisk, riemannianEDistOf g (u z) (u w) ≤
        (L : ℝ≥0∞) * edist z w) →
      ∀ ψ : CircleDeg1Lift, Continuous ψ →
      (∀ t : ℝ, u (diskBoundary (t : loopCircle)) = γ ((ψ t : ℝ) : loopCircle)) →
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      ψ (1 - Real.arccos (ρ / 2) / Real.pi) - ψ (Real.arccos (ρ / 2) / Real.pi) ≤ 2 / 3 →
      let α : ℝ → M := fun s => diskExtension u
        (circleMap (-1) ρ (-Real.arccos (ρ / 2) + 2 * Real.arccos (ρ / 2) * s))
      IntegrableOn (fun t => (riemannianCurveSpeed g α t) ^ 2) (Icc (0 : ℝ) 1) →
      (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g α t) ^ 2) ≤ ε →
      (∫ z in boundaryLens ρ, diskMapEnergyDensity g (diskExtension u) z) ≤
        C * (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g α t) ^ 2) +
          (riemannianDiskEnergy g u -
            sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
              weaklyMonotoneDiskCompetitors g γ)) := by
  obtain ⟨N, n, e, r, U, _, Cγ, J, hγN, he, hesupp, hU, heU, hr, hleft, _, hCγ, hJ⟩ :=
    exists_loop_neighborhood_embedding_retraction g γ hγ
  obtain ⟨Ce, hCe, heLip, hcurve⟩ := exists_curve_energy_bound_of_hasCompactSupport g
    (he.of_le (by simp)) hesupp
  let K := range (fun θ : loopCircle => e (γ θ))
  have hK : IsCompact K := isCompact_range (he.continuous.comp γ.continuous)
  have hKU : K ⊆ U := by
    rintro _ ⟨θ, rfl⟩
    exact heU (mem_image_of_mem e (hγN (mem_range_self θ)))
  obtain ⟨η, Cr, hη, hlocal⟩ := exists_local_reconstructed_disk_cap_energy_bound g hU
    (hr.of_le (by simp)) hK hKU
  obtain ⟨ε₀, hε₀, htube⟩ := exists_energy_bound_curve_range_subset_of_isCompact g
    (isCompact_range γ.continuous) N.isOpen hγN
  let D : ℝ := 1 + 2 * (Cγ : ℝ) * (J : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  let ε := min ε₀ ((η / (D * Ce)) ^ 2)
  have hε : 0 < ε := lt_min hε₀ (sq_pos_of_pos (div_pos hη (by positivity)))
  let Q : ℝ := 2 * (144 * (16 * Real.pi + 1) * (18 * Real.pi ^ 2 + 1)) ^ 2 *
    ((Real.pi / 2) * D ^ 2 + (2 + 8 * (Cγ : ℝ) ^ 2 * (J : ℝ) ^ 2) / (8 * Real.pi))
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨ε, (Cr : ℝ) ^ 2 * Q * (Ce : ℝ) ^ 2, hε, by positivity, ?_⟩
  intro u L hu ψ hψ htrace ρ hρ hρ1 hshort α hαI hαE
  let a := Real.arccos (ρ / 2)
  let arc : ℝ → ℂ := fun s => circleMap (-1) ρ (-a + 2 * a * s)
  let f : ℂ → EuclideanSpace ℝ (Fin n) := e ∘ diskExtension u
  let Γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => e (γ (t : loopCircle))
  have hUlip := diskExtension_riemannian_lipschitz g hu
  have hf : LipschitzWith (Ce * L) f := by
    intro z w
    apply (heLip _ _).trans
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' le_rfl (hUlip z w)
  have hparam : LipschitzWith (Real.nnabs (2 * a)) (fun s : ℝ => -a + 2 * a * s) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp only [Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, Real.coe_nnabs]
    exact le_rfl
  have harc := (lipschitzWith_circleMap (-1) ρ).comp hparam
  have hαlip (s t : ℝ) : riemannianEDistOf g (α s) (α t) ≤
      ((L * (Real.nnabs ρ * Real.nnabs (2 * a)) : ℝ≥0) : ℝ≥0∞) * edist s t := by
    apply (hUlip (arc s) (arc t)).trans
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' le_rfl (harc s t)
  have hper : Periodic Γ 1 := by
    intro t
    simp only [Γ, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have hInv : AntilipschitzWith J (hper.lift : loopCircle → EuclideanSpace ℝ (Fin n)) := by
    intro x y
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact hJ (s : loopCircle) (t : loopCircle)
  have hftrace (t : ℝ) : f (circleMap 0 1 (2 * Real.pi * t)) = Γ (ψ t) := by
    have hz : circleMap 0 1 (2 * Real.pi * t) = (diskBoundary (t : loopCircle) : ℂ) := by
      simp only [diskBoundary_coe, circleMap, Complex.ofReal_one, one_mul, zero_add]
    change e (diskExtension u _) = e (γ _)
    rw [hz, diskExtension_coe, htrace]
  have hα0 : α 0 = γ ((ψ (1 - a / Real.pi) : ℝ) : loopCircle) := by
    have hArc : arc 0 = circleMap 0 1 (2 * Real.pi * (1 - a / Real.pi)) := by
      simp only [arc, mul_zero, add_zero]
      rw [circleMap_neg_one_neg_arccos (by linarith : -2 ≤ ρ) (by linarith : ρ ≤ 2)]
      congr 1
      dsimp [a]
      field_simp
    change diskExtension u (arc 0) = _
    rw [hArc]
    have hz : circleMap 0 1 (2 * Real.pi * (1 - a / Real.pi)) =
        (diskBoundary ((1 - a / Real.pi : ℝ) : loopCircle) : ℂ) := by
      simp only [diskBoundary_coe, circleMap, Complex.ofReal_one, one_mul, zero_add]
    rw [hz, diskExtension_coe, htrace]
  have hαrange : MapsTo α (Icc (0 : ℝ) 1) N :=
    htube α _ hαlip (hα0 ▸ mem_range_self _) hαI (hαE.trans (min_le_left _ _))
  obtain ⟨_, hEa⟩ := hcurve α _ hαlip 0 1 hαI
  let Ea := ∫ t in Icc (0 : ℝ) 1, ‖deriv (f ∘ arc) t‖ ^ 2
  have hEa' : Ea ≤ (Ce : ℝ) ^ 2 *
      ∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g α t) ^ 2 := hEa
  have hEsq : Ea ≤ (η / D) ^ 2 := by
    apply (hEa'.trans (mul_le_mul_of_nonneg_left
      (hαE.trans (min_le_right _ _)) (sq_nonneg (Ce : ℝ)))).trans_eq
    field_simp
  have hsmall : D * Real.sqrt Ea ≤ η := by
    have hs := Real.sqrt_le_sqrt hEsq
    rw [Real.sqrt_sq (div_nonneg hη.le hD.le)] at hs
    exact (mul_le_mul_of_nonneg_left hs hD.le).trans_eq (mul_div_cancel₀ η hD.ne')
  obtain ⟨ψbar, h, q, hψbar, _, _, _, _, _, hqLip, hqrange, hseamF, hcaptrace, hqEnergy⟩ :=
    exists_boundary_cap_in_ball_of_short_lift_increment Γ hCγ hper hInv f hf ψ hψ hftrace
      hρ hρ1 hshort hsmall
  obtain ⟨Lq, hLq⟩ := hqLip
  have hseam : EqOn (r ∘ q) (diskExtension u) (closedBall (0 : ℂ) 1 ∩ sphere (-1) ρ) := by
    intro z hz
    rw [Function.comp_apply, hseamF hz]
    apply hleft
    have hzArc : z ∈ circleMap (-1) ρ '' Icc (-a) a := by
      rw [← sphere_inter_closedDisk_eq_inner_arc_image hρ (hρ1.le.trans (by norm_num))]
      exact ⟨hz.2, hz.1⟩
    obtain ⟨θ, hθ, rfl⟩ := hzArc
    have ha : 0 < a := Real.arccos_pos.mpr (by linarith)
    let t := (θ + a) / (2 * a)
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith [hθ.1]) (by positivity)
      · apply (div_le_one (by positivity : 0 < 2 * a)).mpr
        linarith [hθ.2]
    have heq : -a + 2 * a * t = θ := by dsimp [t]; field_simp; ring
    have hh := hαrange ht
    change diskExtension u (circleMap (-1) ρ (-a + 2 * a * t)) ∈ N at hh
    rwa [heq] at hh
  let τ := affineCircleMap ψbar hψbar ψbar.map_add_one
  have hτ : IsWeaklyMonotoneOnce τ :=
    ⟨ψbar, hψbar, fun _ => rfl, Or.inl ⟨ψbar.monotone, ψbar.map_add_one⟩⟩
  have hcap (θ : loopCircle) : attachBoundaryCap f q ρ (diskBoundary θ) = e (γ (τ θ)) := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    simpa only [τ, affineCircleMap_coe, diskBoundary_coe, circleMap_zero,
      Complex.ofReal_one, one_mul, Γ] using hcaptrace t
  have hIn (θ : loopCircle) (hθ : dist (diskBoundary θ : ℂ) (-1) ≤ ρ) :
      r (q (diskBoundary θ)) = γ (τ θ) := by
    have heq := attachBoundaryCap_inner f q ρ
      (by simpa only [dist_eq_norm, sub_neg_eq_add] using hθ)
    rw [← heq, hcap]
    exact hleft _ (hγN (mem_range_self _))
  have hOut (θ : loopCircle) (hθ : ρ ≤ dist (diskBoundary θ : ℂ) (-1)) :
      u (diskBoundary θ) = γ (τ θ) := by
    have heq := attachBoundaryCap_outer f q ρ hseamF (diskBoundary θ).property
      (by simpa only [dist_eq_norm, sub_neg_eq_add] using hθ)
    have hfval : r (f (diskBoundary θ)) = u (diskBoundary θ) := by
      change r (e (diskExtension u (diskBoundary θ))) = _
      rw [diskExtension_coe]
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      rw [htrace]
      exact hleft _ (hγN (mem_range_self _))
    rw [← hfval, ← heq, hcap]
    exact hleft _ (hγN (mem_range_self _))
  have hpK : f (arc 0) ∈ K := by
    change e (α 0) ∈ range (fun θ : loopCircle => e (γ θ))
    rw [hα0]
    exact mem_range_self _
  have hqRange : MapsTo q (closedBall (0 : ℂ) 1 ∩ closedBall (-1) ρ)
      (closedBall (f (arc 0)) η) := fun z hz => hqrange ⟨hz.2, hz.1⟩
  have hbound := hlocal (f (arc 0)) hpK u q L Lq (-1) ρ hu hLq hqRange hseam γ τ hτ hIn hOut
  rw [inter_comm] at hbound
  have hqE : (∫ z in boundaryLens ρ,
      (‖fderiv ℝ q z 1‖ ^ 2 + ‖fderiv ℝ q z Complex.I‖ ^ 2) / 2) ≤ Q * Ea := hqEnergy
  have hb := mul_le_mul_of_nonneg_left hqE (sq_nonneg (Cr : ℝ))
  have hc := mul_le_mul_of_nonneg_left hEa' (mul_nonneg (sq_nonneg (Cr : ℝ)) hQ)
  calc
    _ ≤ _ := hbound
    _ ≤ (Cr : ℝ) ^ 2 * (Q * Ea) + _ := add_le_add hb le_rfl
    _ ≤ _ := by nlinarith only [hc]

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/IntrinsicBoundaryCap.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/IntrinsicBoundaryEnergy.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Metric Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_uniform_boundary_cap_radius_of_intrinsic_energy_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    {B ε R₀ : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hR₀ : 0 < R₀) :
    ∃ a ∈ Ioo (0 : ℝ) (min R₀ 1),
      ∀ (u : C(closedDisk, M)) (L : ℝ≥0),
      (∀ z w : closedDisk, riemannianEDistOf g (u z) (u w) ≤
        (L : ℝ≥0∞) * edist z w) →
      ∀ ψ : CircleDeg1Lift, Continuous ψ →
      (∀ t : ℝ, u (diskBoundary (t : loopCircle)) = γ ((ψ t : ℝ) : loopCircle)) →
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        ψ (1 - Real.arccos (ρ / 2) / Real.pi) - ψ (Real.arccos (ρ / 2) / Real.pi) ≤ 2 / 3) →
      riemannianDiskEnergy g u ≤ B →
      (∫ z in boundaryLens a, diskMapEnergyDensity g (diskExtension u) z) ≤ ε +
        (riemannianDiskEnergy g u -
          sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
            weaklyMonotoneDiskCompetitors g γ)) := by
  obtain ⟨ε₀, C, hε₀, hC, hcap⟩ := exists_uniform_intrinsic_boundary_cap_energy_bound g γ hγ
  let κ := min ε₀ (ε / (C + 1))
  have hκ : 0 < κ := lt_min hε₀ (by positivity)
  let b := min R₀ 1 / 2
  have hb : 0 < b := half_pos (lt_min hR₀ zero_lt_one)
  have hb1 : b < 1 := by dsimp [b]; linarith [min_le_right R₀ (1 : ℝ)]
  have hbR : b < min R₀ 1 := half_lt_self (lt_min hR₀ zero_lt_one)
  let H := 2 * Real.pi * B / κ + 1
  have hH : 0 < H := by dsimp [H]; positivity
  let a := b / Real.exp H
  have ha : 0 < a := div_pos hb (Real.exp_pos _)
  have hab : a < b := div_lt_self hb (Real.one_lt_exp_iff.mpr hH)
  have hlog : Real.log (b / a) = H := by
    have heq : b / a = Real.exp H := by dsimp [a]; field_simp
    rw [heq, Real.log_exp]
  have hratio : 2 * Real.pi * B / Real.log (b / a) < κ := by
    rw [hlog]
    apply (div_lt_iff₀ hH).mpr
    dsimp [H]
    field_simp
    nlinarith
  have hratio0 : 0 ≤ 2 * Real.pi * B / Real.log (b / a) := by rw [hlog]; positivity
  have hCratio : C * (2 * Real.pi * B / Real.log (b / a)) < ε := by
    have h₁ := mul_le_mul_of_nonneg_right (show C ≤ C + 1 by linarith) hratio0
    have h₂ := mul_lt_mul_of_pos_left hratio (show 0 < C + 1 by linarith)
    have h₃ : (C + 1) * κ ≤ ε := by
      have h := mul_le_mul_of_nonneg_left (min_le_right ε₀ (ε / (C + 1)))
        (show 0 ≤ C + 1 by linarith)
      exact h.trans_eq (mul_div_cancel₀ ε (by positivity))
    exact h₁.trans_lt (h₂.trans_le h₃)
  refine ⟨a, ⟨ha, hab.trans hbR⟩, ?_⟩
  intro u L hu ψ hψ htrace hshort henergy
  have hU := diskExtension_riemannian_lipschitz g hu
  have hI := integrable_diskMapEnergyDensity g hu
  have hnonneg (z : ℂ) : 0 ≤ diskMapEnergyDensity g (diskExtension u) z := by
    unfold diskMapEnergyDensity
    exact div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _)
      (metric_inner_self_nonneg g _ _)) (by norm_num)
  have hmasked : (∫ z in {z : ℂ | dist z (-1) ∈ Icc a b} ∩ closedBall (0 : ℂ) 1,
      diskMapEnergyDensity g (diskExtension u) z) ≤ B :=
    (setIntegral_mono_set hI (Eventually.of_forall hnonneg)
      (Eventually.of_forall inter_subset_right)).trans henergy
  obtain ⟨ρ, hρ, hρI, hρE⟩ := exists_radius_normalized_crosscut_riemannian_energy_le
    g hU ha hab (hb1.trans (by norm_num)) hmasked
  have hρ0 := ha.trans hρ.1
  have hρ1 := hρ.2.trans hb1
  have hestimate := hcap u L hu ψ hψ htrace ρ hρ0 hρ1 (hshort ρ hρ0 hρ1) hρI
    (hρE.trans (hratio.le.trans (min_le_left _ _)))
  have hsub : boundaryLens a ⊆ boundaryLens ρ := by
    intro z hz
    exact ⟨(closedBall_subset_closedBall hρ.1.le) hz.1, hz.2⟩
  have hmono : (∫ z in boundaryLens a, diskMapEnergyDensity g (diskExtension u) z) ≤
      ∫ z in boundaryLens ρ, diskMapEnergyDensity g (diskExtension u) z :=
    setIntegral_mono_set (hI.mono_set inter_subset_right) (Eventually.of_forall hnonneg)
      (Eventually.of_forall hsub)
  have hEsmall := (mul_le_mul_of_nonneg_left hρE hC).trans_lt hCratio
  exact hmono.trans (hestimate.trans (add_le_add hEsmall.le le_rfl))

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Filter MeasureTheory Metric Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

private theorem integral_annulus_closedDisk_eq_boundaryLens_sdiff (f : ℂ → ℝ) (a b : ℝ) :
    (∫ z in {z : ℂ | dist z (-1) ∈ Icc a b} ∩ closedBall (0 : ℂ) 1, f z) =
      ∫ z in boundaryLens b \ boundaryLens a, f z := by
  have hzero : ∀ᵐ z : ℂ ∂volume, z ∉ sphere (-1 : ℂ) a := by
    rw [ae_iff]
    convert Measure.addHaar_sphere volume (-1 : ℂ) a using 1
    congr 1
    ext z
    simp only [mem_ofPred_eq, not_not]
  apply setIntegral_congr_set
  filter_upwards [hzero] with z hz
  have hne : dist z (-1) ≠ a := hz
  apply propext
  change ((a ≤ dist z (-1) ∧ dist z (-1) ≤ b) ∧ dist z 0 ≤ 1) ↔
    ((dist z (-1) ≤ b ∧ dist z 0 ≤ 1) ∧ ¬ (dist z (-1) ≤ a ∧ dist z 0 ≤ 1))
  constructor
  · rintro ⟨⟨ha, hb⟩, hD⟩
    refine ⟨⟨hb, hD⟩, ?_⟩
    intro h
    exact hne (le_antisymm h.1 ha)
  · rintro ⟨⟨hb, hD⟩, hn⟩
    exact ⟨⟨le_of_not_ge (fun h => hn ⟨h, hD⟩), hb⟩, hD⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_uniform_intrinsic_boundary_energy_contraction
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ C / (1 + C) < 1 ∧
      ∀ (u : C(closedDisk, M)) (L : ℝ≥0),
      (∀ z w : closedDisk, riemannianEDistOf g (u z) (u w) ≤
        (L : ℝ≥0∞) * edist z w) →
      ∀ ψ : CircleDeg1Lift, Continuous ψ →
      (∀ t : ℝ, u (diskBoundary (t : loopCircle)) = γ ((ψ t : ℝ) : loopCircle)) →
      ∀ s : ℝ, 0 < s → s < 1 / 4 →
      (∀ ρ ∈ Ioo s (2 * s), ψ (1 - Real.arccos (ρ / 2) / Real.pi) -
        ψ (Real.arccos (ρ / 2) / Real.pi) ≤ 2 / 3) →
      (∫ z in boundaryLens (2 * s), diskMapEnergyDensity g (diskExtension u) z) ≤ ε₀ →
      (∫ z in boundaryLens s, diskMapEnergyDensity g (diskExtension u) z) ≤
        (C / (1 + C)) *
          (∫ z in boundaryLens (2 * s), diskMapEnergyDensity g (diskExtension u) z) +
          (riemannianDiskEnergy g u -
            sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
              weaklyMonotoneDiskCompetitors g γ)) / (1 + C) := by
  obtain ⟨ε, Ccap, hε, hCcap, hcap⟩ := exists_uniform_intrinsic_boundary_cap_energy_bound g γ hγ
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htwoπ : 0 < 2 * Real.pi := by positivity
  let ε₀ := ε * Real.log 2 / (2 * Real.pi)
  let C := Ccap * (2 * Real.pi) / Real.log 2
  have hC : 0 ≤ C := div_nonneg (mul_nonneg hCcap htwoπ.le) hlog.le
  have hden : 0 < 1 + C := by linarith
  refine ⟨ε₀, C, div_pos (mul_pos hε hlog) htwoπ, hC,
    (div_lt_one hden).mpr (by linarith), ?_⟩
  intro u L hu ψ hψ htrace s hs hsquarter hshort hsmall
  let d : ℂ → ℝ := diskMapEnergyDensity g (diskExtension u)
  let S := {z : ℂ | dist z (-1) ∈ Icc s (2 * s)} ∩ closedBall (0 : ℂ) 1
  let B := ∫ z in S, d z
  have hdi : IntegrableOn d (closedBall (0 : ℂ) 1) := integrable_diskMapEnergyDensity g hu
  have hd0 (z : ℂ) : 0 ≤ d z :=
    div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _)
      (metric_inner_self_nonneg g _ _)) (by norm_num)
  have hScap : S ⊆ boundaryLens (2 * s) := fun z hz => ⟨hz.1.2, hz.2⟩
  have hBcap : B ≤ ∫ z in boundaryLens (2 * s), d z :=
    setIntegral_mono_set (hdi.mono_set inter_subset_right) (Eventually.of_forall hd0)
      (Eventually.of_forall hScap)
  obtain ⟨ρ, hρ, hαI, hαE⟩ := exists_radius_normalized_crosscut_riemannian_energy_le g
    (diskExtension_riemannian_lipschitz g hu) hs (by linarith : s < 2 * s)
    (by linarith : 2 * s < 2) (le_refl B)
  let α : ℝ → M := fun t => diskExtension u
    (circleMap (-1) ρ (-Real.arccos (ρ / 2) + 2 * Real.arccos (ρ / 2) * t))
  let Ea := ∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g α t) ^ 2
  have hratio : (2 * s) / s = 2 := by field_simp [hs.ne']
  have hEa : Ea ≤ 2 * Real.pi * B / Real.log 2 := by
    simpa only [hratio] using hαE
  have hEasmall : Ea ≤ ε := by
    apply hEa.trans
    apply (div_le_iff₀ hlog).mpr
    have hBsmall : B ≤ ε₀ := hBcap.trans hsmall
    have h := mul_le_mul_of_nonneg_left hBsmall htwoπ.le
    have heq : (2 * Real.pi) * ε₀ = ε * Real.log 2 := by
      dsimp only [ε₀]
      field_simp
    exact h.trans_eq heq
  have hlocal := hcap u L hu ψ hψ htrace ρ (hs.trans hρ.1)
    (by linarith [hρ.2] : ρ < 1) (hshort ρ hρ) hαI hEasmall
  have hsmallρ : boundaryLens s ⊆ boundaryLens ρ := fun z hz =>
    ⟨closedBall_subset_closedBall hρ.1.le hz.1, hz.2⟩
  have hmono : (∫ z in boundaryLens s, d z) ≤ ∫ z in boundaryLens ρ, d z :=
    setIntegral_mono_set (hdi.mono_set inter_subset_right) (Eventually.of_forall hd0)
      (Eventually.of_forall hsmallρ)
  have hcoeff : Ccap * (2 * Real.pi * B / Real.log 2) = C * B := by
    dsimp only [C]
    ring
  have hestimate : (∫ z in boundaryLens s, d z) ≤ C * B +
      (riemannianDiskEnergy g u -
        sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
          weaklyMonotoneDiskCompetitors g γ)) := by
    have hb := mul_le_mul_of_nonneg_left hEa hCcap
    rw [hcoeff] at hb
    exact hmono.trans (hlocal.trans (add_le_add hb le_rfl))
  have hsub : boundaryLens s ⊆ boundaryLens (2 * s) := fun z hz =>
    ⟨closedBall_subset_closedBall (by linarith : s ≤ 2 * s) hz.1, hz.2⟩
  have hAnn : B = (∫ z in boundaryLens (2 * s), d z) - ∫ z in boundaryLens s, d z := by
    rw [show B = ∫ z in {z : ℂ | dist z (-1) ∈ Icc s (2 * s)} ∩
      closedBall (0 : ℂ) 1, d z from rfl,
      integral_annulus_closedDisk_eq_boundaryLens_sdiff]
    exact setIntegral_sdiff (isClosed_closedBall.inter isClosed_closedBall).measurableSet
      (hdi.mono_set inter_subset_right) hsub
  rw [hAnn] at hestimate
  change (∫ z in boundaryLens s, d z) ≤
    (C / (1 + C)) * (∫ z in boundaryLens (2 * s), d z) +
      (riemannianDiskEnergy g u - _) / (1 + C)
  rw [div_mul_eq_mul_div, ← add_div]
  apply (le_div_iff₀ hden).mpr
  nlinarith only [hestimate]

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/IntrinsicBoundaryEnergy.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/IntrinsicBoundaryPower.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Metric Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_uniform_boundary_dyadic_limsup_energy_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (u : ι → ℕ → C(closedDisk, M)) (L : ι → ℕ → ℝ≥0)
    (hL : ∀ i n z w, riemannianEDistOf g (u i n z) (u i n w) ≤
      (L i n : ℝ≥0∞) * edist z w)
    {B : ℝ} (hB : 0 ≤ B) (henergy : ∀ i n, riemannianDiskEnergy g (u i n) ≤ B)
    (hmin : ∀ i, Tendsto (fun n => riemannianDiskEnergy g (u i n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (ψ : ι → ℕ → CircleDeg1Lift) (hψ : ∀ i n, Continuous (ψ i n))
    (htrace : ∀ i n (t : ℝ), u i n (diskBoundary (t : loopCircle)) =
      γ ((ψ i n t : ℝ) : loopCircle))
    (hshort : ∀ i n ρ, 0 < ρ → ρ < 1 →
      ψ i n (1 - Real.arccos (ρ / 2) / Real.pi) -
        ψ i n (Real.arccos (ρ / 2) / Real.pi) ≤ 2 / 3) :
    ∃ δ θ A : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 ≤ A ∧
      ∀ i k, limsup (fun n => ∫ z in boundaryLens (δ / (2 : ℝ) ^ k),
        diskMapEnergyDensity g (diskExtension (u i n)) z) atTop ≤ θ ^ k * A := by
  obtain ⟨ε₀, C, hε₀, hC, hθ1, hrec⟩ :=
    exists_uniform_intrinsic_boundary_energy_contraction g γ hγ
  obtain ⟨δ, hδ, hsmall⟩ := exists_uniform_boundary_cap_radius_of_intrinsic_energy_bound
    g γ hγ hB (half_pos hε₀) (by norm_num : (0 : ℝ) < 1 / 4)
  have hδ0 : 0 < δ := hδ.1
  have hδquarter : δ < 1 / 4 := hδ.2.trans_le (min_le_left _ _)
  let θ := C / (1 + C)
  have hθ : 0 ≤ θ := div_nonneg hC (by linarith)
  let R (k : ℕ) : ℝ := δ / (2 : ℝ) ^ k
  have hRpos (k : ℕ) : 0 < R k := div_pos hδ0 (by positivity)
  have hRle (k : ℕ) : R k ≤ δ := div_le_self hδ0.le
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hRstep (k : ℕ) : 2 * R (k + 1) = R k := by
    dsimp [R]
    rw [pow_succ]
    field_simp
  refine ⟨δ, θ, ε₀, hδ0, hδquarter, hθ, hθ1, hε₀.le, ?_⟩
  intro i k
  let a (j n : ℕ) : ℝ := ∫ z in boundaryLens (R j),
    diskMapEnergyDensity g (diskExtension (u i n)) z
  let d (n : ℕ) : ℝ := riemannianDiskEnergy g (u i n) -
    sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
      weaklyMonotoneDiskCompetitors g γ)
  let err (_ n : ℕ) := d n / (1 + C)
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa only [d, sub_self] using (hmin i).sub_const
      (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))
  have herr (j : ℕ) : Tendsto (err j) atTop (𝓝 0) := by
    simpa only [err, zero_div] using hd.div_const (1 + C)
  have hnonneg (n : ℕ) (z : ℂ) : 0 ≤ diskMapEnergyDensity g (diskExtension (u i n)) z := by
    unfold diskMapEnergyDensity
    exact div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _)
      (metric_inner_self_nonneg g _ _)) (by norm_num)
  have hai (n : ℕ) : IntegrableOn (diskMapEnergyDensity g (diskExtension (u i n)))
      (closedBall (0 : ℂ) 1) := integrable_diskMapEnergyDensity g (hL i n)
  have ha0 (j n : ℕ) : 0 ≤ a j n := integral_nonneg (hnonneg n)
  have hmono (j n : ℕ) : a j n ≤ a 0 n := by
    apply setIntegral_mono_set ((hai n).mono_set inter_subset_right)
      (Eventually.of_forall (hnonneg n))
    apply Eventually.of_forall
    intro z hz
    refine ⟨?_, hz.2⟩
    exact (closedBall_subset_closedBall (by simpa only [R, pow_zero, div_one] using hRle j)) hz.1
  have hzero : ∀ᶠ n in atTop, a 0 n ≤ ε₀ := by
    filter_upwards [hd.eventually (gt_mem_nhds (half_pos hε₀))] with n hn
    have h := hsmall (u i n) (L i n) (hL i n) (ψ i n) (hψ i n) (htrace i n)
      (hshort i n) (henergy i n)
    change (∫ z in boundaryLens δ, diskMapEnergyDensity g (diskExtension (u i n)) z) ≤
      ε₀ / 2 + d n at h
    have hsum : ε₀ / 2 + d n ≤ ε₀ := by linarith
    simpa only [a, R, pow_zero, div_one] using h.trans hsum
  have hrecur (j : ℕ) : ∀ᶠ n in atTop, a (j + 1) n ≤ θ * a j n + err j n := by
    filter_upwards [hzero] with n hn
    have hsquarter : R (j + 1) < 1 / 4 := (hRle _).trans_lt hδquarter
    have hsm : (∫ z in boundaryLens (2 * R (j + 1)),
        diskMapEnergyDensity g (diskExtension (u i n)) z) ≤ ε₀ := by
      rw [hRstep]
      exact (hmono j n).trans hn
    have h := hrec (u i n) (L i n) (hL i n) (ψ i n) (hψ i n) (htrace i n)
      (R (j + 1)) (hRpos _) hsquarter
      (fun ρ hρ => hshort i n ρ ((hRpos _).trans hρ.1)
        (hρ.2.trans (by linarith))) hsm
    rw [hRstep] at h
    exact h
  have hlim := limsup_le_pow_mul_limsup_of_eventually_le_succ a err hθ
    (fun j => Eventually.of_forall (ha0 j))
    (isBoundedUnder_of_eventually_le hzero) herr hrecur k
  have hbase : limsup (a 0) atTop ≤ ε₀ :=
    limsup_le_of_le (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall (ha0 0))).isCoboundedUnder_le hzero
  exact hlim.trans (mul_le_mul_of_nonneg_left hbase (pow_nonneg hθ k))

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Filter MeasureTheory Metric Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_uniform_intrinsic_boundary_dyadic_limsup_energy_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (u : ℕ → C(closedDisk, M)) (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n (t : ℝ), u n (diskBoundary (t : loopCircle)) =
      γ ((ψ n t : ℝ) : loopCircle))
    (hthird : ∀ n, ψ n (1 / 3 : ℝ) = ψ n 0 + 1 / 3)
    (htwothird : ∀ n, ψ n (2 / 3 : ℝ) = ψ n 0 + 2 / 3) :
    ∃ δ θ A : ℝ, 0 < δ ∧ δ < 1 / 4 ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 ≤ A ∧
      ∀ c ∈ sphere (0 : ℂ) 1, ∀ k : ℕ,
        limsup (fun n => ∫ z in closedBall c (δ / (2 : ℝ) ^ k) ∩ closedBall (0 : ℂ) 1,
          diskMapEnergyDensity g (diskExtension (u n)) z) atTop ≤ θ ^ k * A := by
  choose L hL using fun n => (hu n).2
  obtain ⟨B₀, hB₀⟩ := hmin.bddAbove_range
  let B := max 0 B₀
  have hB : 0 ≤ B := le_max_left _ _
  have henergy (n : ℕ) : riemannianDiskEnergy g (u n) ≤ B :=
    (hB₀ (mem_range_self n)).trans (le_max_right _ _)
  let ζ : ℝ → Circle := fun d => Circle.exp (2 * Real.pi * d)
  let v : ℝ → ℕ → C(closedDisk, M) := fun d n => rotatedDiskMap (u n) (ζ d)
  let Ψ : ℝ → ℕ → CircleDeg1Lift := fun d n =>
    ψ n * (CircleDeg1Lift.translate (Multiplicative.ofAdd d) : CircleDeg1Lift)
  have hΨcont (d : ℝ) (n : ℕ) : Continuous (Ψ d n) :=
    (ψ n).continuous_mul_translate (hψ n) d
  have hvLip (d : ℝ) (n : ℕ) (x y : closedDisk) :
      riemannianEDistOf g (v d n x) (v d n y) ≤ (L n : ℝ≥0∞) * edist x y :=
    riemannian_lipschitz_rotatedDiskMap g (hL n) (ζ d) x y
  have hvtrace (d : ℝ) (n : ℕ) (t : ℝ) :
      v d n (diskBoundary (t : loopCircle)) = γ ((Ψ d n t : ℝ) : loopCircle) :=
    rotatedDiskMap_trace_lift (u n) γ (ψ n) (htrace n) d t
  have hvtotal (d : ℝ) (n : ℕ) :
      riemannianDiskEnergy g (v d n) = riemannianDiskEnergy g (u n) :=
    integral_diskMapEnergyDensity_rotatedDiskMap g (u n) (ζ d)
  have hvenergy (d : ℝ) (n : ℕ) : riemannianDiskEnergy g (v d n) ≤ B := by
    rw [hvtotal]
    exact henergy n
  have hvmin (d : ℝ) : Tendsto (fun n => riemannianDiskEnergy g (v d n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))) := by
    simpa only [hvtotal] using hmin
  have hΨshort (d : ℝ) (n : ℕ) (ρ : ℝ) (hρ1 : ρ < 1) :
      Ψ d n (1 - Real.arccos (ρ / 2) / Real.pi) -
        Ψ d n (Real.arccos (ρ / 2) / Real.pi) ≤ 2 / 3 := by
    change ψ n (d + (1 - Real.arccos (ρ / 2) / Real.pi)) -
      ψ n (d + Real.arccos (ρ / 2) / Real.pi) ≤ 2 / 3
    exact (ψ n).sub_shifted_arccos_endpoints_le_two_thirds
      (hthird n) (htwothird n) d hρ1
  obtain ⟨δ, θ, A, hδ, hδquarter, hθ, hθ1, hA, hdec⟩ :=
    exists_uniform_boundary_dyadic_limsup_energy_bound g γ hγ v (fun _ n => L n)
      hvLip hB hvenergy hvmin Ψ hΨcont hvtrace (fun d n ρ _ hρ1 => hΨshort d n ρ hρ1)
  refine ⟨δ, θ, A, hδ, hδquarter, hθ, hθ1, hA, ?_⟩
  intro c hc k
  let ξ : Circle := ⟨-c, by
    apply mem_sphere_zero_iff_norm.mpr
    simpa only [mem_sphere, dist_zero_right, norm_neg] using hc⟩
  obtain ⟨α, hα⟩ := Circle.exp_surjective ξ
  let d := α / (2 * Real.pi)
  have hζ : ζ d = ξ := by
    change Circle.exp (2 * Real.pi * (α / (2 * Real.pi))) = ξ
    rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0), hα]
  have hcenter : rotation (ζ d) (-1) = c := by
    rw [hζ, rotation_apply]
    change (-c) * (-1) = c
    ring
  have heq (n : ℕ) : (∫ z in boundaryLens (δ / (2 : ℝ) ^ k),
      diskMapEnergyDensity g (diskExtension (v d n)) z) =
      ∫ z in closedBall c (δ / (2 : ℝ) ^ k) ∩ closedBall (0 : ℂ) 1,
        diskMapEnergyDensity g (diskExtension (u n)) z := by
    have h := integral_diskMapEnergyDensity_rotatedDiskMap_boundaryLens g (u n) (ζ d)
      (δ / (2 : ℝ) ^ k)
    simpa only [hcenter] using h
  simpa only [heq] using hdec d k

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Filter MeasureTheory Metric Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_uniform_intrinsic_boundary_power_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (u : ℕ → C(closedDisk, M)) (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n (t : ℝ), u n (diskBoundary (t : loopCircle)) =
      γ ((ψ n t : ℝ) : loopCircle))
    (hthird : ∀ n, ψ n (1 / 3 : ℝ) = ψ n 0 + 1 / 3)
    (htwothird : ∀ n, ψ n (2 / 3 : ℝ) = ψ n 0 + 2 / 3) :
    ∃ β C δ : ℝ, 0 < β ∧ β ≤ 2 ∧ 0 ≤ C ∧ 0 < δ ∧
      ∀ c ∈ sphere (0 : ℂ) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
        limsup (fun n => ∫ z in ball (0 : ℂ) 1 ∩ closedBall c s,
          diskMapEnergyDensity g (diskExtension (u n)) z) atTop ≤ C * s ^ β := by
  obtain ⟨δ, θ, A, hδ, _, hθ, hθ1, hA, hdec⟩ :=
    exists_uniform_intrinsic_boundary_dyadic_limsup_energy_bound g γ hγ u hu hmin
      ψ hψ htrace hthird htwothird
  obtain ⟨B, hB⟩ := hmin.bddAbove_range
  let e (n : ℕ) := diskMapEnergyDensity g (diskExtension (u n))
  have h0 (n : ℕ) (z : ℂ) : 0 ≤ e n z := by
    unfold e diskMapEnergyDensity
    exact div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _)
      (metric_inner_self_nonneg g _ _)) (by norm_num)
  have hi (n : ℕ) : IntegrableOn (e n) (closedBall (0 : ℂ) 1) :=
    weaklyMonotoneDiskCompetitor_integrable_energy g (hu n)
  have htotal (n : ℕ) : (∫ z in closedBall (0 : ℂ) 1, e n z) ≤ B :=
    hB (mem_range_self n)
  have hmono {S T : Set ℂ} (hST : S ⊆ T) (hTD : T ⊆ closedBall (0 : ℂ) 1) :
      limsup (fun n => ∫ z in S, e n z) atTop ≤ limsup (fun n => ∫ z in T, e n z) atTop := by
    have hle (n : ℕ) : (∫ z in S, e n z) ≤ ∫ z in T, e n z :=
      setIntegral_mono_set ((hi n).mono_set hTD) (Eventually.of_forall (h0 n))
        (Eventually.of_forall hST)
    have hb (n : ℕ) : (∫ z in T, e n z) ≤ B :=
      (setIntegral_mono_set (hi n) (Eventually.of_forall (h0 n))
        (Eventually.of_forall hTD)).trans (htotal n)
    exact limsup_le_limsup (Eventually.of_forall hle)
      (isBoundedUnder_of_eventually_ge
        (Eventually.of_forall fun n => integral_nonneg (h0 n))).isCoboundedUnder_le
      (isBoundedUnder_of_eventually_le (Eventually.of_forall hb))
  let F (c : sphere (0 : ℂ) 1) (s : ℝ) :=
    limsup (fun n => ∫ z in closedBall (c : ℂ) s ∩ closedBall (0 : ℂ) 1, e n z) atTop
  have hFmono (c : sphere (0 : ℂ) 1) : MonotoneOn (F c) (Ioc (0 : ℝ) δ) := by
    intro a _ b _ hab
    exact hmono (inter_subset_inter_left _ (closedBall_subset_closedBall hab)) inter_subset_right
  have hFdec (c : sphere (0 : ℂ) 1) (k : ℕ) : F c (δ / (2 : ℝ) ^ k) ≤ θ ^ k * A :=
    hdec c c.property k
  obtain ⟨α, C, hα, hα1, hC, hpower⟩ := exists_radius_power_bound_of_dyadic_decay F
    hδ hθ hθ1 hA hFmono hFdec
  refine ⟨2 * α, C, δ, by positivity, by linarith, hC, hδ, ?_⟩
  intro c hc s hs hsδ
  have hcap : ball (0 : ℂ) 1 ∩ closedBall c s ⊆ closedBall c s ∩ closedBall (0 : ℂ) 1 :=
    fun z hz => ⟨hz.2, ball_subset_closedBall hz.1⟩
  exact (hmono hcap inter_subset_right).trans (hpower ⟨c, hc⟩ s ⟨hs, hsδ⟩)

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/IntrinsicBoundaryPower.lean ======
