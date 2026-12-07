-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProjectedAreaVariation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/AffineComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/RampAreaEvolution.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Projection
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ImmersedPersistence
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.RampCurvatureBound
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSolutionLift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.Compact
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution.Immersed
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Families.Flow

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProjectedAreaVariation.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]

theorem projection_X_ne_zero_of_angle_sq_lt_one
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M) (lambda x t : ℝ)
    (hs : c.speed g lambda x t ≠ 0) (ha : c.angle g lambda x t ^ 2 < 1) :
    c.projection.X (I := I) x t ≠ 0 := by
  intro hX
  have hspeed : c.speed g lambda x t ^ 2 =
      lambda ^ 2 * (deriv (fun z => c.y z t) x) ^ 2 := by
    rw [speed_sq, inner_X_self, hX]
    simp
  have hmul : c.angle g lambda x t * c.speed g lambda x t =
      lambda * deriv (fun z => c.y z t) x := by
    rw [angle_eq]
    field_simp
  have hsq : (c.angle g lambda x t ^ 2 - 1) * c.speed g lambda x t ^ 2 = 0 := by
    nlinarith [congrArg (fun r : ℝ => r ^ 2) hmul]
  have heq : c.angle g lambda x t ^ 2 - 1 = 0 :=
    (mul_eq_zero.mp hsq).resolve_right (pow_ne_zero 2 hs)
  linarith

theorem projection_immersedOn_of_angle_sq_lt_one
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M) {lambda : ℝ}
    (hlambda : 0 < lambda) {J : Set ℝ} (hi : c.ImmersedOn (I := I) J)
    (ha : ∀ x t, t ∈ J → c.angle g lambda x t ^ 2 < 1) :
    c.projection.ImmersedOn (I := I) J := by
  intro x t ht
  exact projection_X_ne_zero_of_angle_sq_lt_one c g lambda x t
    (speed_pos_of_immersedOn c g lambda hlambda hi x t ht).ne' (ha x t ht)

theorem exists_projection_immersedOn_Icc_of_angle_sq_lt_one
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M) {lambda a b t : ℝ}
    (hlambda : 0 < lambda) (hc : c.SmoothOn (I := I) (Icc a b))
    (hi : c.ImmersedOn (I := I) (Icc a b)) (ht : t ∈ Ico a b)
    (ha : ∀ x, c.angle g lambda x t ^ 2 < 1) :
    ∃ τ, 0 < τ ∧ τ ≤ b - t ∧ c.projection.ImmersedOn (I := I) (Icc t (t + τ)) := by
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  have hsm : c.projection.SmoothOn (I := I) (Icc t b) :=
    hc.1.mono (Set.prod_mono (Subset.refl _) hsub)
  refine curveShorteningImmersedPersistence (I := I) (M := M) ht.2 c.projection hsm ?_
  intro x
  exact projection_X_ne_zero_of_angle_sq_lt_one c g lambda x t
    (speed_pos_of_immersedOn c g lambda hlambda hi x t ⟨ht.1, ht.2.le⟩).ne' (ha x)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

namespace ProductCurve

theorem projection_areaError_le_of_abs_angle_le
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) {J : Set ℝ}
    (hc : c.IsSolutionOn g lambda J)
    (hi : c.projection.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (eta : ℝ) (heta : 0 ≤ eta) (heta_one : eta < 1)
    (hu : ∀ x, |c.angle g lambda x t| ≤ eta) :
    c.projection.areaError g J t ≤
      eta ^ 2 / Real.sqrt (1 - eta ^ 2) * c.totalCurvature g lambda t := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have heta_sqrt_pos : 0 < Real.sqrt (1 - eta ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith [heta_one, sq_nonneg eta])
  have hpoint : ∀ x, Real.sqrt (c.projection.normSq g
        (c.projection.normalVelocityError g J) x t) *
        c.projection.speed g x t ≤
      eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
        (c.curvature g lambda x t * c.speed g lambda x t) := by
    intro x
    have hNVE := ProductCurve.projection_normalVelocityError c g lambda hlambda hc hi x t ht
    have ha2 : 0 ≤ c.angle g lambda x t ^ 2 := sq_nonneg _
    have hnorm : c.projection.normSq g
        (c.projection.normalVelocityError g J) x t =
        (c.angle g lambda x t ^ 2) ^ 2 * c.projection.curvatureSq g x t := by
      dsimp only [CurveMap.normSq, CurveMap.curvatureSq]
      rw [hNVE]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    have hsqrt : Real.sqrt (c.projection.normSq g
          (c.projection.normalVelocityError g J) x t) =
        c.angle g lambda x t ^ 2 * c.projection.curvature g x t := by
      rw [hnorm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
      rfl
    have hhpos : 0 < c.horizontalSpeedFraction g lambda x t :=
      ProductCurve.horizontalSpeedFraction_pos c g lambda hlambda hi x t ht
    have hpsp : c.projection.speed g x t =
        c.horizontalSpeedFraction g lambda x t * c.speed g lambda x t :=
      ProductCurve.projection_speed_eq c g lambda hlambda hi x t ht
    have h1 : c.projection.curvature g x t *
        (c.horizontalSpeedFraction g lambda x t *
          c.horizontalSpeedFraction g lambda x t) ≤
        c.curvature g lambda x t := by
      nlinarith [ProductCurve.horizontalSpeedFraction_sq_mul_projection_curvature_le
        c g lambda hlambda hc hi x t ht]
    have hAk : c.angle g lambda x t ^ 2 *
        c.projection.curvature g x t *
        (c.horizontalSpeedFraction g lambda x t *
          c.horizontalSpeedFraction g lambda x t) ≤
        c.angle g lambda x t ^ 2 * c.curvature g lambda x t := by
      nlinarith [mul_le_mul_of_nonneg_left h1 ha2]
    have heta_sq_nonneg : 0 ≤ eta ^ 2 := sq_nonneg eta
    have hh_ge : Real.sqrt (1 - eta ^ 2) ≤
        c.horizontalSpeedFraction g lambda x t := by
      rw [ProductCurve.horizontalSpeedFraction]
      refine Real.sqrt_le_sqrt ?_
      have h2 : c.angle g lambda x t ^ 2 ≤ eta ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) heta).2 (hu x)
      linarith
    have hAh : c.angle g lambda x t ^ 2 ≤
        eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
          c.horizontalSpeedFraction g lambda x t := by
      have h2 : c.angle g lambda x t ^ 2 ≤ eta ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) heta).2 (hu x)
      have h3 : 1 ≤ c.horizontalSpeedFraction g lambda x t /
          Real.sqrt (1 - eta ^ 2) := (one_le_div heta_sqrt_pos).mpr hh_ge
      have h4 : eta ^ 2 ≤ eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
          c.horizontalSpeedFraction g lambda x t := by
        calc eta ^ 2 = eta ^ 2 * 1 := by ring
          _ ≤ eta ^ 2 * (c.horizontalSpeedFraction g lambda x t /
              Real.sqrt (1 - eta ^ 2)) := mul_le_mul_of_nonneg_left h3 heta_sq_nonneg
          _ = eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
              c.horizontalSpeedFraction g lambda x t := by ring
      linarith
    have hAC : c.angle g lambda x t ^ 2 * c.curvature g lambda x t ≤
        eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
          (c.curvature g lambda x t * c.horizontalSpeedFraction g lambda x t) := by
      have h := mul_le_mul_of_nonneg_right hAh
        (c.curvature_nonneg g lambda x t)
      nlinarith [h]
    have hfin : c.angle g lambda x t ^ 2 *
        c.projection.curvature g x t *
        c.horizontalSpeedFraction g lambda x t ≤
        eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
          c.curvature g lambda x t := by
      refine le_of_mul_le_mul_right ?_ hhpos
      nlinarith [hAk.trans hAC]
    rw [hsqrt, hpsp]
    calc c.angle g lambda x t ^ 2 * c.projection.curvature g x t *
          (c.horizontalSpeedFraction g lambda x t *
            c.speed g lambda x t)
        = (c.angle g lambda x t ^ 2 * c.projection.curvature g x t *
            c.horizontalSpeedFraction g lambda x t) *
              c.speed g lambda x t := by ring
      _ ≤ (eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
            c.curvature g lambda x t) * c.speed g lambda x t :=
        mul_le_mul_of_nonneg_right hfin
          (c.speed_nonneg g lambda x t)
      _ = eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
          (c.curvature g lambda x t * c.speed g lambda x t) := by ring
  have hint : IntervalIntegrable
      (fun x => c.curvature g lambda x t * c.speed g lambda x t)
      volume 0 1 :=
    ProductCurve.curvature_mul_speed_integrable c g lambda hlambda hc hi t ht
  have hintC : Integrable
      (fun x => eta ^ 2 / Real.sqrt (1 - eta ^ 2) *
        (c.curvature g lambda x t * c.speed g lambda x t))
      (volume.restrict (Ioc (0 : ℝ) 1)) := hint.1.const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun x => Real.sqrt (c.projection.normSq g
        (c.projection.normalVelocityError g J) x t) *
        c.projection.speed g x t) :=
    ae_of_all _ (fun x => mul_nonneg (Real.sqrt_nonneg _)
      (c.projection.speed_nonneg g x t))
  have hle := MeasureTheory.integral_mono_of_nonneg hnn hintC (ae_of_all _ hpoint)
  rw [MeasureTheory.integral_const_mul] at hle
  simpa only [CurveMap.areaError, CurveMap.integral, ProductCurve.totalCurvature,
    ProductCurve.integral, intervalIntegral.integral_of_le zero_le_one] using hle

end ProductCurve

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

theorem exists_projection_immersedOn_areaError_le
    (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    {lambda a b t eta : ℝ} (hlambda : 0 < lambda)
    (hc : c.IsSolutionOn g lambda (Icc a b)) (ht : t ∈ Ico a b)
    (heta : 0 ≤ eta) (heta_one : eta < 1)
    (hu : ∀ x, |c.angle g lambda x t| ≤ eta) :
    ∃ τ, 0 < τ ∧ τ ≤ b - t ∧
      c.projection.ImmersedOn (I := I) (Icc t (t + τ)) ∧
      c.projection.areaError g (Icc t (t + τ)) t ≤
        eta ^ 2 / Real.sqrt (1 - eta ^ 2) * c.totalCurvature g lambda t := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have ha : ∀ x, c.angle g lambda x t ^ 2 < 1 := by
    intro x
    have hangle := abs_le.mp (hu x)
    have hsq : c.angle g lambda x t ^ 2 ≤ eta ^ 2 := by
      nlinarith [hangle.1, hangle.2]
    nlinarith [hsq, heta, heta_one]
  obtain ⟨τ, hτ, hτb, hi⟩ :=
    c.exists_projection_immersedOn_Icc_of_angle_sq_lt_one g hlambda hc.smooth hc.immersed ht ha
  have hsol : c.IsSolutionOn g lambda (Icc t (t + τ)) :=
    hc.mono_Icc ht.1 (by linarith) (by linarith)
  refine ⟨τ, hτ, hτb, hi, ?_⟩
  exact c.projection_areaError_le_of_abs_angle_le g lambda hlambda hsol hi t
    ⟨le_rfl, by linarith⟩ eta heta heta_one hu

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem inner_congr_of_base_eq (g : SmoothRiemannianMetric I M) {a b : M}
    {v w : TangentSpace I a} {v' w' : TangentSpace I b}
    (hab : a = b) (hv : v = v') (hw : w = w') :
    g.inner a v w = g.inner b v' w' := by
  subst hab
  rw [hv, hw]

theorem normalVelocityError_congr {c d : CurveMap M}
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (h : ∀ z t, t ∈ J → c z t = d z t) (x t : ℝ) (ht : t ∈ J) :
    c.normalVelocityError g J x t = d.normalVelocityError g J x t := by
  have hbase : c.lift x t = d.lift x t := h (x : Surgery.Topology.Circle) t ht
  have hslice : ∀ y : ℝ, c.lift y t = d.lift y t :=
    fun y => h (y : Surgery.Topology.Circle) t ht
  have hv : c.velocity (I := I) J x t = d.velocity (I := I) J x t :=
    velocity_congr (fun y s hs => h (y : Surgery.Topology.Circle) s hs) ht
  have hcv : c.curvatureVector g x t = d.curvatureVector g x t :=
    curvatureVector_congr hslice x
  have hX : c.X (I := I) x t = d.X (I := I) x t := X_congr hslice x
  have hspeed : c.speed g x t = d.speed g x t :=
    congrArg Real.sqrt (inner_congr_of_base_eq (g t) hbase hX hX)
  have hT : c.unitTangent g x t = d.unitTangent g x t := by
    simp only [unitTangent, hspeed, hX]
    rfl
  have hW : c.velocity (I := I) J x t - c.curvatureVector g x t =
      d.velocity (I := I) J x t - d.curvatureVector g x t := congrArg₂ (· - ·) hv hcv
  have hi := inner_congr_of_base_eq (g t) hbase hW hT
  dsimp only [normalVelocityError]
  rw [hi, hW, hT]
  rfl

theorem areaError_congr {c d : CurveMap M}
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (h : ∀ z t, t ∈ J → c z t = d z t) (t : ℝ) (ht : t ∈ J) :
    c.areaError g J t = d.areaError g J t := by
  unfold areaError integral
  apply intervalIntegral.integral_congr
  intro x _
  have hbase : c.lift x t = d.lift x t := h (x : Surgery.Topology.Circle) t ht
  have hX : c.X (I := I) x t = d.X (I := I) x t :=
    X_congr (fun y => h (y : Surgery.Topology.Circle) t ht) x
  have he := normalVelocityError_congr (g := g) h x t ht
  have hnorm := inner_congr_of_base_eq (g t) hbase he he
  have hinnerX := inner_congr_of_base_eq (g t) hbase hX hX
  simp only [normSq, speed, hnorm, hinnerX]

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProjectedAreaVariation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/AffineComparison.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open CurveShortening

private def factor (rho : ℝ → ℝ) (s t : ℝ) : ℝ :=
  Real.exp (∫ w in s..t, rho w)

private def affine (rho : ℝ → ℝ) (s t z : ℝ) : ℝ :=
  (factor rho s t)⁻¹ * (z - 2 * Real.pi * ∫ v in s..t, factor rho s v)

private theorem rho_int {rho : ℝ → ℝ} {a b s t : ℝ}
    (hc : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    IntervalIntegrable rho volume s t :=
  (hc.mono (uIcc_subset_Icc hs ht)).intervalIntegrable

private theorem primitive_deriv {rho : ℝ → ℝ} {a b s t : ℝ}
    (hc : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun v => ∫ w in s..v, rho w) (rho t) (Icc a b) t := by
  let : Fact (t ∈ Icc a b) := ⟨ht⟩
  have hm : StronglyMeasurableAtFilter rho (𝓝[Icc a b] t) volume :=
    ⟨Icc a b, self_mem_nhdsWithin, hc.aestronglyMeasurable measurableSet_Icc⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (rho_int hc hs ht) hm (hc t ht)

private theorem factor_cont {rho : ℝ → ℝ} {a b s : ℝ}
    (hc : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b) :
    ContinuousOn (factor rho s) (Icc a b) := by
  intro t ht
  change ContinuousWithinAt (fun v => Real.exp (∫ w in s..v, rho w)) (Icc a b) t
  exact Real.continuous_exp.continuousAt.comp_continuousWithinAt
    (primitive_deriv hc hs ht).continuousWithinAt

private theorem factor_deriv {rho : ℝ → ℝ} {a b s t : ℝ}
    (hc : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (factor rho s) (rho t * factor rho s t) (Icc a b) t := by
  change HasDerivWithinAt (fun v => Real.exp (∫ w in s..v, rho w))
    (rho t * Real.exp (∫ w in s..t, rho w)) (Icc a b) t
  simpa only [mul_comm] using (primitive_deriv hc hs ht).exp

private theorem factor_pos (rho : ℝ → ℝ) (s t : ℝ) : 0 < factor rho s t :=
  Real.exp_pos _

private theorem factor_cocycle {rho : ℝ → ℝ} {a b s u t : ℝ}
    (hc : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b)
    (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) :
    factor rho s t = factor rho s u * factor rho u t := by
  unfold factor
  rw [← intervalIntegral.integral_add_adjacent_intervals (rho_int hc hs hu) (rho_int hc hu ht),
    Real.exp_add]

private theorem factor_primitive_cocycle {rho : ℝ → ℝ} {a b s u t : ℝ}
    (hc : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b)
    (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) :
    (∫ v in s..t, factor rho s v) = (∫ v in s..u, factor rho s v) +
      factor rho s u * ∫ v in u..t, factor rho u v := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (rho_int (factor_cont hc hs) hs hu) (rho_int (factor_cont hc hs) hu ht)]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  exact factor_cocycle hc hs hu (uIcc_subset_Icc hu ht hv)

private theorem affine_cocycle {rho : ℝ → ℝ} {a b s u t : ℝ}
    (hc : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b)
    (hu : u ∈ Icc a b) (ht : t ∈ Icc a b) (z : ℝ) :
    affine rho u t (affine rho s u z) = affine rho s t z := by
  unfold affine
  rw [factor_cocycle hc hs hu ht, factor_primitive_cocycle hc hs hu ht]
  field_simp [(factor_pos rho s u).ne', (factor_pos rho u t).ne']
  ring

private theorem affine_deriv {rho : ℝ → ℝ} {a b s t : ℝ}
    (hc : ContinuousOn rho (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (z : ℝ) :
    HasDerivWithinAt (fun v => affine rho s v z)
      (-2 * Real.pi - rho t * affine rho s t z) (Icc a b) t := by
  have hF := ((factor_deriv hc hs ht).inv (factor_pos rho s t).ne').mul
    ((hasDerivWithinAt_const t (Icc a b) z).sub
      ((primitive_deriv (factor_cont hc hs) hs ht).const_mul (2 * Real.pi)))
  convert! hF using 1
  simp only [affine, Pi.inv_apply, Pi.sub_apply]
  field_simp [(factor_pos rho s t).ne']
  ring

private theorem integral_abs_bound {rho : ℝ → ℝ} {a b s t M : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hbound : ∀ v ∈ Icc a b, |rho v| ≤ M) :
    |∫ w in s..t, rho w| ≤ M * (t - s) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    (f := rho) (C := M) (fun v hv => by
      rw [Real.norm_eq_abs]
      exact hbound v (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hv)))
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using h

private theorem factor_bounds {rho : ℝ → ℝ} {a b s t M : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hbound : ∀ v ∈ Icc a b, |rho v| ≤ M) :
    Real.exp (-M * (t - s)) ≤ factor rho s t ∧
      factor rho s t ≤ Real.exp (M * (t - s)) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp (integral_abs_bound hs ht hst hbound)
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr hhi⟩

private theorem affine_lipschitz {rho : ℝ → ℝ} {a b s t M : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hM : 0 ≤ M) (hbound : ∀ v ∈ Icc a b, |rho v| ≤ M) (z z' : ℝ) :
    |affine rho s t z' - affine rho s t z| ≤ Real.exp (M * (b - a)) * |z' - z| := by
  have hsub : affine rho s t z' - affine rho s t z = (factor rho s t)⁻¹ * (z' - z) := by
    unfold affine
    ring
  have hi : (factor rho s t)⁻¹ ≤ Real.exp (M * (b - a)) := by
    rw [factor, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hlo := (abs_le.mp (integral_abs_bound hs ht hst hbound)).1
    have hlen : M * (t - s) ≤ M * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) hM
    linarith
  rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr (factor_pos rho s t))]
  exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [SigmaCompactSpace Q] [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [hNonempty : Nonempty Q] [hBoundary : I.Boundaryless]


def halfScalarMinimum (G : SolutionFamily (I := I) (M := Q)) (t : ℝ) : ℝ :=
  scalarMinimum G t / 2


def scalarComparisonBound (G : SolutionFamily (I := I) (M := Q)) (a b : ℝ) : ℝ :=
  sSup ((fun t => |halfScalarMinimum G t|) '' Icc a b)


def affineComparison (G : SolutionFamily (I := I) (M := Q)) (s t z : ℝ) : ℝ :=
  (areaIntegratingFactor G s t)⁻¹ *
    (z - 2 * Real.pi * ∫ v in s..t, areaIntegratingFactor G s v)

omit [SigmaCompactSpace Q] hT2 hCompact hNonempty hBoundary in
theorem areaIntegratingFactor_pos (G : SolutionFamily (I := I) (M := Q)) (s t : ℝ) :
    0 < areaIntegratingFactor G s t := Real.exp_pos _

omit [SigmaCompactSpace Q] hT2 hCompact hNonempty hBoundary in
@[simp] theorem affineComparison_self (G : SolutionFamily (I := I) (M := Q)) (s z : ℝ) :
    affineComparison G s s z = z := by
  simp [affineComparison, areaIntegratingFactor]

omit [SigmaCompactSpace Q] hT2 hCompact hNonempty hBoundary in
theorem affineComparison_sub (G : SolutionFamily (I := I) (M := Q)) (s t z z' : ℝ) :
    affineComparison G s t z' - affineComparison G s t z =
      (areaIntegratingFactor G s t)⁻¹ * (z' - z) := by
  unfold affineComparison
  ring

omit [SigmaCompactSpace Q] hT2 hCompact hNonempty hBoundary in
theorem affineComparison_strictMono (G : SolutionFamily (I := I) (M := Q)) (s t : ℝ) :
    StrictMono (affineComparison G s t) := by
  intro z z' h
  unfold affineComparison
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right h _)
    (inv_pos.mpr (areaIntegratingFactor_pos G s t))

omit [SigmaCompactSpace Q] hT2 hCompact hNonempty hBoundary in
private theorem areaIntegratingFactor_eq_factor (G : SolutionFamily (I := I) (M := Q)) (s t : ℝ) :
    areaIntegratingFactor G s t = factor (halfScalarMinimum G) s t := by
  unfold areaIntegratingFactor factor halfScalarMinimum
  rw [intervalIntegral.integral_div]
  congr 1
  ring

omit [SigmaCompactSpace Q] hT2 hCompact hNonempty hBoundary in
private theorem affineComparison_eq_affine (G : SolutionFamily (I := I) (M := Q)) (s t z : ℝ) :
    affineComparison G s t z = affine (halfScalarMinimum G) s t z := by
  unfold affineComparison affine
  simp only [← areaIntegratingFactor_eq_factor]

variable [hConnected : ConnectedSpace Q] {D : RealTimeInterval} {a b : ℝ}
include hT2 hCompact hNonempty hBoundary hConnected

omit [SigmaCompactSpace Q] hCompact hNonempty hBoundary hConnected in
private theorem scalar_window_cont (B : RicciBackground (I := I) (M := Q) D a b) :
    Continuous (fun p : Icc a b × Q => B.family.scalar p.1 p.2) := by
  have hraw : ContinuousOn (fun p : ℝ × Q => B.family.scalar p.1 p.2)
      (D.carrier ×ˢ (univ : Set Q)) := by
    simpa only [SolutionOn.scalar] using B.equation.scalarCont
  have hmap : Continuous (fun p : Icc a b × Q => ((p.1 : ℝ), p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hmem : ∀ p : Icc a b × Q, ((p.1 : ℝ), p.2) ∈ D.carrier ×ˢ (univ : Set Q) :=
    fun p => ⟨D.regular_subset (B.regular p.1.property), mem_univ p.2⟩
  exact hraw.comp_continuous (f := fun p : Icc a b × Q => ((p.1 : ℝ), p.2)) hmap hmem

omit [SigmaCompactSpace Q] hBoundary hConnected in
theorem rfs_width_flow_background
    (B : RicciBackground (I := I) (M := Q) D a b) :
    ContinuousOn (halfScalarMinimum B.family) (Icc a b) ∧
      (∀ t ∈ Icc a b, ∃ q : Q,
        B.family.scalar t q / 2 = halfScalarMinimum B.family t) ∧
      0 ≤ scalarComparisonBound B.family a b ∧
      (∀ t ∈ Icc a b,
        |halfScalarMinimum B.family t| ≤ scalarComparisonBound B.family a b) ∧
      ∃ t ∈ Icc a b,
        |halfScalarMinimum B.family t| = scalarComparisonBound B.family a b := by
  have hscalar := scalar_window_cont B
  have hmin : Continuous (fun t : Icc a b => halfScalarMinimum B.family t) := by
    have hc : Continuous (fun t : Icc a b =>
        sInf ((fun q : Q => B.family.scalar t q) '' (univ : Set Q))) :=
      (isCompact_univ : IsCompact (univ : Set Q)).continuous_sInf
        (f := fun (t : Icc a b) (q : Q) => B.family.scalar t q) hscalar
    simpa only [image_univ, halfScalarMinimum, scalarMinimum] using hc.div_const (2 : ℝ)
  have hcontinuous : ContinuousOn (halfScalarMinimum B.family) (Icc a b) :=
    continuousOn_iff_continuous_domRestrict.mpr hmin
  have hattain : ∀ t ∈ Icc a b, ∃ q : Q, B.family.scalar t q / 2 = halfScalarMinimum B.family t := by
    intro t ht
    have htcont : Continuous (B.family.scalar t) :=
      hscalar.comp (g := fun p : Icc a b × Q => B.family.scalar p.1 p.2)
        (f := fun q : Q => ((⟨t, ht⟩ : Icc a b), q))
        (continuous_const.prodMk continuous_id :
        Continuous (fun q : Q => ((⟨t, ht⟩ : Icc a b), q)))
    obtain ⟨q, _, hq⟩ := (isCompact_univ : IsCompact (univ : Set Q)).exists_sInf_image_eq
      Set.univ_nonempty htcont.continuousOn
    refine ⟨q, ?_⟩
    simpa only [image_univ, halfScalarMinimum, scalarMinimum] using congrArg (fun x : ℝ => x / 2) hq.symm
  obtain ⟨t, ht, hM, hmax⟩ := isCompact_Icc.exists_sSup_image_eq_and_ge
    (nonempty_Icc.mpr B.lt.le) hcontinuous.abs
  have hbound : ∀ v ∈ Icc a b, |halfScalarMinimum B.family v| ≤ scalarComparisonBound B.family a b := by
    intro v hv
    exact (hmax v hv).trans_eq hM.symm
  exact ⟨hcontinuous, hattain, (abs_nonneg _).trans (hbound t ht), hbound, t, ht, hM.symm⟩


omit [SigmaCompactSpace Q] hBoundary hConnected in
theorem areaIntegratingFactor_continuousOn
    (B : RicciBackground (I := I) (M := Q) D a b) {s : ℝ} (hs : s ∈ Icc a b) :
    ContinuousOn (areaIntegratingFactor B.family s) (Icc a b) := by
  have hfun : areaIntegratingFactor B.family s = factor (halfScalarMinimum B.family) s :=
    funext (areaIntegratingFactor_eq_factor B.family s)
  rw [hfun]
  exact factor_cont (rfs_width_flow_background B).1 hs

omit [SigmaCompactSpace Q] hBoundary hConnected in
theorem rfs_width_affine_comparison
    (B : RicciBackground (I := I) (M := Q) D a b) :
    (∀ s ∈ Icc a b, ∀ z t, t ∈ Icc a b →
      HasDerivWithinAt (fun v => affineComparison B.family s v z)
        (-2 * Real.pi - halfScalarMinimum B.family t * affineComparison B.family s t z)
        (Icc a b) t) ∧
    (∀ s ∈ Icc a b, ∀ u ∈ Icc s b, ∀ t ∈ Icc u b, ∀ z,
      affineComparison B.family u t (affineComparison B.family s u z) =
        affineComparison B.family s t z) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
      Real.exp (-scalarComparisonBound B.family a b * (t - s)) ≤
          areaIntegratingFactor B.family s t ∧
        areaIntegratingFactor B.family s t ≤
          Real.exp (scalarComparisonBound B.family a b * (t - s))) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc s b, ∀ z z' : ℝ,
      |affineComparison B.family s t z' - affineComparison B.family s t z| ≤
        Real.exp (scalarComparisonBound B.family a b * (b - a)) * |z' - z|) := by
  obtain ⟨hc, _, hM, hbound, _⟩ := rfs_width_flow_background B
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs z t ht
    simpa only [affineComparison_eq_affine] using affine_deriv hc hs ht z
  · intro s hs u hu t ht z
    have hu' : u ∈ Icc a b := ⟨hs.1.trans hu.1, hu.2⟩
    have ht' : t ∈ Icc a b := ⟨hu'.1.trans ht.1, ht.2⟩
    simpa only [affineComparison_eq_affine] using affine_cocycle hc hs hu' ht' z
  · intro s hs t ht
    have ht' : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
    simpa only [areaIntegratingFactor_eq_factor] using factor_bounds hs ht' ht.1 hbound
  · intro s hs t ht z z'
    have ht' : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
    simpa only [affineComparison_eq_affine] using affine_lipschitz hs ht' ht.1 hM hbound z z'

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/AffineComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/RampAreaEvolution.lean ======
section


noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Families

open Surgery.Topology Width CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [T2Space Q] [CompactSpace Q] [I.Boundaryless]
    {D : RealTimeInterval} {a b : ℝ}

theorem projected_leastArea_slope_le_of_angle_le
    (B : RicciBackground (I := I) (M := Q) D a b)
    (hdim : Module.finrank ℝ E = 3) {lambda eta L Theta : ℝ}
    (hlambda : 0 < lambda) (heta : 0 ≤ eta) (heta_one : eta < 1)
    (hL : 0 ≤ L) (hTheta : 0 ≤ Theta) (c : ProductCurve Q)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc a b))
    (hlen : c.length B.family.metric lambda a ≤ L)
    (hcurv : c.totalCurvature B.family.metric lambda a ≤ Theta)
    (γ : ℝ → ContinuousFreeLoop Q)
    (hγ : ∀ s ∈ Icc a b, ∀ z, γ s z = c.projection z s)
    (hctr : ∀ s ∈ Icc a b, IsContractibleLoop (γ s))
    {t : ℝ} (ht : t ∈ Ico a b)
    (hu : ∀ x, |c.angle B.family.metric lambda x t| ≤ eta) :
    ∀ eps > 0, ∃ dd > 0, ∀ h ∈ Ioo (0 : ℝ) dd, t + h ≤ b →
      (loopFamilyLeastArea B.family.metric γ (t + h) -
          loopFamilyLeastArea B.family.metric γ t) / h ≤
        -2 * Real.pi - halfScalarMinimum B.family t * loopFamilyLeastArea B.family.metric γ t +
          eta ^ 2 / Real.sqrt (1 - eta ^ 2) * ((Theta + L) * Real.exp ((B.C + B.B₀) * (b - a))) + eps := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : Nonempty Q := ⟨γ a 0⟩
  obtain ⟨τ, hτ, hτb, hi, herr⟩ :=
    c.exists_projection_immersedOn_areaError_le B.family.metric hlambda hc ht heta heta_one hu
  have htb : t + τ ≤ b := by linarith
  have htt : t < t + τ := by linarith
  have hsub : Icc t (t + τ) ⊆ Icc a b := Icc_subset_Icc ht.1 htb
  let B' : RicciBackground (I := I) (M := Q) D t (t + τ) :=
    { family := B.family
      smooth := B.smooth
      lt := htt
      regular := fun s hs => B.regular (hsub hs)
      equation := B.equation
      B₀ := B.B₀
      B₁ := B.B₁
      B₂ := B.B₂
      B₀_nonneg := B.B₀_nonneg
      B₁_nonneg := B.B₁_nonneg
      B₂_nonneg := B.B₂_nonneg
      ricci_bound := fun s hs p => B.ricci_bound s (hsub hs) p
      riemann_bound := fun s hs p => B.riemann_bound s (hsub hs) p
      nablaRicci_bound := fun s hs p => B.nablaRicci_bound s (hsub hs) p }
  have hagree : ∀ z s, s ∈ Icc t (t + τ) → (curveOfLoopFamily γ) z s = c.projection z s :=
    fun z s hs => hγ s (hsub hs) z
  have hγsmooth : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc t (t + τ)) := by
    refine (hc.smooth.1.mono (Set.prod_mono Subset.rfl hsub)).congr ?_
    intro p hp
    exact hagree (p.1 : Surgery.Topology.Circle) p.2 hp.2
  have hγi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc t (t + τ)) := by
    intro x s hs
    have hX := CurveMap.X_congr (I := I) (c := curveOfLoopFamily γ) (d := c.projection)
      (t := s) (fun y : ℝ => hagree (y : Surgery.Topology.Circle) s hs) x
    rw [hX]
    exact hi x s hs
  have htJ : t ∈ Icc t (t + τ) := ⟨le_rfl, htt.le⟩
  have herror : (curveOfLoopFamily γ).areaError B.family.metric (Icc t (t + τ)) t ≤
      eta ^ 2 / Real.sqrt (1 - eta ^ 2) * c.totalCurvature B.family.metric lambda t := by
    rw [CurveMap.areaError_congr hagree t htJ]
    exact herr
  have hThetaBound : c.totalCurvature B.family.metric lambda t ≤ ((Theta + L) * Real.exp ((B.C + B.B₀) * (b - a))) := by
    have hsum := c.totalCurvature_add_length_le_exp B lambda hlambda (uniqueDiffOn_Icc B.lt)
      hc B.lt Subset.rfl Subset.rfl a t ⟨le_rfl, B.lt.le⟩ ⟨ht.1, ht.2.le⟩
    have hC : 0 ≤ B.C + B.B₀ := by
      rw [RicciBackground.C]
      nlinarith [B.B₀_nonneg, B.B₁_nonneg, B.B₂_nonneg]
    have hgrow : Real.exp ((B.C + B.B₀) * (t - a)) ≤
        Real.exp ((B.C + B.B₀) * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC)
    have hbound := (hsum.trans
      (mul_le_mul_of_nonneg_left (add_le_add hcurv hlen) (Real.exp_nonneg _))).trans
        (mul_le_mul_of_nonneg_right hgrow (add_nonneg hTheta hL))
    have hnonneg := ProductCurve.length_nonneg B.family.metric lambda t c
    nlinarith [hbound]
  have herror' : (curveOfLoopFamily γ).areaError B.family.metric (Icc t (t + τ)) t ≤
      eta ^ 2 / Real.sqrt (1 - eta ^ 2) * ((Theta + L) * Real.exp ((B.C + B.B₀) * (b - a))) :=
    herror.trans (mul_le_mul_of_nonneg_left hThetaBound
      (div_nonneg (sq_nonneg eta) (Real.sqrt_nonneg _)))
  intro eps heps
  obtain ⟨δ, hδ, hslope⟩ :=
    (rfs_csf_immersed_area B' hdim γ hγsmooth hγi (fun s hs => hctr s (hsub hs))).2.2
      t ⟨le_rfl, htt⟩ eps heps
  refine ⟨min δ τ, lt_min hδ hτ, fun h hh _ => ?_⟩
  have hhδ : h < δ := hh.2.trans_le (min_le_left _ _)
  have hhτ : h < τ := hh.2.trans_le (min_le_right _ _)
  have hbound := hslope h ⟨hh.1, hhδ⟩ (by linarith)
  change (loopFamilyLeastArea B.family.metric γ (t + h) - loopFamilyLeastArea B.family.metric γ t) / h ≤
    -2 * Real.pi - scalarMinimum B.family t * loopFamilyLeastArea B.family.metric γ t / 2 +
      (curveOfLoopFamily γ).areaError B.family.metric (Icc t (t + τ)) t + eps at hbound
  dsimp only [halfScalarMinimum]
  nlinarith [hbound, herror']

end DifferentialGeometry.PDE.RicciFlow.Extinction.Families
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Families/RampAreaEvolution.lean ======
