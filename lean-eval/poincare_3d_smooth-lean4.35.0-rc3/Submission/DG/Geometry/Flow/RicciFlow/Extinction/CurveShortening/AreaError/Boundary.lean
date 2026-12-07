-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaErrorBridge.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Boundary.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.DiskVariationBoundaryFlux
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution
import Submission.DG.Geometry.Curvature.DiskBoundary
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.GaugeNormalization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaErrorBridge.lean ======
section


noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [FiniteDimensional ℝ E] in
theorem inner_sub_smul_self (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (p : Q)
    (W T : TangentSpace 𝓘(ℝ, E) p) (a : ℝ) :
    g.inner p (W - a • T) (W - a • T) =
      g.inner p W W - 2 * a * g.inner p W T + a ^ 2 * g.inner p T T := by
  rw [map_sub (g.inner p), map_smul (g.inner p), sub_apply, smul_apply, smul_eq_mul]
  simp only [map_sub, map_smul, smul_eq_mul, g.symm p T W]
  ring

omit [FiniteDimensional ℝ E] in
theorem inner_smul_self_sq (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (p : Q)
    (T : TangentSpace 𝓘(ℝ, E) p) (a : ℝ) :
    g.inner p (a • T) (a • T) = a ^ 2 * g.inner p T T := by
  rw [map_smul (g.inner p), smul_apply, smul_eq_mul, map_smul (g.inner p T), smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] in
theorem inner_sub_smul_self_eq_orthogonalProjection_add
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (p : Q)
    (W T : TangentSpace 𝓘(ℝ, E) p) (hT : 0 < g.inner p T T) :
    g.inner p (W - g.inner p W T • T) (W - g.inner p W T • T) =
      g.inner p (W - (g.inner p W T / g.inner p T T) • T)
        (W - (g.inner p W T / g.inner p T T) • T) +
      (g.inner p W ((Real.sqrt (g.inner p T T))⁻¹ • T)) ^ 2 *
        (g.inner p T T - 1) ^ 2 := by
  have hsqrt : Real.sqrt (g.inner p T T) ^ 2 = g.inner p T T := Real.sq_sqrt hT.le
  have ht : g.inner p W ((Real.sqrt (g.inner p T T))⁻¹ • T) =
      (Real.sqrt (g.inner p T T))⁻¹ * (g.inner p W T) := by
    rw [map_smul, smul_eq_mul]
  rw [inner_sub_smul_self, inner_sub_smul_self, ht]
  field_simp
  ring_nf
  rw [hsqrt]
  ring

omit [FiniteDimensional ℝ E] in
theorem inner_sub_smul_self_orthogonalProjection_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (p : Q)
    (W T : TangentSpace 𝓘(ℝ, E) p) (hT : 0 < g.inner p T T) :
    g.inner p (W - (g.inner p W T / g.inner p T T) • T)
        (W - (g.inner p W T / g.inner p T T) • T) ≤
      g.inner p (W - g.inner p W T • T) (W - g.inner p W T • T) := by
  rw [inner_sub_smul_self_eq_orthogonalProjection_add g p W T hT]
  have h1 : 0 ≤ (g.inner p W ((Real.sqrt (g.inner p T T))⁻¹ • T)) ^ 2 *
      (g.inner p T T - 1) ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith

omit [FiniteDimensional ℝ E] in
theorem sqrt_inner_sub_smul_self_orthogonalProjection_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (p : Q)
    (W T : TangentSpace 𝓘(ℝ, E) p) (hT : 0 < g.inner p T T) :
    Real.sqrt (g.inner p (W - (g.inner p W T / g.inner p T T) • T)
        (W - (g.inner p W T / g.inner p T T) • T)) ≤
      Real.sqrt (g.inner p (W - g.inner p W T • T) (W - g.inner p W T • T)) :=
  Real.sqrt_le_sqrt (inner_sub_smul_self_orthogonalProjection_le g p W T hT)

omit [FiniteDimensional ℝ E] in
theorem orthogonalProjection_smul_eq_unitTangentProjection
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (p : Q)
    (W T : TangentSpace 𝓘(ℝ, E) p) (a : ℝ) (ha : a ≠ 0) :
    W - (g.inner p W (a • T) / g.inner p (a • T) (a • T)) • (a • T) =
      W - g.inner p W ((Real.sqrt (g.inner p T T))⁻¹ • T) •
        ((Real.sqrt (g.inner p T T))⁻¹ • T) := by
  have hq : 0 ≤ g.inner p T T := metric_inner_self_nonneg g p T
  have hsqrt : Real.sqrt (g.inner p T T) ^ 2 = g.inner p T T := Real.sq_sqrt hq
  have hsmul : g.inner p (a • T) (a • T) = a ^ 2 * g.inner p T T :=
    inner_smul_self_sq g p T a
  have hinner : g.inner p W (a • T) = a * g.inner p W T := by
    rw [map_smul, smul_eq_mul]
  have hinner2 : g.inner p W ((Real.sqrt (g.inner p T T))⁻¹ • T) =
      (Real.sqrt (g.inner p T T))⁻¹ * g.inner p W T := by
    rw [map_smul, smul_eq_mul]
  rw [hsmul, hinner, hinner2]
  congr 1
  simp only [smul_smul]
  congr 1
  by_cases hT0 : g.inner p T T = 0
  · simp [hT0]
  · have hpos : 0 < g.inner p T T := lt_of_le_of_ne hq (Ne.symm hT0)
    have hsq : Real.sqrt (g.inner p T T) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
    ring_nf
    rw [hsqrt]

omit [FiniteDimensional ℝ E] in
theorem orthogonalProjection_eq_unitTangentProjection
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (p : Q)
    (W T : TangentSpace 𝓘(ℝ, E) p) :
    W - (g.inner p W T / g.inner p T T) • T =
      W - g.inner p W ((Real.sqrt (g.inner p T T))⁻¹ • T) •
        ((Real.sqrt (g.inner p T T))⁻¹ • T) := by
  have h := orthogonalProjection_smul_eq_unitTangentProjection g p W T 1 one_ne_zero
  simpa only [one_smul] using h

def SmoothDisk.boundaryUnitTangent (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (x : ℝ) :
    TangentSpace 𝓘(ℝ, E) (u.map (diskBoundary (x : Surgery.Topology.Circle))) :=
  (u.boundarySpeed g x)⁻¹ • u.boundaryTangent (diskBoundary (x : Surgery.Topology.Circle))

def SmoothDisk.boundaryNormalVelocityProjection (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (gamma : RegularLoop 𝓘(ℝ, E) Q)
    (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z)) (x : ℝ) :
    TangentSpace 𝓘(ℝ, E) (u.map (diskBoundary (x : Surgery.Topology.Circle))) :=
  let T := u.boundaryTangent (diskBoundary (x : Surgery.Topology.Circle))
  let W := u.boundaryNormalVelocity g gamma sigma htrace V x
  W - (g.inner (u.map (diskBoundary (x : Surgery.Topology.Circle))) W T /
    g.inner (u.map (diskBoundary (x : Surgery.Topology.Circle))) T T) • T

def SmoothDisk.boundaryNormalVelocityErrorDensity (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (gamma : RegularLoop 𝓘(ℝ, E) Q)
    (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z)) (x : ℝ) : ℝ :=
  Real.sqrt (g.inner (u.map (diskBoundary (x : Surgery.Topology.Circle)))
      (u.boundaryNormalVelocityProjection g gamma sigma htrace V x)
      (u.boundaryNormalVelocityProjection g gamma sigma htrace V x)) * u.boundarySpeed g x

theorem SmoothDisk.boundaryNormalVelocityErrorDensity_eq_unitTangentProjection
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z)) (x : ℝ) :
    u.boundaryNormalVelocityErrorDensity g gamma sigma htrace V x =
      Real.sqrt (g.inner (u.map (diskBoundary (x : Surgery.Topology.Circle)))
        (u.boundaryNormalVelocity g gamma sigma htrace V x -
          g.inner (u.map (diskBoundary (x : Surgery.Topology.Circle)))
            (u.boundaryNormalVelocity g gamma sigma htrace V x) (u.boundaryUnitTangent g x) •
            u.boundaryUnitTangent g x)
        (u.boundaryNormalVelocity g gamma sigma htrace V x -
          g.inner (u.map (diskBoundary (x : Surgery.Topology.Circle)))
            (u.boundaryNormalVelocity g gamma sigma htrace V x) (u.boundaryUnitTangent g x) •
            u.boundaryUnitTangent g x)) * u.boundarySpeed g x := by
  simp only [SmoothDisk.boundaryNormalVelocityErrorDensity, SmoothDisk.boundaryUnitTangent,
    SmoothDisk.boundarySpeed, SmoothDisk.boundaryTangent,
    SmoothDisk.boundaryNormalVelocityProjection]
  rw [orthogonalProjection_eq_unitTangentProjection]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem SmoothDisk.curveOfLoopFamily_lift_eq_map_diskBoundary
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (gamma : RegularLoop 𝓘(ℝ, E) Q)
    (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    (γ : ℝ → Surgery.Topology.ContinuousFreeLoop Q) (t : ℝ)
    (hslice : ∀ θ : Surgery.Topology.Circle, γ t θ = gamma θ) (x : ℝ) :
    (curveOfLoopFamily γ).lift (sigma.lift x) t =
      u.map (diskBoundary (x : Surgery.Topology.Circle)) := by
  rw [CurveMap.lift, curveOfLoopFamily, htrace (x : Surgery.Topology.Circle), sigma.lift_eq x]
  exact hslice (sigma.lift x : Surgery.Topology.Circle)

theorem SmoothDisk.boundaryNormalVelocityErrorDensity_eq_curve
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Q) (gamma : RegularLoop 𝓘(ℝ, E) Q)
    (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z))
    (γ : ℝ → Surgery.Topology.ContinuousFreeLoop Q)
    (J : Set ℝ) (t : ℝ)
    (hpoint : ∀ x : ℝ, (curveOfLoopFamily γ).lift (sigma.lift x) t =
      u.map (diskBoundary (x : Surgery.Topology.Circle)))
    (hvelocity : ∀ x : ℝ, V (diskBoundary (x : Surgery.Topology.Circle)) =
      (curveOfLoopFamily γ).velocity (I := 𝓘(ℝ, E)) J (sigma.lift x) t)
    (hcurvature : ∀ x : ℝ, u.boundaryCurvatureVelocity (G t) gamma sigma htrace x =
      (curveOfLoopFamily γ).curvatureVector G (sigma.lift x) t)
    (htangent : ∀ x : ℝ, u.boundaryTangent (diskBoundary (x : Surgery.Topology.Circle)) =
      deriv (sigma.lift) x • (curveOfLoopFamily γ).X (I := 𝓘(ℝ, E)) (sigma.lift x) t)
    (x : ℝ) :
    u.boundaryNormalVelocityErrorDensity (G t) gamma sigma htrace V x =
      (Real.sqrt ((curveOfLoopFamily γ).normSq G ((curveOfLoopFamily γ).normalVelocityError G J)
          (sigma.lift x) t) * (curveOfLoopFamily γ).speed G (sigma.lift x) t) *
        deriv (sigma.lift) x := by
  set c : CurveMap Q := curveOfLoopFamily γ with hc
  set a : ℝ := deriv (sigma.lift) x with ha
  set z : Disk := diskBoundary (x : Surgery.Topology.Circle) with hz
  have hpointx : c.lift (sigma.lift x) t = u.map z := by rw [hpoint x, hz]
  have hW : u.boundaryNormalVelocity (G t) gamma sigma htrace V x =
      c.velocity J (sigma.lift x) t - c.curvatureVector G (sigma.lift x) t := by
    rw [SmoothDisk.boundaryNormalVelocity, hvelocity x, hcurvature x]
    rfl
  have hT : u.boundaryTangent z = a • c.X (I := 𝓘(ℝ, E)) (sigma.lift x) t := by
    rw [hz, ha, hc, htangent x]
  have ha_nonneg : 0 ≤ a := by rw [ha]; exact sigma.monotone_lift.deriv_nonneg
  have hsp : u.boundarySpeed (G t) x = a * c.speed G (sigma.lift x) t := by
    have h1 : u.boundarySpeed (G t) x = Real.sqrt ((G t).inner (u.map z)
        (u.boundaryTangent z) (u.boundaryTangent z)) := rfl
    have hs2 : (c.speed G (sigma.lift x) t) ^ 2 =
        (G t).inner (c.lift (sigma.lift x) t) (c.X (sigma.lift x) t) (c.X (sigma.lift x) t) :=
      Real.sq_sqrt
        (metric_inner_self_nonneg (G t) (c.lift (sigma.lift x) t) (c.X (sigma.lift x) t))
    rw [h1, ← hpointx, hT, inner_smul_self_sq, ← hs2, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_nonneg ha_nonneg,
      abs_of_nonneg (c.speed_nonneg G (sigma.lift x) t)]
  by_cases ha0 : a = 0
  · have hz0 : u.boundarySpeed (G t) x = 0 := by rw [hsp, ha0, zero_mul]
    simp only [SmoothDisk.boundaryNormalVelocityErrorDensity]
    rw [hz0, mul_zero, ha0, mul_zero]
  · have hproj : u.boundaryNormalVelocityProjection (G t) gamma sigma htrace V x =
        c.normalVelocityError G J (sigma.lift x) t := by
      simp only [SmoothDisk.boundaryNormalVelocityProjection, CurveMap.normalVelocityError,
        CurveMap.unitTangent, CurveMap.speed]
      rw [← hpointx, hW, hT]
      exact orthogonalProjection_smul_eq_unitTangentProjection (G t) (c.lift (sigma.lift x) t)
        (c.velocity J (sigma.lift x) t - c.curvatureVector G (sigma.lift x) t)
        (c.X (sigma.lift x) t) a ha0
    have hsqrt : Real.sqrt ((G t).inner (u.map z)
          (u.boundaryNormalVelocityProjection (G t) gamma sigma htrace V x)
          (u.boundaryNormalVelocityProjection (G t) gamma sigma htrace V x)) =
        Real.sqrt ((G t).inner (c.lift (sigma.lift x) t)
          (c.normalVelocityError G J (sigma.lift x) t)
          (c.normalVelocityError G J (sigma.lift x) t)) := by
      rw [hproj, ← hpointx]
    simp only [SmoothDisk.boundaryNormalVelocityErrorDensity, CurveMap.normSq]
    rw [hsqrt, hsp, ha, hc]
    ring

theorem intervalIntegral_comp_lift_mul_deriv_eq (sigma : SmoothWeaklyMonotoneCircleMap)
    (F : ℝ → ℝ) (hF : Continuous F) (hper : Function.Periodic F 1) :
    (∫ x in (0 : ℝ)..1, F (sigma.lift x) * deriv (sigma.lift) x) =
      ∫ y in (0 : ℝ)..1, F y := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (sigma.lift) (deriv (sigma.lift) x) x :=
    fun x _ => (sigma.smooth_lift.differentiable (by simp) x).hasDerivAt
  have hcont : ContinuousOn (deriv (sigma.lift)) (uIcc (0 : ℝ) 1) :=
    (sigma.smooth_lift.continuous_deriv (by simp)).continuousOn
  have hmain := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1) hderiv hcont hF
  have hinc : sigma.lift 1 = sigma.lift 0 + 1 := by simpa using sigma.increment 0
  rw [hinc] at hmain
  simp only [Function.comp_apply] at hmain
  rw [hmain]
  simpa using hper.intervalIntegral_add_eq (sigma.lift 0) 0

theorem SmoothDisk.integral_boundaryNormalVelocityErrorDensity_eq_areaError
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Q) (gamma : RegularLoop 𝓘(ℝ, E) Q)
    (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma.toContinuousLoop (sigma.map theta))
    (V : ∀ z : Disk, TangentSpace 𝓘(ℝ, E) (u.map z))
    (γ : ℝ → Surgery.Topology.ContinuousFreeLoop Q)
    (J : Set ℝ) (t : ℝ)
    (hpoint : ∀ x : ℝ, (curveOfLoopFamily γ).lift (sigma.lift x) t =
      u.map (diskBoundary (x : Surgery.Topology.Circle)))
    (hvelocity : ∀ x : ℝ, V (diskBoundary (x : Surgery.Topology.Circle)) =
      (curveOfLoopFamily γ).velocity (I := 𝓘(ℝ, E)) J (sigma.lift x) t)
    (hcurvature : ∀ x : ℝ, u.boundaryCurvatureVelocity (G t) gamma sigma htrace x =
      (curveOfLoopFamily γ).curvatureVector G (sigma.lift x) t)
    (htangent : ∀ x : ℝ, u.boundaryTangent (diskBoundary (x : Surgery.Topology.Circle)) =
      deriv (sigma.lift) x • (curveOfLoopFamily γ).X (I := 𝓘(ℝ, E)) (sigma.lift x) t)
    (hcontinuous : Continuous (fun y : ℝ => Real.sqrt ((curveOfLoopFamily γ).normSq G
        ((curveOfLoopFamily γ).normalVelocityError G J) y t) * (curveOfLoopFamily γ).speed G y t))
    (hperiodic : Function.Periodic (fun y : ℝ => Real.sqrt ((curveOfLoopFamily γ).normSq G
        ((curveOfLoopFamily γ).normalVelocityError G J) y t) *
        (curveOfLoopFamily γ).speed G y t) 1) :
    (∫ x in (0 : ℝ)..1, u.boundaryNormalVelocityErrorDensity (G t) gamma sigma htrace V x) =
      (curveOfLoopFamily γ).areaError G J t := by
  have hρ : ∀ x ∈ uIcc (0 : ℝ) 1,
      u.boundaryNormalVelocityErrorDensity (G t) gamma sigma htrace V x =
        (fun y : ℝ => Real.sqrt ((curveOfLoopFamily γ).normSq G
          ((curveOfLoopFamily γ).normalVelocityError G J) y t) *
          (curveOfLoopFamily γ).speed G y t) (sigma.lift x) * deriv (sigma.lift) x := by
    intro x _
    exact u.boundaryNormalVelocityErrorDensity_eq_curve G gamma sigma htrace V γ J t
      hpoint hvelocity hcurvature htangent x
  rw [intervalIntegral.integral_congr hρ,
    intervalIntegral_comp_lift_mul_deriv_eq sigma _ hcontinuous hperiodic]
  simp only [CurveMap.areaError, CurveMap.integral]

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaErrorBridge.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Boundary.lean ======
section


section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem SmoothDisk.isotopyVelocity_boundary_eq_curve_velocity
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (γ : ℝ → Surgery.Topology.ContinuousFreeLoop Q)
    (sigma : SmoothWeaklyMonotoneCircleMap) {J : Set ℝ} {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ t₀ (sigma.map theta))
    (Phi : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q Q ∞)
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ J, ∀ theta, Phi t (γ t₀ theta) = γ t theta) (x : ℝ) :
    u.isotopyVelocity Phi J t₀ hid (diskBoundary (x : Surgery.Topology.Circle)) =
      (curveOfLoopFamily γ).velocity (I := 𝓘(ℝ, E)) J (sigma.lift x) t₀ := by
  change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun t => Phi t (u.map (diskBoundary (x : Surgery.Topology.Circle)))) J t₀ 1 = _
  unfold CurveMap.velocity
  apply congrArg (fun L : ℝ →L[ℝ] E => L 1)
  apply mfderivWithin_congr_of_mem _ ht₀
  intro t ht
  rw [htrace, hboundary t ht, sigma.lift_eq]
  rfl


theorem SmoothDisk.boundaryCurvatureVelocity_eq_curve_curvatureVector [FiniteDimensional ℝ E]
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma (sigma.map theta))
    (γ : ℝ → Surgery.Topology.ContinuousFreeLoop Q) (t : ℝ)
    (hslice : γ t = gamma.toContinuousLoop) (x : ℝ) :
    u.boundaryCurvatureVelocity (G t) gamma sigma htrace x =
      (curveOfLoopFamily γ).curvatureVector G (sigma.lift x) t := by
  change riemannianCurveCurvature (G t) (fun y => gamma (y : Surgery.Topology.Circle))
      (sigma.lift x) = riemannianCurveCurvature (G t)
        (fun y : ℝ => γ t (y : Surgery.Topology.Circle)) (sigma.lift x)
  have hs : (fun y : ℝ => γ t (y : Surgery.Topology.Circle)) =
      fun y : ℝ => gamma (y : Surgery.Topology.Circle) := by
    rw [hslice]
  rw [hs]

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem SmoothDisk.boundaryTangent_eq_deriv_lift_smul_loopVelocity
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma (sigma.map theta))
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U) (x : ℝ) :
    u.boundaryTangent (diskBoundary (x : Surgery.Topology.Circle)) =
      deriv sigma.lift x • loopVelocity (I := 𝓘(ℝ, E)) gamma.toContinuousLoop (sigma.lift x) := by
  obtain ⟨hUeq, N, hN, hDN, hUN⟩ := hU
  have hangle (y : ℝ) :
      (diskBoundary (y : Surgery.Topology.Circle) : ℂ) = circleMap 0 1 (2 * Real.pi * y) := by
    have h := diskBoundary_angle (2 * Real.pi * y)
    rwa [mul_div_cancel_left₀ y (by positivity : (2 * Real.pi) ≠ 0)] at h
  have hUat : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U
      (circleMap 0 1 (2 * Real.pi * x)) :=
    (hUN.contMDiffAt (hN.mem_nhds (hDN (circleMap_mem_closedBall 0 (by norm_num)
      _)))).mdifferentiableAt
      (by simp)
  have hboundary : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ circleMap 0 1)
      (2 * Real.pi * x) :=
    hUat.comp _ (differentiable_circleMap 0 1 _).mdifferentiableAt
  have hscale : HasDerivAt (fun y : ℝ => 2 * Real.pi * y) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hchain := congrArg (fun p : TangentBundle 𝓘(ℝ, E) Q => (p.2 : E))
    (tangent_velocity_comp hboundary hscale.differentiableAt)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      ((U ∘ circleMap 0 1) ∘ (fun y : ℝ => 2 * Real.pi * y)) x 1 =
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ circleMap 0 1) (2 * Real.pi * x)
      (deriv (fun y : ℝ => 2 * Real.pi * y) x) at hchain
  rw [hscale.deriv] at hchain
  have hfactor : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ circleMap 0 1) (2 * Real.pi * x)
      (2 * Real.pi) = (2 * Real.pi) •
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (U ∘ circleMap 0 1) (2 * Real.pi * x) 1 := by
    rw [← map_smul]
    simp only [smul_eq_mul, mul_one]
  rw [hfactor, mfderiv_diskMapBoundary hUat] at hchain
  have hleft : u.boundaryTangent (diskBoundary (x : Surgery.Topology.Circle)) =
      (2 * Real.pi) • diskMapPartial U (circleMap 0 1 (2 * Real.pi * x))
        (Complex.I * circleMap 0 1 (2 * Real.pi * x)) := by
    rw [SmoothDisk.boundaryTangent,
      SmoothDisk.differential_eq_diskMapPartial u ⟨hUeq, N, hN, hDN, hUN⟩]
    rw [diskMapPartial, map_smul, hangle]
    rfl
  have hfun : ((U ∘ circleMap 0 1) ∘ (fun y : ℝ => 2 * Real.pi * y)) =
      loopLift gamma.toContinuousLoop ∘ sigma.lift := by
    funext y
    change U (circleMap 0 1 (2 * Real.pi * y)) = gamma (sigma.lift y : Surgery.Topology.Circle)
    rw [← hangle y, hUeq, htrace, sigma.lift_eq]
  rw [hfun] at hchain
  have hgamma := gamma.contMDiff_lift.mdifferentiable (by norm_num) (sigma.lift x)
  have hsigma := sigma.smooth_lift.differentiable (by simp) x
  have htracechain := congrArg (fun p : TangentBundle 𝓘(ℝ, E) Q => (p.2 : E))
    (tangent_velocity_comp hgamma hsigma)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (loopLift gamma.toContinuousLoop ∘ sigma.lift) x 1 =
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (loopLift gamma.toContinuousLoop) (sigma.lift x)
      (deriv sigma.lift x) at htracechain
  rw [hleft, ← hchain, htracechain, loopVelocity, ← map_smul]
  simp only [smul_eq_mul, mul_one]


theorem SmoothDisk.boundaryAreaError_isotopy_eq_curve_areaError [FiniteDimensional ℝ E]
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma (sigma.map theta))
    {U : ℂ → Q} (hU : SmoothDiskExtension (E := E) u.map U)
    (γ : ℝ → Surgery.Topology.ContinuousFreeLoop Q) {J : Set ℝ} {t : ℝ} (ht : t ∈ J)
    (hslice : γ t = gamma.toContinuousLoop)
    (Phi : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q Q ∞)
    (hid : ∀ q, Phi t q = q)
    (hboundary : ∀ s ∈ J, ∀ theta, Phi s (γ t theta) = γ s theta)
    (hcontinuous : Continuous (fun y : ℝ => Real.sqrt ((curveOfLoopFamily γ).normSq G
        ((curveOfLoopFamily γ).normalVelocityError G J) y t) * (curveOfLoopFamily γ).speed G y t))
    (hperiodic : Function.Periodic (fun y : ℝ => Real.sqrt ((curveOfLoopFamily γ).normSq G
        ((curveOfLoopFamily γ).normalVelocityError G J) y t) *
        (curveOfLoopFamily γ).speed G y t) 1) :
    u.boundaryAreaError (G t) gamma sigma htrace (u.isotopyVelocity Phi J t hid) =
      (curveOfLoopFamily γ).areaError G J t := by
  have htraceγ : ∀ theta, u.map (diskBoundary theta) = γ t (sigma.map theta) := by
    rw [hslice]
    exact htrace
  apply SmoothDisk.integral_boundaryNormalVelocityErrorDensity_eq_areaError u G gamma sigma htrace
    (u.isotopyVelocity Phi J t hid) γ J t
  · exact SmoothDisk.curveOfLoopFamily_lift_eq_map_diskBoundary u gamma sigma htrace γ t
      (fun theta => congrArg (fun f : Surgery.Topology.ContinuousFreeLoop Q => f theta) hslice)
  · exact SmoothDisk.isotopyVelocity_boundary_eq_curve_velocity u γ sigma ht htraceγ Phi hid
      hboundary
  · exact SmoothDisk.boundaryCurvatureVelocity_eq_curve_curvatureVector u G gamma sigma htrace γ t
      hslice
  · intro x
    have htan := SmoothDisk.boundaryTangent_eq_deriv_lift_smul_loopVelocity u gamma sigma htrace hU
      x
    have hX : (curveOfLoopFamily γ).X (I := 𝓘(ℝ, E)) (sigma.lift x) t =
        loopVelocity (I := 𝓘(ℝ, E)) gamma.toContinuousLoop (sigma.lift x) := by
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun y : ℝ => γ t (y : Surgery.Topology.Circle))
          (sigma.lift x) 1 = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
            (fun y : ℝ => gamma.toContinuousLoop (y : Surgery.Topology.Circle)) (sigma.lift x) 1
      rw [hslice]
    rw [hX]
    exact htan
  · exact hcontinuous
  · exact hperiodic



end DifferentialGeometry.PDE.RicciFlow.Extinction.Width


namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem continuousOn_normalVelocityError_density [T2Space M] [I.Boundaryless] {D : RealTimeInterval}
    (g : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g) {J : Set ℝ} (hJreg : J ⊆ D.regular)
    (hJuniq : UniqueDiffOn ℝ J) (c : CurveMap M) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) :
    ContinuousOn (fun p : ℝ × ℝ =>
      Real.sqrt (c.normSq g (c.normalVelocityError g J) p.1 p.2) * c.speed g p.1 p.2)
      (univ ×ˢ J) := by
  have hκ : Field.SmoothOn (I := I) (c.curvatureVector g) J :=
    Field.smoothOn_curvatureVector g hG hJreg hJuniq c hc hi
  have hv : CurveMap.Field.SmoothOn (I := I) (c.velocity (I := I) J) J :=
    CurveMap.Field.smoothOn_velocity c hc hJuniq
  have hW : CurveMap.Field.SmoothOn (I := I)
      (fun x t => c.velocity (I := I) J x t - c.curvatureVector g x t) J :=
    CurveMap.Field.smoothOn_sub hc _ _ hv hκ
  have hT : CurveMap.Field.SmoothOn (I := I) (c.unitTangent g) J :=
    CurveMap.Field.smoothOn_unitTangent g hG hJreg c hc hi
  have hinner : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (g p.2).inner (c.lift p.1 p.2)
      (c.velocity (I := I) J p.1 p.2 - c.curvatureVector g p.1 p.2)
      (c.unitTangent g p.1 p.2)) (univ ×ˢ J) :=
    CurveMap.Field.smoothOn_inner g hG hJreg c hc _ _ hW hT
  have hsmul : CurveMap.Field.SmoothOn (I := I)
      (fun x t => ((g t).inner (c.lift x t)
        (c.velocity (I := I) J x t - c.curvatureVector g x t)
        (c.unitTangent g x t)) • c.unitTangent g x t) J :=
    CurveMap.Field.smoothOn_const_smul c hc
      (fun x t => (g t).inner (c.lift x t)
        (c.velocity (I := I) J x t - c.curvatureVector g x t)
        (c.unitTangent g x t)) hinner (c.unitTangent g) hT
  have hNVE : CurveMap.Field.SmoothOn (I := I) (c.normalVelocityError g J) J :=
    (CurveMap.Field.smoothOn_sub hc _ _ hW hsmul).congr fun p hp => by
      simp only [CurveMap.normalVelocityError]
  have hnorm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ =>
      c.normSq g (c.normalVelocityError g J) p.1 p.2) (univ ×ˢ J) :=
    CurveMap.Field.smoothOn_inner g hG hJreg c hc (c.normalVelocityError g J)
      (c.normalVelocityError g J) hNVE hNVE
  have hsqrt : ContinuousOn (fun p : ℝ × ℝ =>
      Real.sqrt (c.normSq g (c.normalVelocityError g J) p.1 p.2)) (univ ×ˢ J) :=
    hnorm.continuousOn.sqrt
  have hspeed : ContinuousOn (fun p : ℝ × ℝ => c.speed g p.1 p.2) (univ ×ˢ J) :=
    (CurveMap.Field.smoothOn_speed g hG hJreg c hc hi).continuousOn
  have hint : ContinuousOn (fun p : ℝ × ℝ =>
      Real.sqrt (c.normSq g (c.normalVelocityError g J) p.1 p.2) * c.speed g p.1 p.2)
      (univ ×ˢ J) := hsqrt.mul hspeed
  exact hint

theorem periodic_normalVelocityError_density (g : ℝ → SmoothRiemannianMetric I M)
    (c : CurveMap M) {J : Set ℝ} (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) {t : ℝ} (ht : t ∈ J) :
    Function.Periodic (fun x : ℝ => Real.sqrt (c.normSq g (c.normalVelocityError g J) x t) *
      c.speed g x t) 1 := by
  intro x
  have hγ := (c.smooth_slice hc ht).mdifferentiableAt (x := x + 1) (by simp)
  have hN : c.normalVelocityError g J (x + 1) t = c.normalVelocityError g J x t := by
    simp only [normalVelocityError, c.velocity_add_period J t x,
      c.curvatureVector_add_period g J hc hi t ht x, c.unitTangent_add_period g t x hγ]
    congr 5
    exact c.lift_add_period t x
  simp only [normSq, hN, c.speed_add_period g t x hγ]
  congr 5
  exact c.lift_add_period t x

theorem areaError_eq_of_subset
    (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    {J K : Set ℝ} (hc : c.SmoothOn (I := I) J) (hsub : K ⊆ J)
    {t : ℝ} (ht : t ∈ K) (hK : UniqueDiffWithinAt ℝ K t) :
    c.areaError g K t = c.areaError g J t := by
  have hvel (x : ℝ) : c.velocity (I := I) K x t =
      c.velocity (I := I) J x t := by
    have hdiff := (c.time_slice_contMDiffOn J hc x t (hsub ht)).mdifferentiableWithinAt (by simp)
    exact congrArg (fun L : ℝ →L[ℝ] E => L 1)
      (hdiff.mfderivWithin_mono hK.uniqueMDiffWithinAt hsub)
  have hnormal : ∀ x, c.normalVelocityError g K x t = c.normalVelocityError g J x t := by
    intro x
    simp only [CurveMap.normalVelocityError, hvel x]
  simp only [CurveMap.areaError, CurveMap.integral, CurveMap.normSq, hnormal]

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap


namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open CurveShortening
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]

theorem SmoothDisk.boundaryAreaError_isotopy_eq_areaError [CompactSpace Q]
    {D : RealTimeInterval} (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (hG : MetricFamilySmoothOn D G) {J : Set ℝ} (hJ : J ⊆ D.regular)
    (hJuniq : UniqueDiffOn ℝ J)
    (γ : ℝ → Surgery.Topology.ContinuousFreeLoop Q)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := 𝓘(ℝ, E)) J)
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := 𝓘(ℝ, E)) J)
    {t : ℝ} (ht : t ∈ J)
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (hslice : γ t = gamma.toContinuousLoop)
    (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma (sigma.map theta))
    (Phi : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q Q ∞)
    (hid : ∀ q, Phi t q = q)
    (hboundary : ∀ s ∈ J, ∀ theta, Phi s (γ t theta) = γ s theta) :
    u.boundaryAreaError (G t) gamma sigma htrace (u.isotopyVelocity Phi J t hid) =
      (curveOfLoopFamily γ).areaError G J t := by
  obtain ⟨U, hU⟩ := SmoothDisk.exists_smoothDiskExtension u
  have hcont : Continuous (fun y : ℝ => Real.sqrt ((curveOfLoopFamily γ).normSq G
      ((curveOfLoopFamily γ).normalVelocityError G J) y t) * (curveOfLoopFamily γ).speed G y t) :=
        by
    have hdensity := CurveMap.continuousOn_normalVelocityError_density G hG hJ hJuniq
      (curveOfLoopFamily γ) hγ hi
    have hcont' := hdensity.comp (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun y : ℝ => (y, t)) univ (univ ×ˢ J) from fun y _ => ⟨mem_univ y, ht⟩)
    exact continuousOn_univ.mp hcont'
  exact SmoothDisk.boundaryAreaError_isotopy_eq_curve_areaError u G gamma sigma htrace hU
    γ ht hslice Phi hid hboundary hcont
    (CurveMap.periodic_normalVelocityError_density G (curveOfLoopFamily γ) hγ hi ht)

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Boundary.lean ======
