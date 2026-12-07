-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/CurveUnitReparametrization.lean, DifferentialGeometry/Geometry/Curvature/CurveReparametrization.lean, DifferentialGeometry/Geometry/Curvature/DiskTraceCurvature.lean, DifferentialGeometry/Geometry/Curvature/DiskTraceDensity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.DiskBoundary
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/CurveUnitReparametrization.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem velocity_reparam {γ : ℝ → M} {φ : ℝ → ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (φ t))
    (hφ : DifferentiableAt ℝ φ t) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ ∘ φ) t 1 =
      deriv φ t • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (φ t) 1 := by
  have h := congrArg (fun p : TangentBundle 𝓘(ℝ, E) M => (p.2 : E))
    (tangent_velocity_comp hγ hφ)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ ∘ φ) t 1 =
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (φ t) (deriv φ t) at h
  apply h.trans
  erw [← map_smul]
  congr 1
  change deriv φ t = deriv φ t * (1 : ℝ)
  exact (mul_one _).symm


theorem riemannianCurveSpeed_reparam (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} {φ : ℝ → ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (φ t))
    (hφ : DifferentiableAt ℝ φ t) :
    riemannianCurveSpeed g (γ ∘ φ) t = |deriv φ t| * riemannianCurveSpeed g γ (φ t) := by
  unfold riemannianCurveSpeed
  erw [velocity_reparam hγ hφ]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl



theorem riemannianCurveUnitTangent_reparam (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} {φ : ℝ → ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (φ t))
    (hφ : DifferentiableAt ℝ φ t) (hpos : 0 < deriv φ t) :
    riemannianCurveUnitTangent g (γ ∘ φ) t = riemannianCurveUnitTangent g γ (φ t) := by
  unfold riemannianCurveUnitTangent
  rw [riemannianCurveSpeed_reparam g hγ hφ, abs_of_pos hpos]
  erw [velocity_reparam hγ hφ]
  rw [smul_smul]
  congr 1
  field_simp

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/CurveUnitReparametrization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurveReparametrization.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry Filter
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]




theorem riemannianCurveCurvature_reparam_pos (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1 ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {t : ℝ} (hpos : 0 < deriv φ t) :
    riemannianCurveCurvature g (γ ∘ φ) t = riemannianCurveCurvature g γ (φ t) := by
  have hgd (s : ℝ) := hγ.mdifferentiable (by simp) s
  have hpd (s : ℝ) := hφ.differentiable (by simp) s
  have hevent : ∀ᶠ s in 𝓝 t, 0 < deriv φ s :=
    (hφ.continuous_deriv (by simp)).continuousAt.eventually (lt_mem_nhds hpos)
  have hT : ∀ᶠ s in 𝓝 t,
      riemannianCurveUnitTangent g (γ ∘ φ) s = riemannianCurveUnitTangent g γ (φ s) := by
    filter_upwards [hevent] with s hs
    exact riemannianCurveUnitTangent_reparam g (hgd _) (hpd _) hs
  have hcov := covDerivAlong_congr_of_eventuallyEq g (γ ∘ φ) hT
  have hrep := (contDiffAt_chartRepAt_of_section
    ((contMDiff_riemannianCurveUnitTangent g hγ hi).contMDiffAt (x := φ t))).differentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hcomp := covDerivAlong_comp g γ (riemannianCurveUnitTangent g γ) φ t
    (hgd _) hrep (hpd _)
  unfold riemannianCurveCurvature
  rw [riemannianCurveSpeed_reparam g (hgd _) (hpd _), abs_of_pos hpos]
  erw [hcov, hcomp]
  rw [smul_smul]
  congr 1
  field_simp

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurveReparametrization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DiskTraceCurvature.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
theorem deriv_trace_pos_of_coefficient_pos
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {γ : ℝ → M} {φ : ℝ → ℝ} {θ : ℝ}
    (hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (circleMap 0 1 θ))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (φ θ))
    (hφ : DifferentiableAt ℝ φ θ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ)
    (hconf : DiskMapConformalAt g U (circleMap 0 1 θ))
    (ha : 0 < diskMapConformalCoefficient g U (circleMap 0 1 θ)) :
    0 < deriv φ θ := by
  have hspeed : 0 < riemannianCurveSpeed g (U ∘ circleMap 0 1) θ := by
    rw [riemannianCurveSpeed_diskMapBoundary g hU hconf]
    exact Real.sqrt_pos.mpr ha
  by_contra hn
  have hz : deriv φ θ = 0 := le_antisymm (le_of_not_gt hn) hm.deriv_nonneg
  rw [htrace, riemannianCurveSpeed_reparam g hγ hφ, hz, abs_zero, zero_mul] at hspeed
  exact lt_irrefl 0 hspeed




theorem diskMapTraceCurvature_density
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ q ∈ Metric.closedBall 0 1, DiskMapConformalAt g U q)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hm : Monotone φ)
    (htrace : U ∘ circleMap 0 1 = γ ∘ φ)
    (θ : ℝ) (ha : 0 < diskMapConformalCoefficient g U (circleMap 0 1 θ)) :
    let z := circleMap 0 1 θ
    g.inner (U z) (riemannianCurveCurvature g γ (φ θ) : E) (diskMapInwardConormal g U z) *
      Real.sqrt (diskMapConformalCoefficient g U z) =
        1 + fderiv ℝ (diskMapConformalCoefficient g U) z z /
          (2 * diskMapConformalCoefficient g U z) := by
  have hz : circleMap 0 1 θ ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right]
  have hpos := deriv_trace_pos_of_coefficient_pos g
    (((hU _ (hDs hz)).contMDiffAt (hs.mem_nhds (hDs hz))).mdifferentiableAt (by simp))
    (hγ.mdifferentiable (by simp) _) (hφ.differentiable (by simp) _) hm htrace (hconf _ hz) ha
  have hcurv : (riemannianCurveCurvature g (U ∘ circleMap 0 1) θ : E) =
      riemannianCurveCurvature g γ (φ θ) := by
    rw [htrace]
    exact riemannianCurveCurvature_reparam_pos g hγ hi hφ hpos
  change g.inner _ _ _ * _ = _
  rw [← hcurv]
  exact diskMapBoundaryCurvature_density g hs hU hDs hconf θ ha

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DiskTraceCurvature.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DiskTraceDensity.lean ======
section




noncomputable section

open Set Function Bundle Manifold DifferentialGeometry MeasureTheory
open scoped Topology ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]




def diskMapTraceBoundaryDensity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (γ : ℝ → M) (φ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  let z := circleMap 0 1 θ
  g.inner (U z) (riemannianCurveCurvature g γ (φ θ) : E) (diskMapInwardConormal g U z) *
    Real.sqrt (diskMapConformalCoefficient g U z)



theorem diskMapTraceBoundaryDensity_eq_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M) (γ : ℝ → M) (φ : ℝ → ℝ)
    {θ : ℝ} (hz : diskMapConformalCoefficient g U (circleMap 0 1 θ) = 0) :
    diskMapTraceBoundaryDensity g U γ φ θ = 0 := by
  simp [diskMapTraceBoundaryDensity, hz]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem contDiff_diskMapTraceBoundaryDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ q ∈ Metric.closedBall 0 1, DiskMapConformalAt g U q)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (htrace : U ∘ circleMap 0 1 = γ ∘ φ) :
    ContDiff ℝ ∞ (diskMapTraceBoundaryDensity g U γ φ) := by
  let c := circleMap 0 1
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ c := (contDiff_circleMap 0 1).contMDiff
  have hz (θ : ℝ) : c θ ∈ Metric.closedBall (0 : ℂ) 1 := by
    simp [c, Metric.mem_closedBall, dist_zero_right]
  have hbase := contMDiff_diskMapBoundary hs hU hDs
  have hH : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun θ => TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) (U (c θ))
        (riemannianCurveCurvature g γ (φ θ) : E)) := by
    convert (contMDiff_riemannianCurveCurvature g hγ hi).comp hφ.contMDiff using 1
    funext θ
    congr 1
    exact congrFun htrace θ
  have hR : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun θ => TotalSpace.mk' E (U (c θ)) (diskMapPartial (E := E) U (c θ) (c θ))) := by
    apply contMDiffOn_univ.mp
    exact (contMDiffOn_source_tangentMap hs hU (by simp)).comp
      (hc.prodMk hc).contMDiffOn (fun θ _ => ⟨hDs (hz θ), mem_univ _⟩)
  have hpair : ContDiff ℝ ∞ (fun θ => g.inner (U (c θ))
      (riemannianCurveCurvature g γ (φ θ) : E) (diskMapPartial U (c θ) (c θ))) := by
    apply contDiff_iff_contDiffAt.mpr
    intro θ
    have hp : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞
        (fun r => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (U (c r))
          (g.inner (U (c r)) (riemannianCurveCurvature g γ (φ r) : E)
            (diskMapPartial U (c r) (c r)))) θ := by
      apply ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E)
      · exact g.contMDiff.contMDiffAt.comp θ hbase.contMDiffAt
      · exact hH.contMDiffAt
      · exact hR.contMDiffAt
    exact (contMDiffAt_totalSpace.mp hp).2.contDiffAt
  convert hpair.neg using 1
  funext θ
  exact (hconf _ (hz θ)).inwardConormal_flux _



theorem intervalIntegrable_diskMapTraceBoundaryDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : ℂ → M} {s : Set ℂ}
    (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U s)
    (hDs : Metric.closedBall 0 1 ⊆ s)
    (hconf : ∀ q ∈ Metric.closedBall 0 1, DiskMapConformalAt g U q)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (htrace : U ∘ circleMap 0 1 = γ ∘ φ) (a b : ℝ) :
    IntervalIntegrable (diskMapTraceBoundaryDensity g U γ φ) volume a b :=
  (contDiff_diskMapTraceBoundaryDensity g hs hU hDs hconf hγ hi hφ htrace).continuous.intervalIntegrable a b

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DiskTraceDensity.lean ======
