import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskSecondAreaModel
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.NormalAreaDensity

open Set Filter Bundle CovariantDerivative MeasureTheory
open scoped Topology Manifold ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)

/-- The second area variation equals the first length variation for a unit
outward normal family with geodesic acceleration. -/
theorem hasDerivAt_deriv_diskArea_normal
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        ((RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)).inner x)))
    (hdim : Module.finrank ℝ E = 2)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (hφ : IsEmbeddedDisk I φ) (hD : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ φ.source)
    {X Y : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hXN : ∀ θ : ℝ, diskGram (I := I) RiemannianBundle.g φ (Real.cos θ, Real.sin θ)
      (X (Real.cos θ, Real.sin θ)) (X (Real.cos θ, Real.sin θ)) = 1)
    (hXT : ∀ θ : ℝ, diskGram (I := I) RiemannianBundle.g φ (Real.cos θ, Real.sin θ)
      (X (Real.cos θ, Real.sin θ)) (-Real.sin θ, Real.cos θ) = 0)
    (hflux : ∀ θ : ℝ, partialChartAreaDensity φ (Real.cos θ, Real.sin θ) *
      planeDet (X (Real.cos θ, Real.sin θ)) (-Real.sin θ, Real.cos θ) =
      Real.sqrt (diskGram (I := I) RiemannianBundle.g φ (Real.cos θ, Real.sin θ)
        (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ)))
    (hacc : ∀ θ : ℝ, Y (Real.cos θ, Real.sin θ) =
      partialChartNormalAcceleration φ cov X (Real.cos θ, Real.sin θ)) :
    HasDerivAt (deriv (fun r => diskArea (I := I) RiemannianBundle.g (fun _ => 0)
      (φ ∘ quadraticPerturbation X Y r)))
      (deriv (fun r => diskLength (I := I) RiemannianBundle.g (fun _ => 0)
        (φ ∘ quadraticPerturbation X Y r)) 0) 0 := by
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => (0 : ℝ)) := contMDiff_const
  have hA := hasDerivAt_deriv_diskArea_quadratic_boundary (I := I)
    RiemannianBundle.g hg hdim hφ hu hX hY
  simp only [mul_zero, Real.exp_zero, one_mul, ← partialChartAreaDensity_eq] at hA
  have hL := hasDerivAt_diskLength_quadraticPerturbation (I := I)
    RiemannianBundle.g hg hφ hu hX hY
  apply hA.congr_deriv
  rw [hL.deriv]
  apply intervalIntegral.integral_congr
  intro θ _
  exact secondAreaBoundaryDensity_eq_lengthDensity φ cov hmet hφ θ
    (hD (Real.cos_sq_add_sin_sq θ).le) (hXN θ) (hXT θ) (hflux θ) (hacc θ)

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
