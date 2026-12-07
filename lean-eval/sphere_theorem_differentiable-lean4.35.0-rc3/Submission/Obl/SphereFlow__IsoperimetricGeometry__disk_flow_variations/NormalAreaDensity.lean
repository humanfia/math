import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.NormalAreaAlgebra
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.MetricAreaDensity
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SecondAreaTransport
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskLengthVariation
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.GeodesicAcceleration

open Set Filter Bundle CovariantDerivative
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

variable (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The second area boundary density of a unit normal geodesic jet is the
first length density. -/
theorem secondAreaBoundaryDensity_eq_lengthDensity
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (hφ : IsEmbeddedDisk I φ) {X Y : ℝ × ℝ → ℝ × ℝ}
    (θ : ℝ) (hp : (Real.cos θ, Real.sin θ) ∈ φ.source)
    (hXN : diskGram (I := I) RiemannianBundle.g φ (Real.cos θ, Real.sin θ)
      (X (Real.cos θ, Real.sin θ)) (X (Real.cos θ, Real.sin θ)) = 1)
    (hXT : diskGram (I := I) RiemannianBundle.g φ (Real.cos θ, Real.sin θ)
      (X (Real.cos θ, Real.sin θ)) (-Real.sin θ, Real.cos θ) = 0)
    (hflux : partialChartAreaDensity φ (Real.cos θ, Real.sin θ) *
      planeDet (X (Real.cos θ, Real.sin θ)) (-Real.sin θ, Real.cos θ) =
      Real.sqrt (diskGram (I := I) RiemannianBundle.g φ (Real.cos θ, Real.sin θ)
        (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ)))
    (hacc : Y (Real.cos θ, Real.sin θ) =
      partialChartNormalAcceleration φ cov X (Real.cos θ, Real.sin θ)) :
    secondAreaBoundaryDensity (partialChartAreaDensity φ) X Y θ =
      quadraticLengthDerivativeDensity (I := I) RiemannianBundle.g (fun _ => 0) φ X θ := by
  simp only [secondAreaBoundaryDensity, quadraticLengthDerivativeDensity,
    Function.comp_def, fderiv_const_apply, zero_apply, Real.exp_zero,
    mul_zero, zero_mul, zero_add, one_mul]
  rw [fderiv_partialChartAreaDensity φ cov hmet hp, hacc]
  simp only [partialChartNormalAcceleration]
  rw [partialChartChristoffel_compatible φ cov hmet hp]
  exact normal_area_boundary_algebra
    (diskMetricForm (I := I) RiemannianBundle.g φ (Real.cos θ, Real.sin θ))
    (fun a b => planarMetricForm_symm _ _ _ a b)
    (partialChartChristoffel φ cov (Real.cos θ, Real.sin θ))
    (X (Real.cos θ, Real.sin θ)) (-Real.sin θ, Real.cos θ)
    (fderiv ℝ X (Real.cos θ, Real.sin θ) (-Real.sin θ, Real.cos θ))
    (partialChartAreaDensity φ (Real.cos θ, Real.sin θ))
    (by rw [diskMetricForm_apply]; exact Real.sqrt_pos.mp (disk_boundary_density_pos RiemannianBundle.g hφ θ))
    (by rw [diskMetricForm_apply]; exact hXN)
    (by rw [diskMetricForm_apply]; exact hXT)
    (by rw [diskMetricForm_apply]; exact hflux)

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
