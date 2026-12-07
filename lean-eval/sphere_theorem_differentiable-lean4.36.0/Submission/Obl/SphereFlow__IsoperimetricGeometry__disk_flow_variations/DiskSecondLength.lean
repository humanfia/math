import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.ChartCurvature
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.GeodesicAcceleration
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.QuadraticLengthSecond
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.UnitNormalDerivative
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.BoundarySecondDerivatives
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskLengthModel

open Set Filter Bundle CovariantDerivative MeasureTheory
open scoped Topology Manifold ContDiff

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram SurfaceFrame)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]
  (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)

/-- The second variation of the exact frozen boundary length under the normal
quadratic family with geodesic acceleration. -/
theorem hasDerivAt_deriv_diskLength_normal
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        ((RiemannianBundle.g : RiemannianMetric (TangentSpace I : M → Type _)).inner x)))
    (hdim : Module.finrank ℝ E = 2) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (hφ : IsEmbeddedDisk I φ) (hD : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ φ.source)
    (s : SurfaceFrame (I := I) φ.target)
    {X Y : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hXN : ∀ θ : ℝ, diskGram (I := I) RiemannianBundle.g φ (Real.cos θ, Real.sin θ)
      (X (Real.cos θ, Real.sin θ)) (X (Real.cos θ, Real.sin θ)) = 1)
    (hXT : ∀ θ : ℝ, diskGram (I := I) RiemannianBundle.g φ (Real.cos θ, Real.sin θ)
      (X (Real.cos θ, Real.sin θ)) (-Real.sin θ, Real.cos θ) = 0)
    (hacc : ∀ θ : ℝ, Y =ᶠ[𝓝 (Real.cos θ, Real.sin θ)] partialChartNormalAcceleration φ cov X) :
    HasDerivAt (deriv (fun r => diskLength (I := I) RiemannianBundle.g (fun _ => 0)
      (φ ∘ quadraticPerturbation X Y r)))
      (-(∫ θ in (0 : ℝ)..(2 * Real.pi), SurfaceFrame.gaussianCurvature cov s (φ (Real.cos θ, Real.sin θ)) *
        Real.sqrt (diskGram (I := I) RiemannianBundle.g φ (Real.cos θ, Real.sin θ)
          (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ)))) 0 := by
  let G := diskMetricForm (I := I) RiemannianBundle.g φ
  let C := partialChartChristoffel φ cov
  let c : ℝ → ℝ × ℝ := fun θ => (Real.cos θ, Real.sin θ)
  let T : ℝ → ℝ × ℝ := fun θ => (-Real.sin θ, Real.cos θ)
  have hcφ (θ : ℝ) : c θ ∈ φ.source := hD (Real.cos_sq_add_sin_sq θ).le
  have hGsym (p : ℝ × ℝ) (a b : ℝ × ℝ) : G p a b = G p b a :=
    planarMetricForm_symm _ _ _ a b
  have hcurve (θ : ℝ) : HasDerivAt c (T θ) θ :=
    (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)
  have hunit (θ : ℝ) : G (c θ) (X (c θ)) (X (c θ)) = 1 := by
    rw [diskMetricForm_apply]
    exact hXN θ
  have hperp (θ : ℝ) : G (c θ) (T θ) (X (c θ)) = 0 := by
    rw [hGsym, diskMetricForm_apply]
    exact hXT θ
  have hnormal (θ : ℝ) :
      G (c θ) (fderiv ℝ X (c θ) (T θ) + C (c θ) (T θ) (X (c θ))) (X (c θ)) = 0 := by
    exact unit_normal_covariant_derivative_orthogonal
      (((contDiffOn_partialChartMetricForm φ).contDiffAt
        (φ.open_source.mem_nhds (hcφ θ))).differentiableAt (by simp))
      (hX.differentiable (by simp)).differentiableAt
      (partialChartChristoffel_compatible φ cov hmet (hcφ θ)) (hGsym (c θ))
      (hcurve θ) (Filter.Eventually.of_forall hunit)
  have hpoint (θ : ℝ) :
      HasDerivAt (deriv (fun r => quadraticBoundaryDensity (I := I) RiemannianBundle.g
        (fun _ => 0) φ X Y (r, θ)))
      (-SurfaceFrame.gaussianCurvature cov s (φ (c θ)) * Real.sqrt (G (c θ) (T θ) (T θ))) 0 := by
    simp only [quadraticBoundaryDensity, Real.exp_zero, one_mul]
    apply hasDerivAt_deriv_quadratic_length_density φ.open_source
      (contDiffOn_partialChartMetricForm φ) (contDiffOn_partialChartChristoffel φ cov)
      (fun p _ => hGsym p) (fun p hp => partialChartChristoffel_compatible φ cov hmet hp)
      hX hY (hcφ θ) (T θ) (SurfaceFrame.gaussianCurvature cov s (φ (c θ)))
      (partialChartChristoffel_symm φ cov htor (hcφ θ))
      (fderiv_partialChartChristoffel_symm φ cov htor (hcφ θ))
    · exact (hacc θ).self_of_nhds
    · rw [(hacc θ).fderiv_eq]
      exact fderiv_partialChartNormalAcceleration φ cov htor hX (hcφ θ) (T θ)
    · rw [diskMetricForm_apply]
      exact Real.sqrt_pos.mp (disk_boundary_density_pos RiemannianBundle.g hφ θ)
    · exact hunit θ
    · exact hperp θ
    · exact hnormal θ
    · have hr := partialChartChristoffel_curvature_pairing φ cov hdim htor hmet s
        (hcφ θ) (T θ) (X (c θ)) (X (c θ)) (T θ)
      change G (c θ) (Variation.curvature C (c θ) (T θ) (X (c θ)) (X (c θ))) (T θ) =
        SurfaceFrame.gaussianCurvature cov s (φ (c θ)) *
          (G (c θ) (X (c θ)) (X (c θ)) * G (c θ) (T θ) (T θ) -
            G (c θ) (T θ) (X (c θ)) * G (c θ) (X (c θ)) (T θ)) at hr
      simpa only [hunit θ, hperp θ, one_mul, zero_mul, sub_zero] using hr
  obtain ⟨U, hU, hKU, hf, he⟩ := exists_quadraticBoundaryDensity_neighborhood
    (I := I) RiemannianBundle.g hg hφ (contMDiff_const (c := (0 : ℝ))) hX hY
  have hi := hasDerivAt_deriv_intervalIntegral_of_joint_neighborhood
    (show (0 : ℝ) ≤ 2 * Real.pi by positivity) hU hf hKU (fun θ _ => hpoint θ)
  have he' : (fun r => diskLength (I := I) RiemannianBundle.g (fun _ => 0)
      (φ ∘ quadraticPerturbation X Y r)) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        quadraticBoundaryDensity (I := I) RiemannianBundle.g (fun _ => 0) φ X Y (r, θ)) := he
  have hi' := hi.congr_of_eventuallyEq he'.deriv
  convert hi' using 1
  simp only [G, c, T, diskMetricForm_apply, neg_mul, intervalIntegral.integral_neg]

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
