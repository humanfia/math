import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.NormalLengthFrame
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskGaussBonnet

open Set Filter Bundle MeasureTheory CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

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
  {φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞}
  {s : SurfaceFrame (I := I) φ.target}

/-- Exact first boundary-length variation in the unit outward normal direction,
with Gauss--Bonnet identifying its value. -/
theorem IsSymmetricChartFrame.hasDerivAt_diskLength_normal (hs : IsSymmetricChartFrame φ s)
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((RiemannianBundle.g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)).inner x)))
    (hdim : Module.finrank ℝ E = 2) (htor : cov.torsion = 0) (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (hD : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆ φ.source)
    (hF : IsEmbeddedDisk I φ)
    {X Y : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hN : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 = 1 →
      diskGram (I := I) RiemannianBundle.g φ p (X p) (-p.2, p.1) = 0 ∧
      Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (1, 0) (1, 0) *
        diskGram (I := I) RiemannianBundle.g φ p (0, 1) (0, 1) -
        diskGram (I := I) RiemannianBundle.g φ p (1, 0) (0, 1) ^ 2) *
        ((X p).1 * p.1 + (X p).2 * p.2) =
        Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (-p.2, p.1) (-p.2, p.1))) :
    HasDerivAt (fun r => diskLength (I := I) RiemannianBundle.g (fun _ => 0)
      (φ ∘ quadraticPerturbation X Y r))
      (2 * Real.pi - ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
        SurfaceFrame.gaussianCurvature cov s (φ p) *
          Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (1, 0) (1, 0) *
            diskGram (I := I) RiemannianBundle.g φ p (0, 1) (0, 1) -
            diskGram (I := I) RiemannianBundle.g φ p (1, 0) (0, 1) ^ 2)) 0 := by
  have hraw := hasDerivAt_diskLength_quadraticPerturbation (I := I) RiemannianBundle.g hg hF
    (show ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => (0 : ℝ)) from contMDiff_const) hX hY
  have hGN (θ : ℝ) := hs.normal_length_density cov hdim htor hmet hD hX
    (fun t => ⟨(hN _ (Real.cos_sq_add_sin_sq t)).1,
      disk_boundary_density_pos RiemannianBundle.g hF t,
      (hN _ (Real.cos_sq_add_sin_sq t)).2⟩) θ
  have hGB := hs.gaussBonnet cov htor hmet hdim hD
  dsimp only at hGB
  have he : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      quadraticLengthDerivativeDensity (I := I) RiemannianBundle.g (fun _ => 0) φ X θ) =
      2 * Real.pi - ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
        SurfaceFrame.gaussianCurvature cov s (φ p) *
          Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (1, 0) (1, 0) *
            diskGram (I := I) RiemannianBundle.g φ p (0, 1) (0, 1) -
            diskGram (I := I) RiemannianBundle.g φ p (1, 0) (0, 1) ^ 2) := by
    rw [intervalIntegral.integral_congr (fun θ _ => hGN θ)]
    linarith only [hGB]
  exact he ▸ hraw

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
