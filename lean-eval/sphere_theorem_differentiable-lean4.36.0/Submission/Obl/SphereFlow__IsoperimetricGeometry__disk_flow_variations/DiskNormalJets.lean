import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskSecondArea
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskSecondLength
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskNormalLength
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.CurvatureIdentification
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskFamilies
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskChart
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskAreaSmooth
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskLengthSmooth

open Set Filter Bundle MeasureTheory CovariantDerivative LeanEval.Geometry.SphereTheorem
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [ModelWithCorners.Boundaryless I]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

set_option maxHeartbeats 20000000 in
/-- Every embedded disk has an admissible variation with smooth area and length,
the complete first and second normal-variation formulas. -/
theorem exists_embeddedDisk_normal_variation
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((RiemannianBundle.g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)).inner x)))
    (hdim : Module.finrank ℝ E = 2) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (K : M → ℝ)
    (hK : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
        inner ℝ (X x) (Y x) = 0 → inner ℝ (curv cov X Y Y x) (X x) = K x)
    (F : EmbeddedDisk I M) :
    ∃ Γ : ℝ → EmbeddedDisk I M, Γ 0 = F ∧
      ContDiffAt ℝ ∞ (fun r => diskArea (I := I) RiemannianBundle.g (fun _ : M => 0) (Γ r).val) 0 ∧
      ContDiffAt ℝ ∞ (fun r => diskLength (I := I) RiemannianBundle.g (fun _ : M => 0) (Γ r).val) 0 ∧
      HasDerivAt (fun r => diskArea (I := I) RiemannianBundle.g (fun _ : M => 0) (Γ r).val)
        (diskLength (I := I) RiemannianBundle.g (fun _ : M => 0) F.val) 0 ∧
      HasDerivAt (fun r => diskLength (I := I) RiemannianBundle.g (fun _ : M => 0) (Γ r).val)
        (2 * Real.pi - ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
          K (F.val p) * Real.sqrt
            (diskGram (I := I) RiemannianBundle.g F.val p (1, 0) (1, 0) *
              diskGram (I := I) RiemannianBundle.g F.val p (0, 1) (0, 1) -
              diskGram (I := I) RiemannianBundle.g F.val p (1, 0) (0, 1) ^ 2)) 0 ∧
      HasDerivAt (deriv (fun r => diskArea (I := I) RiemannianBundle.g
        (fun _ : M => 0) (Γ r).val))
        (2 * Real.pi - ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
          K (F.val p) * Real.sqrt
            (diskGram (I := I) RiemannianBundle.g F.val p (1, 0) (1, 0) *
              diskGram (I := I) RiemannianBundle.g F.val p (0, 1) (0, 1) -
              diskGram (I := I) RiemannianBundle.g F.val p (1, 0) (0, 1) ^ 2)) 0 ∧
      HasDerivAt (deriv (fun r => diskLength (I := I) RiemannianBundle.g
        (fun _ : M => 0) (Γ r).val))
        (-(∫ θ in (0 : ℝ)..(2 * Real.pi), K (F.val (Real.cos θ, Real.sin θ)) *
          Real.sqrt (diskGram (I := I) RiemannianBundle.g F.val (Real.cos θ, Real.sin θ)
            (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ)))) 0 := by
  let g : Bundle.RiemannianMetric (TangentSpace I : M → Type _) := RiemannianBundle.g
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => (0 : ℝ)) := contMDiff_const
  obtain ⟨G, hG, hGD, hGF⟩ := (IsEmbeddedDisk.exists_smooth_representative (hF := F.property))
  obtain ⟨φ, hφ, hD, _⟩ := exists_disk_partialDiffeomorph hdim hGD
  have hφD : IsEmbeddedDisk I φ := by rw [hφ]; exact hGD
  obtain ⟨s, hs⟩ := exists_partialChart_surfaceFrame φ
  obtain ⟨X, hX, hN⟩ := exists_disk_normal_field g hg hdim hGD
  obtain ⟨Y, hY, hacc⟩ := exists_partialChart_geodesic_acceleration φ cov hX
    isCompact_diskDomain.isClosed hD
  have hA := hasDerivAt_diskArea_normal g hg hdim hGD hu hX hY
    (fun p hp => by simpa only [mul_zero, Real.exp_zero, one_mul] using (hN p hp).2.2)
  have hL := hs.hasDerivAt_diskLength_normal cov hg hdim htor hmet hD hφD hX hY
    (fun p hp => by simpa only [hφ] using And.intro (hN p hp).1 (hN p hp).2.2)
  have hA₂ := hasDerivAt_deriv_diskArea_normal cov φ hg hdim hmet hφD hD hX hY
    (fun θ => by simpa only [hφ] using (hN _ (Real.cos_sq_add_sin_sq θ)).2.1)
    (fun θ => by simpa only [hφ] using (hN _ (Real.cos_sq_add_sin_sq θ)).1)
    (fun θ => by
      simpa only [partialChartAreaDensity_eq, hφ, planeDet, sub_neg_eq_add, mul_neg]
        using (hN _ (Real.cos_sq_add_sin_sq θ)).2.2)
    (fun θ => (hacc _ (Real.cos_sq_add_sin_sq θ).le).self_of_nhds)
  have hL₂ := hasDerivAt_deriv_diskLength_normal cov φ hg hdim htor hmet hφD hD s hX hY
    (fun θ => by simpa only [hφ] using (hN _ (Real.cos_sq_add_sin_sq θ)).2.1)
    (fun θ => by simpa only [hφ] using (hN _ (Real.cos_sq_add_sin_sq θ)).1)
    (fun θ => hacc _ (Real.cos_sq_add_sin_sq θ).le)
  have hKb : (∫ θ in (0 : ℝ)..(2 * Real.pi), SurfaceFrame.gaussianCurvature cov s (φ (Real.cos θ, Real.sin θ)) *
        Real.sqrt (diskGram (I := I) RiemannianBundle.g φ (Real.cos θ, Real.sin θ)
          (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), K (F.val (Real.cos θ, Real.sin θ)) *
        Real.sqrt (diskGram g F.val (Real.cos θ, Real.sin θ)
          (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ)) := by
    apply intervalIntegral.integral_congr
    intro θ _
    have hp : (Real.cos θ, Real.sin θ) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1} :=
      (Real.cos_sq_add_sin_sq θ).le
    dsimp only
    rw [SurfaceFrame.gaussianCurvature_eq_of_global_frames cov (s := s) hK φ.open_target (φ.map_source (hD hp))]
    rw [hφ, (hGF _ hp).self_of_nhds, diskGram_congr_germ g (hGF _ hp)]
  rw [hKb, hφ] at hL₂
  have hKint : (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
        SurfaceFrame.gaussianCurvature cov s (φ p) *
          Real.sqrt (diskGram (I := I) RiemannianBundle.g φ p (1, 0) (1, 0) *
            diskGram (I := I) RiemannianBundle.g φ p (0, 1) (0, 1) -
            diskGram (I := I) RiemannianBundle.g φ p (1, 0) (0, 1) ^ 2)) =
      ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1}, K (F.val p) *
        Real.sqrt (diskGram g F.val p (1, 0) (1, 0) * diskGram g F.val p (0, 1) (0, 1) -
          diskGram g F.val p (1, 0) (0, 1) ^ 2) := by
    apply setIntegral_congr_fun isCompact_diskDomain.measurableSet
    intro p hp
    dsimp only
    rw [SurfaceFrame.gaussianCurvature_eq_of_global_frames cov (s := s) hK φ.open_target (φ.map_source (hD hp))]
    rw [hφ]
    rw [(hGF p hp).self_of_nhds, diskGram_congr_germ g (hGF p hp),
      diskGram_congr_germ g (hGF p hp), diskGram_congr_germ g (hGF p hp)]
  rw [hKint, hφ] at hL
  rw [hφ, hL.deriv] at hA₂
  rw [diskLength_congr_germs g (fun _ : M => 0) hGF] at hA
  have hP := (IsEmbeddedDisk.quadraticPerturbation_eventually (hF := hGD)) g hg hdim hG hX hY
  have hP0 : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 →
      (G ∘ quadraticPerturbation X Y 0) =ᶠ[𝓝 p] F.val := by
    intro p hp
    filter_upwards [hGF p hp] with q hq
    simpa [Function.comp_def, quadraticPerturbation] using hq
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_embeddedDisk_family_of_eventually g F hP hP0
  have heA : (fun r => diskArea g (fun _ : M => 0) (Γ r).val) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => diskArea g (fun _ : M => 0) (G ∘ quadraticPerturbation X Y r)) :=
    hΓ.mono (fun _ hr => (hr (fun _ : M => 0)).1)
  have heL : (fun r => diskLength g (fun _ : M => 0) (Γ r).val) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => diskLength g (fun _ : M => 0) (G ∘ quadraticPerturbation X Y r)) :=
    hΓ.mono (fun _ hr => (hr (fun _ : M => 0)).2)
  exact ⟨Γ, hΓ0,
    (contDiffAt_diskArea_quadraticPerturbation g hg hdim hGD hu hX hY).congr_of_eventuallyEq heA,
    (contDiffAt_diskLength_quadraticPerturbation g hg hGD hu hX hY).congr_of_eventuallyEq heL,
    hA.congr_of_eventuallyEq heA, hL.congr_of_eventuallyEq heL,
    hA₂.congr_of_eventuallyEq heA.deriv, hL₂.congr_of_eventuallyEq heL.deriv⟩

theorem exists_embeddedDisk_second_length_variation
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((RiemannianBundle.g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)).inner x)))
    (hdim : Module.finrank ℝ E = 2) (htor : cov.torsion = 0)
    (hmet : LeanEval.Geometry.SphereTheorem.IsMetricCompatible cov)
    (K : M → ℝ)
    (hK : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, inner ℝ (X x) (X x) = 1 → inner ℝ (Y x) (Y x) = 1 →
        inner ℝ (X x) (Y x) = 0 → inner ℝ (curv cov X Y Y x) (X x) = K x)
    (F : EmbeddedDisk I M) :
    ∃ Γ : ℝ → EmbeddedDisk I M, Γ 0 = F ∧
      ContDiffAt ℝ ∞ (fun r => diskArea (I := I) RiemannianBundle.g (fun _ : M => 0) (Γ r).val) 0 ∧
      ContDiffAt ℝ ∞ (fun r => diskLength (I := I) RiemannianBundle.g (fun _ : M => 0) (Γ r).val) 0 ∧
      HasDerivAt (fun r => diskArea (I := I) RiemannianBundle.g (fun _ : M => 0) (Γ r).val)
        (diskLength (I := I) RiemannianBundle.g (fun _ : M => 0) F.val) 0 ∧
      HasDerivAt (fun r => diskLength (I := I) RiemannianBundle.g (fun _ : M => 0) (Γ r).val)
        (2 * Real.pi - ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
          K (F.val p) * Real.sqrt
            (diskGram (I := I) RiemannianBundle.g F.val p (1, 0) (1, 0) *
              diskGram (I := I) RiemannianBundle.g F.val p (0, 1) (0, 1) -
              diskGram (I := I) RiemannianBundle.g F.val p (1, 0) (0, 1) ^ 2)) 0 ∧
      HasDerivAt (deriv (fun r => diskLength (I := I) RiemannianBundle.g
        (fun _ : M => 0) (Γ r).val))
        (-(∫ θ in (0 : ℝ)..(2 * Real.pi), K (F.val (Real.cos θ, Real.sin θ)) *
          Real.sqrt (diskGram (I := I) RiemannianBundle.g F.val (Real.cos θ, Real.sin θ)
            (-Real.sin θ, Real.cos θ) (-Real.sin θ, Real.cos θ)))) 0 := by
  obtain ⟨Γ, hΓ, hA, hL, hA₁, hL₁, _, hL₂⟩ :=
    exists_embeddedDisk_normal_variation cov hg hdim htor hmet K hK F
  exact ⟨Γ, hΓ, hA, hL, hA₁, hL₁, hL₂⟩

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
