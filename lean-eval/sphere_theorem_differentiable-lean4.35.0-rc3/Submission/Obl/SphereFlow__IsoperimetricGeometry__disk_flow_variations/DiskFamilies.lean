import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskExtension
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskPerturbation
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskAreaVariation

open Set Filter
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A locally admissible map family can be extended to an everywhere admissible
disk family. Its value at zero can be replaced by any representative with the
same germs on the disk, without changing the area or length germs. -/
theorem exists_embeddedDisk_family_of_eventually
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (F : EmbeddedDisk I M) {P : ℝ → ℝ × ℝ → M}
    (hP : ∀ᶠ r in 𝓝 (0 : ℝ), IsEmbeddedDisk I (P r))
    (hP0 : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 → P 0 =ᶠ[𝓝 p] F.val) :
    ∃ Γ : ℝ → EmbeddedDisk I M, Γ 0 = F ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ u : M → ℝ,
        diskArea g u (Γ r) = diskArea g u (P r) ∧
          diskLength g u (Γ r) = diskLength g u (P r) := by
  classical
  let Γ : ℝ → EmbeddedDisk I M := fun r =>
    if hr : r = 0 then F else if h : IsEmbeddedDisk I (P r) then ⟨P r, h⟩ else F
  refine ⟨Γ, by simp [Γ], ?_⟩
  filter_upwards [hP] with r hr
  intro u
  by_cases hzero : r = 0
  · subst r
    simpa [Γ] using And.intro (diskArea_congr_germs g u hP0).symm
      (diskLength_congr_germs g u hP0).symm
  · simp [Γ, hzero, hr]

variable [FiniteDimensional ℝ E] [CompleteSpace E] [T2Space M] [IsManifold I ∞ M]

/-- Every admissible disk admits a family of admissible disks through itself
whose area increases to first order by its boundary length. -/
theorem exists_embeddedDisk_normal_area_variation
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (hdim : Module.finrank ℝ E = 2) (F : EmbeddedDisk I M)
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u) :
    ∃ Γ : ℝ → EmbeddedDisk I M, Γ 0 = F ∧
      HasDerivAt (fun r => diskArea g u (Γ r)) (diskLength g u F) 0 := by
  obtain ⟨G, hG, hGD, hGF⟩ := (IsEmbeddedDisk.exists_smooth_representative (hF := F.property))
  obtain ⟨X, hX, hN⟩ := exists_conformal_disk_normal_field g hg hdim hGD hu
  have hY : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) := contDiff_const
  have hP := (IsEmbeddedDisk.quadraticPerturbation_eventually (hF := hGD)) g hg hdim hG hX hY
  have hP0 : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 →
      (G ∘ quadraticPerturbation X (fun _ => 0) 0) =ᶠ[𝓝 p] F.val := by
    intro p hp
    filter_upwards [hGF p hp] with q hq
    simpa [Function.comp_def, quadraticPerturbation] using hq
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_embeddedDisk_family_of_eventually g F hP hP0
  refine ⟨Γ, hΓ0, ?_⟩
  have hd := hasDerivAt_diskArea_normal g hg hdim hGD hu hX hY
    (fun p hp => (hN p hp).2.2)
  have he : (fun r => diskArea g u (Γ r)) =ᶠ[𝓝 (0 : ℝ)]
      (fun r => diskArea g u (G ∘ quadraticPerturbation X (fun _ => 0) r)) :=
    hΓ.mono (fun r hr => (hr u).1)
  rw [diskLength_congr_germs g u hGF] at hd
  exact hd.congr_of_eventuallyEq he

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
