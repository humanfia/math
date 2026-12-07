import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.PlanarMetricForm
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskAreaVariation
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.BoundaryDerivatives

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

noncomputable def quadraticBoundaryDensity
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (u : M → ℝ) (F : ℝ × ℝ → M) (X Y : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  let p := (Real.cos z.2, Real.sin z.2)
  let T := (-Real.sin z.2, Real.cos z.2)
  let q := quadraticPerturbation X Y z.1 p
  let v := fderiv ℝ (quadraticPerturbation X Y z.1) p T
  Real.exp (u (F q)) * Real.sqrt (diskMetricForm g F q v v)

variable [IsManifold I ∞ M]

theorem exists_quadraticBoundaryDensity_neighborhood
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u)
    {X Y : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ ({0} : Set ℝ) ×ˢ Icc 0 (2 * Real.pi) ⊆ U ∧
      ContDiffOn ℝ ∞ (quadraticBoundaryDensity g u F X Y) U ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), diskLength g u (F ∘ quadraticPerturbation X Y r) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), quadraticBoundaryDensity g u F X Y (r, θ) := by
  let c : ℝ → ℝ × ℝ := fun θ => (Real.cos θ, Real.sin θ)
  let T : ℝ → ℝ × ℝ := fun θ => (-Real.sin θ, Real.cos θ)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun z => quadraticPerturbation X Y z.1 (c z.2)
  let v : ℝ × ℝ → ℝ × ℝ := fun z =>
    fderiv ℝ (quadraticPerturbation X Y z.1) (c z.2) (T z.2)
  have hc : ContDiff ℝ ∞ c := by dsimp [c]; fun_prop
  have hT : ContDiff ℝ ∞ T := by dsimp [T]; fun_prop
  have hΦ : ContDiff ℝ ∞ Φ := by dsimp [Φ, quadraticPerturbation]; fun_prop
  have hDX : ContDiff ℝ ∞ (fderiv ℝ X) := hX.fderiv_right (by simp)
  have hDY : ContDiff ℝ ∞ (fderiv ℝ Y) := hY.fderiv_right (by simp)
  have hL : ContDiff ℝ ∞ (fun z : ℝ × ℝ => ContinuousLinearMap.id ℝ (ℝ × ℝ) +
      z.1 • fderiv ℝ X (c z.2) + (z.1 ^ 2 / 2) • fderiv ℝ Y (c z.2)) := by fun_prop
  have hv : ContDiff ℝ ∞ v := by
    convert hL.clm_apply (hT.comp contDiff_snd) using 1
    funext z
    dsimp only [v, Function.comp_apply]
    rw [fderiv_quadraticPerturbation (hX.differentiable (by simp)).differentiableAt
      (hY.differentiable (by simp)).differentiableAt]
  let σ : ℝ × ℝ → ℝ := fun z => diskMetricForm g F (Φ z) (v z) (v z)
  let W : Set (ℝ × ℝ) := Φ ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2}
  have hD2 : IsOpen {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have hW : IsOpen W := hD2.preimage hΦ.continuous
  have hσ : ContDiffOn ℝ ∞ σ W :=
    (((contDiffOn_diskMetricForm g hg hF).comp hΦ.contDiffOn (fun z hz => hz)).clm_apply
      hv.contDiffOn).clm_apply hv.contDiffOn
  let U : Set (ℝ × ℝ) := W ∩ σ ⁻¹' Ioi 0
  have hU : IsOpen U := hσ.continuousOn.isOpen_inter_preimage hW isOpen_Ioi
  have hΦ0 (θ : ℝ) : Φ (0, θ) = c θ := by simp [Φ, quadraticPerturbation]
  have hv0 (θ : ℝ) : v (0, θ) = T θ := by
    dsimp [v]
    rw [fderiv_quadraticPerturbation (hX.differentiable (by simp)).differentiableAt
      (hY.differentiable (by simp)).differentiableAt]
    simp
  have hKU : ({0} : Set ℝ) ×ˢ Icc 0 (2 * Real.pi) ⊆ U := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hr0 : r = 0 := hr
    subst r
    refine ⟨?_, ?_⟩
    · change (Φ (0, θ)).1 ^ 2 + (Φ (0, θ)).2 ^ 2 < 2
      rw [hΦ0]
      dsimp [c]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    · change 0 < diskMetricForm g F (Φ (0, θ)) (v (0, θ)) (v (0, θ))
      rw [hΦ0, hv0, diskMetricForm_apply]
      exact Real.sqrt_pos.mp (disk_boundary_density_pos g hF θ)
  have huf : ContDiffOn ℝ ∞ (fun z => u (F (Φ z))) U :=
    (hu.comp_contMDiffOn hF.1).contDiffOn.comp hΦ.contDiffOn (fun z hz => hz.1)
  refine ⟨U, hU, hKU, huf.exp.mul
    ((hσ.mono inter_subset_left).sqrt (fun z hz => hz.2.ne')), ?_⟩
  filter_upwards [quadraticPerturbation_eventually_mapsTo hX.continuous hY.continuous hD2
    (fun p hp => lt_of_le_of_lt hp (show (1 : ℝ) < 2 by norm_num))] with r hr
  unfold diskLength
  apply intervalIntegral.integral_congr
  intro θ hθ
  have hp : (c θ).1 ^ 2 + (c θ).2 ^ 2 ≤ 1 := (Real.cos_sq_add_sin_sq θ).le
  have hFd := (hF.1.contMDiffAt (hD2.mem_nhds (hr _ hp))).mdifferentiableAt (by simp)
  have hφ : ContDiff ℝ ∞ (quadraticPerturbation X Y r) := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ => p + r • X p + (r ^ 2 / 2) • Y p)
    fun_prop
  dsimp only [quadraticBoundaryDensity, Function.comp_def]
  rw [diskMetricForm_apply]
  exact congrArg (fun q : ℝ => Real.exp (u (F (quadraticPerturbation X Y r (c θ)))) * Real.sqrt q)
    (diskGram_comp g hFd (hφ.differentiable (by simp)).differentiableAt (T θ) (T θ))

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
