import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SmoothBoundaryIntegrals
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskAreaVariation

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contDiffAt_diskLength_quadraticPerturbation
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u)
    {X Y : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiffAt ℝ ∞ (fun r => diskLength g u (F ∘ quadraticPerturbation X Y r)) 0 := by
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
  let A := fun p => diskGram g F p (1, 0) (1, 0)
  let B := fun p => diskGram g F p (1, 0) (0, 1)
  let C := fun p => diskGram g F p (0, 1) (0, 1)
  let σ : ℝ × ℝ → ℝ := fun z => A (Φ z) * (v z).1 ^ 2 +
    2 * B (Φ z) * (v z).1 * (v z).2 + C (Φ z) * (v z).2 ^ 2
  let W : Set (ℝ × ℝ) := Φ ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2}
  have hD2 : IsOpen {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have hW : IsOpen W := hD2.preimage hΦ.continuous
  have hA : ContDiffOn ℝ ∞ (fun z => A (Φ z)) W :=
    (contMDiffOn_diskGram g hg hF (1, 0) (1, 0)).contDiffOn.comp hΦ.contDiffOn
      (fun z hz => hz)
  have hB : ContDiffOn ℝ ∞ (fun z => B (Φ z)) W :=
    (contMDiffOn_diskGram g hg hF (1, 0) (0, 1)).contDiffOn.comp hΦ.contDiffOn
      (fun z hz => hz)
  have hC : ContDiffOn ℝ ∞ (fun z => C (Φ z)) W :=
    (contMDiffOn_diskGram g hg hF (0, 1) (0, 1)).contDiffOn.comp hΦ.contDiffOn
      (fun z hz => hz)
  have hσ : ContDiffOn ℝ ∞ σ W :=
    ((hA.mul (hv.fst.contDiffOn.pow 2)).add
      (((contDiffOn_const.mul hB).mul hv.fst.contDiffOn).mul hv.snd.contDiffOn)).add
      (hC.mul (hv.snd.contDiffOn.pow 2))
  let U : Set (ℝ × ℝ) := W ∩ σ ⁻¹' Ioi 0
  have hU : IsOpen U := hσ.continuousOn.isOpen_inter_preimage hW isOpen_Ioi
  have hΦ0 (θ : ℝ) : Φ (0, θ) = c θ := by simp [Φ, quadraticPerturbation]
  have hv0 (θ : ℝ) : v (0, θ) = T θ := by
    dsimp [v]
    rw [fderiv_quadraticPerturbation (hX.differentiable (by simp)).differentiableAt
      (hY.differentiable (by simp)).differentiableAt]
    simp
  have hσ0 (θ : ℝ) : σ (0, θ) = diskGram g F (c θ) (T θ) (T θ) := by
    dsimp only [σ]
    rw [hΦ0, hv0]
    exact (diskGram_expand g F (c θ) (T θ)).symm
  have hKU : ({0} : Set ℝ) ×ˢ Icc 0 (2 * Real.pi) ⊆ U := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hr0 : r = 0 := hr
    subst r
    refine ⟨?_, ?_⟩
    · change (Φ (0, θ)).1 ^ 2 + (Φ (0, θ)).2 ^ 2 < 2
      rw [hΦ0]
      dsimp [c]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    · change 0 < σ (0, θ)
      rw [hσ0]
      exact Real.sqrt_pos.mp (disk_boundary_density_pos g hF θ)
  let f : ℝ × ℝ → ℝ := fun z => Real.exp (u (F (Φ z))) * Real.sqrt (σ z)
  have huf : ContDiffOn ℝ ∞ (fun z => u (F (Φ z))) U :=
    (hu.comp_contMDiffOn hF.1).contDiffOn.comp hΦ.contDiffOn (fun z hz => hz.1)
  have hf : ContDiffOn ℝ ∞ f U := huf.exp.mul
    ((hσ.mono inter_subset_left).sqrt (fun z hz => hz.2.ne'))
  have hs := contDiffAt_intervalIntegral_of_joint_neighborhood
    (show (0 : ℝ) ≤ 2 * Real.pi by positivity) hU hf hKU
  apply hs.congr_of_eventuallyEq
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
  change Real.exp (u (F (quadraticPerturbation X Y r (c θ)))) *
    Real.sqrt (diskGram g (F ∘ quadraticPerturbation X Y r) (c θ) (T θ) (T θ)) = f (r, θ)
  rw [diskGram_comp g hFd (hφ.differentiable (by simp)).differentiableAt]
  rw [diskGram_expand]

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
