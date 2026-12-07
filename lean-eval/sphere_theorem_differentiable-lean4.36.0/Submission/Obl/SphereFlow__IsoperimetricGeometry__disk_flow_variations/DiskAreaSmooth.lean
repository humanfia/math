import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskAreaVariation
import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.SmoothIntegrals

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

theorem exists_signed_diskArea_model
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (hdim : Module.finrank ℝ E = 2) {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u)
    {X Y : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ∃ a : ℝ × ℝ → ℝ, ContDiff ℝ ∞ a ∧
      (fun r => diskArea g u (F ∘ quadraticPerturbation X Y r)) =ᶠ[𝓝 (0 : ℝ)]
        (fun r => ∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ 1},
          a (quadraticPerturbation X Y r p) *
            planarLinearJacobian (fderiv ℝ (quadraticPerturbation X Y r) p)) := by
  obtain ⟨U, hU, hDU, hU2, hdU, a, ha, hae⟩ :=
    exists_smooth_disk_density_neighborhood g hg hdim hF hu
  refine ⟨a, ha, ?_⟩
  filter_upwards [quadraticPerturbation_eventually_mapsTo hX.continuous hY.continuous hU hDU,
    jacobian_quadraticPerturbation_eventually_pos hX hY] with r hr hJ
  unfold diskArea
  apply setIntegral_congr_fun isCompact_diskDomain.measurableSet
  intro p hp
  have hrp := hr p hp
  have hFo : IsOpen {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have hFd := (hF.1.contMDiffAt (hFo.mem_nhds (hU2 hrp))).mdifferentiableAt (by simp)
  have hφ : ContDiff ℝ ∞ (quadraticPerturbation X Y r) := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ => p + r • X p + (r ^ 2 / 2) • Y p)
    fun_prop
  dsimp only
  rw [disk_density_comp g hFd (hφ.differentiable (by simp)).differentiableAt (hdU _ hrp),
    hae _ hrp]
  have hj := hJ p hp
  dsimp [planarLinearJacobian] at hj
  rw [abs_of_pos hj]
  dsimp [planarLinearJacobian]
  ring

theorem contDiffAt_diskArea_quadraticPerturbation
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (hdim : Module.finrank ℝ E = 2) {F : ℝ × ℝ → M} (hF : IsEmbeddedDisk I F)
    {u : M → ℝ} (hu : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ u)
    {X Y : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiffAt ℝ ∞ (fun r => diskArea g u (F ∘ quadraticPerturbation X Y r)) 0 := by
  obtain ⟨a, ha, he⟩ := exists_signed_diskArea_model g hg hdim hF hu hX hY
  have h := contDiff_setIntegral_of_joint_contDiff volume
    (contDiff_weightedJacobian_quadraticPerturbation ha hX hY) isCompact_diskDomain
  exact h.contDiffAt.congr_of_eventuallyEq he

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
