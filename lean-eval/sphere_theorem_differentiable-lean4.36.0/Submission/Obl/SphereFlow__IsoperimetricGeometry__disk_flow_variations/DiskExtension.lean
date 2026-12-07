import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskNeighborhood

open Set Filter
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

open Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
  (diskGram)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A disk map can be made globally smooth without changing its germ anywhere
on the closed disk. This removes the irrelevant behavior outside the frozen
smoothness neighborhood when constructing parameter variations. -/
theorem IsEmbeddedDisk.exists_smooth_extension {F : ℝ × ℝ → M}
    (hF : IsEmbeddedDisk I F) :
    ∃ G : ℝ × ℝ → M, ContMDiff (modelWithCornersSelf ℝ (ℝ × ℝ)) I ∞ G ∧
      ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 → G =ᶠ[𝓝 p] F := by
  let R : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 + p.2 ^ 2
  let B : ContDiffBump (0 : ℝ) := ⟨5 / 4, 3 / 2, by norm_num, by norm_num⟩
  let χ : ℝ × ℝ → ℝ := fun p => B (R p)
  let κ : ℝ × ℝ → ℝ × ℝ := fun p => χ p • p
  have hR : ContDiff ℝ ∞ R := by dsimp [R]; fun_prop
  have hχ : ContDiff ℝ ∞ χ := B.contDiff.comp hR
  have hκ : ContDiff ℝ ∞ κ := hχ.smul contDiff_id
  have hR0 (p : ℝ × ℝ) : 0 ≤ R p := by dsimp [R]; positivity
  have hκR (p : ℝ × ℝ) : R (κ p) = χ p ^ 2 * R p := by
    dsimp [R, κ]
    ring
  have hκimage (p : ℝ × ℝ) : (κ p).1 ^ 2 + (κ p).2 ^ 2 < 2 := by
    change R (κ p) < 2
    by_cases hp : R p < 2
    · rw [hκR]
      have hχ0 : 0 ≤ χ p := B.nonneg
      have hχ1 : χ p ≤ 1 := B.le_one
      have hχsq : χ p ^ 2 ≤ 1 := by nlinarith
      exact lt_of_le_of_lt (by nlinarith [mul_le_mul_of_nonneg_right hχsq (hR0 p)]) hp
    · have hzero : χ p = 0 := by
        apply B.zero_of_le_dist
        change (3 / 2 : ℝ) ≤ dist (R p) 0
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hR0 p)]
        linarith
      rw [hκR, hzero]
      norm_num
  refine ⟨F ∘ κ, hF.1.comp_contMDiff hκ.contMDiff hκimage, ?_⟩
  intro p hp
  have hBp : R p ∈ Metric.ball (0 : ℝ) B.rIn := by
    change dist (R p) 0 < (5 / 4 : ℝ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hR0 p)]
    change p.1 ^ 2 + p.2 ^ 2 < (5 / 4 : ℝ)
    linarith
  have hB := (B.eventuallyEq_one_of_mem_ball hBp).comp_tendsto
    (hR.continuous.continuousAt (x := p))
  filter_upwards [hB] with q hq
  change F (B (R q) • q) = F q
  change B (R q) = 1 at hq
  rw [hq, one_smul]

theorem IsEmbeddedDisk.of_smooth_germs {F G : ℝ × ℝ → M}
    (hF : IsEmbeddedDisk I F)
    (hG : ContMDiff (modelWithCornersSelf ℝ (ℝ × ℝ)) I ∞ G)
    (hGF : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 → G =ᶠ[𝓝 p] F) :
    IsEmbeddedDisk I G := by
  refine ⟨hG.contMDiffOn, ?_, ?_⟩
  · intro p hp q hq heq
    apply hF.2.1 hp hq
    rw [← (hGF p hp).self_of_nhds, ← (hGF q hq).self_of_nhds]
    exact heq
  · intro p hp
    rw [(hGF p hp).mfderiv_eq]
    exact (tangentSpaceCast I (F p) (G p)).injective.comp (hF.2.2 p hp)

theorem IsEmbeddedDisk.exists_smooth_representative {F : ℝ × ℝ → M}
    (hF : IsEmbeddedDisk I F) :
    ∃ G : ℝ × ℝ → M, ContMDiff (modelWithCornersSelf ℝ (ℝ × ℝ)) I ∞ G ∧
      IsEmbeddedDisk I G ∧
      ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 → G =ᶠ[𝓝 p] F := by
  obtain ⟨G, hG, hGF⟩ := (IsEmbeddedDisk.exists_smooth_extension (hF := hF))
  exact ⟨G, hG, (IsEmbeddedDisk.of_smooth_germs (hF := hF)) hG hGF, hGF⟩

lemma metric_inner_tangentSpaceCast
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {x y : M} (hxy : x = y) (v w : TangentSpace I x) :
    g.inner y (tangentSpaceCast I x y v) (tangentSpaceCast I x y w) = g.inner x v w := by
  subst y
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma diskGram_congr_germ
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {F G : ℝ × ℝ → M} {p : ℝ × ℝ} (hFG : F =ᶠ[𝓝 p] G) (v w : ℝ × ℝ) :
    diskGram g F p v w = diskGram g G p v w := by
  unfold diskGram
  rw [hFG.mfderiv_eq]
  simp only [ContinuousLinearMap.comp_apply]
  exact metric_inner_tangentSpaceCast g hFG.self_of_nhds.symm _ _

theorem diskArea_congr_germs
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (u : M → ℝ)
    {F G : ℝ × ℝ → M}
    (hFG : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 → F =ᶠ[𝓝 p] G) :
    diskArea g u F = diskArea g u G := by
  unfold diskArea
  apply MeasureTheory.setIntegral_congr_fun isCompact_diskDomain.measurableSet
  intro p hp
  dsimp only
  rw [(hFG p (show p.1 ^ 2 + p.2 ^ 2 ≤ 1 from hp)).self_of_nhds, diskGram_congr_germ g (hFG p (show p.1 ^ 2 + p.2 ^ 2 ≤ 1 from hp)),
    diskGram_congr_germ g (hFG p (show p.1 ^ 2 + p.2 ^ 2 ≤ 1 from hp)), diskGram_congr_germ g (hFG p (show p.1 ^ 2 + p.2 ^ 2 ≤ 1 from hp))]

set_option maxHeartbeats 20000000 in
theorem diskLength_congr_germs
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (u : M → ℝ)
    {F G : ℝ × ℝ → M}
    (hFG : ∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 ≤ 1 → F =ᶠ[𝓝 p] G) :
    diskLength g u F = diskLength g u G := by
  unfold diskLength
  apply intervalIntegral.integral_congr
  intro θ hθ
  have hp : Real.cos θ ^ 2 + Real.sin θ ^ 2 ≤ 1 := (Real.cos_sq_add_sin_sq θ).le
  dsimp only
  rw [(hFG _ hp).self_of_nhds, diskGram_congr_germ g (hFG _ hp)]

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
