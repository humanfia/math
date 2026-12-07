import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Charts

/-!
# Smoothness in the `R2`-valued charts `chR2`

* `chR2_trans_contDiffOn`: the transition maps between the charts `chR2` are smooth;
* `contDiffOn_comp_chR2_symm`: a function smooth (in the manifold sense) on the source of a chart
  is smooth when read in the chart;
* `contMDiffOn_of_contDiffOn_comp_chR2_symm`: the converse;
* `contMDiffOn_time_of_chR2`: the time-space version for functions on `ℝ × M`.
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Assembly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem eR2_preimage_chR2_target (hdim : Module.finrank ℝ E = 2) (x₀ : M) :
    (eR2 hdim) ⁻¹' (chR2 I hdim x₀).target = (extChartAt I x₀).target := by
  rw [chR2_target]
  ext e
  simp

theorem eR2_symm_mem_extChartAt_target (hdim : Module.finrank ℝ E = 2) (x₀ : M) {z : R2}
    (hz : z ∈ (chR2 I hdim x₀).target) : (eR2 hdim).symm z ∈ (extChartAt I x₀).target := by
  rw [chR2_target] at hz
  exact hz

theorem chR2_symm_mem_chartAt_source (hdim : Module.finrank ℝ E = 2) (x₀ : M) {z : R2}
    (hz : z ∈ (chR2 I hdim x₀).target) : (chR2 I hdim x₀).symm z ∈ (chartAt H x₀).source := by
  rw [← chR2_source (I := I) hdim x₀]
  exact (chR2 I hdim x₀).map_target hz

variable [IsManifold I ∞ M]

/-- The transition maps between the charts `chR2` are smooth. -/
theorem chR2_trans_contDiffOn (hdim : Module.finrank ℝ E = 2) (x₀ x₁ : M) :
    ContDiffOn ℝ ∞ (chR2 I hdim x₁ ∘ (chR2 I hdim x₀).symm)
      ((chR2 I hdim x₀).target ∩ (chR2 I hdim x₀).symm ⁻¹' (chR2 I hdim x₁).source) := by
  have h := contDiffOn_ext_coord_change (I := I) (n := ∞) x₁ x₀
  have h2 := ((eR2 hdim : E →L[ℝ] R2).contDiff.comp_contDiffOn h).comp_continuousLinearMap
    ((eR2 hdim).symm : R2 →L[ℝ] E)
  have hset : (chR2 I hdim x₀).target ∩ (chR2 I hdim x₀).symm ⁻¹' (chR2 I hdim x₁).source =
      ((eR2 hdim).symm : R2 →L[ℝ] E) ⁻¹' ((extChartAt I x₀).symm ≫ extChartAt I x₁).source := by
    ext z
    simp only [mem_inter_iff, mem_preimage, PartialEquiv.trans_source, PartialEquiv.symm_source,
      ContinuousLinearEquiv.coe_coe, chR2_source, chR2_target, chR2_symm_apply,
      extChartAt_source]
  rw [hset]
  refine h2.congr fun z _ => ?_
  simp [chR2_apply, chR2_symm_apply]

/-- A function which is smooth on the source of `chR2 I hdim x₀` is smooth read in that chart. -/
theorem contDiffOn_comp_chR2_symm (hdim : Module.finrank ℝ E = 2) (x₀ : M) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (chR2 I hdim x₀).source) :
    ContDiffOn ℝ ∞ (f ∘ (chR2 I hdim x₀).symm) (chR2 I hdim x₀).target := by
  intro z hz
  have hz' := eR2_symm_mem_extChartAt_target hdim x₀ hz
  have hxs := chR2_symm_mem_chartAt_source hdim x₀ hz
  rw [chR2_symm_apply] at hxs
  have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f ((extChartAt I x₀).symm ((eR2 hdim).symm z)) :=
    hf.contMDiffAt ((chR2 I hdim x₀).open_source.mem_nhds (by rw [chR2_source]; exact hxs))
  rw [contMDiffAt_iff_source_of_mem_source hxs, I.range_eq_univ, contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt, (extChartAt I x₀).right_inv hz'] at h1
  exact (h1.comp z (eR2 hdim).symm.contDiff.contDiffAt).contDiffWithinAt

/-- A function which is smooth read in the chart `chR2 I hdim x₀` is smooth on its source. -/
theorem contMDiffOn_of_contDiffOn_comp_chR2_symm (hdim : Module.finrank ℝ E = 2) (x₀ : M)
    {f : M → ℝ} (hf : ContDiffOn ℝ ∞ (f ∘ (chR2 I hdim x₀).symm) (chR2 I hdim x₀).target) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f (chR2 I hdim x₀).source := by
  intro x hx
  rw [chR2_source] at hx
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_iff_source_of_mem_source hx, I.range_eq_univ, contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt]
  have hmem : extChartAt I x₀ x ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (by rwa [extChartAt_source])
  have h1 : ContDiffOn ℝ ∞ ((f ∘ (chR2 I hdim x₀).symm) ∘ (eR2 hdim : E →L[ℝ] R2))
      ((eR2 hdim : E →L[ℝ] R2) ⁻¹' (chR2 I hdim x₀).target) := hf.comp_continuousLinearMap _
  have h2 : (eR2 hdim : E →L[ℝ] R2) ⁻¹' (chR2 I hdim x₀).target = (extChartAt I x₀).target := by
    rw [ContinuousLinearEquiv.coe_coe]
    exact eR2_preimage_chR2_target hdim x₀
  have h3 : (f ∘ (chR2 I hdim x₀).symm) ∘ (eR2 hdim : E →L[ℝ] R2) =
      f ∘ (extChartAt I x₀).symm := by
    ext e
    simp [chR2_symm_apply]
  rw [h2, h3] at h1
  exact h1.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hmem)

/-- Smoothness read in charts covering `M` gives smoothness on `M`. -/
theorem contMDiff_of_contDiffOn_comp_chR2_symm (hdim : Module.finrank ℝ E = 2) {ι : Type*}
    (pt : ι → M) (hcov : ∀ x, ∃ i, x ∈ (chartAt H (pt i)).source) {f : M → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f ∘ (chR2 I hdim (pt i)).symm) (chR2 I hdim (pt i)).target) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ f := by
  intro x
  obtain ⟨i, hi⟩ := hcov x
  exact (contMDiffOn_of_contDiffOn_comp_chR2_symm hdim (pt i) (hf i)).contMDiffAt
    ((chR2 I hdim (pt i)).open_source.mem_nhds (by rwa [chR2_source]))

/-- The time-space version: smoothness of `(t, z) ↦ w t ((chR2 I hdim (pt i)).symm z)` on
`[0, T) × target` in every chart of a covering family gives smoothness of `(t, x) ↦ w t x` on
`{0 ≤ t < T}` in the manifold sense. -/
theorem contMDiffOn_time_of_chR2 (hdim : Module.finrank ℝ E = 2) {ι : Type*}
    (pt : ι → M) (hcov : ∀ x, ∃ i, x ∈ (chartAt H (pt i)).source) {w : ℝ → M → ℝ} {T : ℝ}
    (hw : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × R2 => w p.1 ((chR2 I hdim (pt i)).symm p.2))
      (Ico 0 T ×ˢ (chR2 I hdim (pt i)).target)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p : ℝ × M | 0 ≤ p.1 ∧ p.1 < T} := by
  rintro ⟨t, x⟩ ⟨ht0, htT⟩
  obtain ⟨i, hi⟩ := hcov x
  have hmem : ((t, x) : ℝ × M) ∈ (chartAt (ModelProd ℝ H) ((t, pt i) : ℝ × M)).source := by
    simp only [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, mem_prod]
    exact ⟨by simp, hi⟩
  rw [contMDiffWithinAt_iff_source_of_mem_source hmem, contMDiffWithinAt_iff_contDiffWithinAt]
  -- the function in the product chart
  set L : ℝ × E →L[ℝ] ℝ × R2 :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (eR2 hdim : E →L[ℝ] R2) with hL
  have h1 := (hw i).comp_continuousLinearMap L
  have hpre : L ⁻¹' (Ico 0 T ×ˢ (chR2 I hdim (pt i)).target) =
      Ico 0 T ×ˢ (extChartAt I (pt i)).target := by
    rw [← eR2_preimage_chR2_target hdim (pt i)]
    ext q
    simp [hL]
  rw [hpre] at h1
  have hext : ∀ q : ℝ × E,
      (extChartAt (𝓘(ℝ, ℝ).prod I) ((t, pt i) : ℝ × M)).symm q =
        (q.1, (extChartAt I (pt i)).symm q.2) := fun _ => rfl
  have hfun : ((fun p : ℝ × M => w p.1 p.2) ∘
      (extChartAt (𝓘(ℝ, ℝ).prod I) ((t, pt i) : ℝ × M)).symm) =
      (fun p : ℝ × R2 => w p.1 ((chR2 I hdim (pt i)).symm p.2)) ∘ L := by
    ext q
    change w q.1 ((extChartAt I (pt i)).symm q.2) =
      w q.1 ((extChartAt I (pt i)).symm ((eR2 hdim).symm (eR2 hdim q.2)))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hpt : extChartAt (𝓘(ℝ, ℝ).prod I) ((t, pt i) : ℝ × M) (t, x) =
      (t, extChartAt I (pt i) x) := rfl
  rw [hfun, hpt]
  have hxt : extChartAt I (pt i) x ∈ (extChartAt I (pt i)).target :=
    (extChartAt I (pt i)).map_source (by rwa [extChartAt_source])
  refine (h1 _ ⟨⟨ht0, htT⟩, hxt⟩).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  refine ⟨univ ×ˢ (extChartAt I (pt i)).target,
    isOpen_univ.prod (isOpen_extChartAt_target (pt i)), ⟨mem_univ _, hxt⟩, ?_⟩
  rintro ⟨s, e⟩ ⟨⟨-, he⟩, hs, -⟩
  simp only [mem_preimage, hext] at hs
  exact ⟨hs, he⟩

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Assembly
