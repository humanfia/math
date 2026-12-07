import Submission.Obl.SphereFlow__surface_rounding.Complex.HolomorphicCharts

open Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- A holomorphic homeomorphism whose local derivatives are nonzero has a holomorphic inverse. -/
theorem contMDiff_symm_of_deriv_ne_zero (F : X ≃ₜ Y)
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    (hreg : ∀ x, deriv (fun z => chartAt ℂ (F x) (F ((chartAt ℂ x).symm z)))
      (chartAt ℂ x x) ≠ 0) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F.symm := by
  intro y
  obtain ⟨x, rfl⟩ := F.surjective y
  let c := chartAt ℂ x
  let e := chartAt ℂ (F x)
  have hc : c ∈ atlas ℂ X := chart_mem_atlas _ _
  have he : e ∈ atlas ℂ Y := chart_mem_atlas _ _
  have hcx : x ∈ c.source := mem_chart_source _ _
  have hex : F x ∈ e.source := mem_chart_source _ _
  let φ : ℂ → ℂ := fun z => e (F (c.symm z))
  let ψ : ℂ → ℂ := fun z => c (F.symm (e.symm z))
  have hφ : AnalyticAt ℂ φ (c x) := analyticAt_in_charts hF hc he hcx hex
  have hφx : φ (c x) = e (F x) := by simp only [φ, c.left_inv hcx]
  have hgerm : ψ ∘ φ =ᶠ[𝓝 (c x)] id := by
    have hcont : ContinuousAt (fun z => F (c.symm z)) (c x) :=
      F.continuous.continuousAt.comp (c.symm.continuousAt (c.map_source hcx))
    have hev : ∀ᶠ z in 𝓝 (c x), F (c.symm z) ∈ e.source :=
      hcont.preimage_mem_nhds (e.open_source.mem_nhds (by
        simpa only [c.left_inv hcx] using hex))
    filter_upwards [hev, c.open_target.mem_nhds (c.map_source hcx)] with z hz hzt
    simp only [Function.comp_apply, ψ, φ, e.left_inv hz, F.symm_apply_apply,
      c.right_inv hzt, id_eq]
  have hcomp : AnalyticAt ℂ (ψ ∘ φ) (c x) := analyticAt_id.congr hgerm.symm
  have hψ : AnalyticAt ℂ ψ (e (F x)) := by
    rw [← hφx]
    exact (analyticAt_comp_iff_of_deriv_ne_zero hφ (hreg x)).mp hcomp
  apply (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
    (IsManifold.subset_maximalAtlas hc) hex (by simpa only [F.symm_apply_apply] using hcx)).mpr
  refine ⟨F.symm.continuous.continuousAt, ?_⟩
  simpa only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, range_id, contDiffWithinAt_univ, Function.comp_def, id_eq] using
    hψ.contDiffAt

end Submission.Obl.SphereFlow__surface_rounding.Complex
