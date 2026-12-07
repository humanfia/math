import Mathlib
open Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__surface_rounding.Complex

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

/-- Holomorphy may be read in any pair of atlas charts. -/
theorem analyticAt_in_charts {F : X → Y} (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F)
    {c : OpenPartialHomeomorph X ℂ} {e : OpenPartialHomeomorph Y ℂ}
    (hc : c ∈ atlas ℂ X) (he : e ∈ atlas ℂ Y) {x : X}
    (hcx : x ∈ c.source) (hex : F x ∈ e.source) :
    AnalyticAt ℂ (fun z => e (F (c.symm z))) (c x) := by
  have h := (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
    (IsManifold.subset_maximalAtlas he) hcx hex).mp (hF x)
  have hd : ContDiffAt ℂ ω (fun z => e (F (c.symm z))) (c x) := by
    simpa only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, range_id, contDiffWithinAt_univ, Function.comp_def, id_eq] using h.2
  exact hd.analyticAt

/-- A biholomorphism has nonzero derivative in every source and target chart. -/
theorem deriv_in_charts_ne_zero (F : X ≃ₜ Y)
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F) (hFi : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F.symm)
    {c : OpenPartialHomeomorph X ℂ} {e : OpenPartialHomeomorph Y ℂ}
    (hc : c ∈ atlas ℂ X) (he : e ∈ atlas ℂ Y) {x : X}
    (hcx : x ∈ c.source) (hex : F x ∈ e.source) :
    deriv (fun z => e (F (c.symm z))) (c x) ≠ 0 := by
  let φ : ℂ → ℂ := fun z => e (F (c.symm z))
  let ψ : ℂ → ℂ := fun z => c (F.symm (e.symm z))
  have hφ := analyticAt_in_charts hF hc he hcx hex
  have hψ := analyticAt_in_charts hFi he hc hex (by simpa using hcx)
  have hφx : φ (c x) = e (F x) := by simp [φ, c.left_inv hcx]
  have hψ' : DifferentiableAt ℂ ψ (φ (c x)) := by
    rw [hφx]
    exact hψ.differentiableAt
  have hgerm : (ψ ∘ φ) =ᶠ[𝓝 (c x)] id := by
    have hcont : ContinuousAt (fun z => F (c.symm z)) (c x) :=
      F.continuous.continuousAt.comp (c.symm.continuousAt (c.map_source hcx))
    have hev : ∀ᶠ z in 𝓝 (c x), F (c.symm z) ∈ e.source :=
      hcont.preimage_mem_nhds (e.open_source.mem_nhds (by simpa only [c.left_inv hcx] using hex))
    filter_upwards [hev, c.open_target.mem_nhds (c.map_source hcx)] with z hz hzt
    simp only [Function.comp_apply, ψ, φ, e.left_inv hz, F.symm_apply_apply,
      c.right_inv hzt, id_eq]
  have hchain := (hψ'.hasDerivAt.comp (c x) hφ.differentiableAt.hasDerivAt).deriv
  have hprod : deriv ψ (φ (c x)) * deriv φ (c x) = 1 := by
    rw [← hchain, hgerm.deriv_eq, deriv_id]
  intro hz
  change deriv φ (c x) = 0 at hz
  rw [hz, mul_zero] at hprod
  exact zero_ne_one hprod

end Submission.Obl.SphereFlow__surface_rounding.Complex
