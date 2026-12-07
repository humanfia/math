import Submission.P2M.Context_57c1dcedbc2e4475ace4b6602a4f5366
import Submission.Definitions.Def_Geometry_Equichordal_CurveLocalDegree
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_local_power_normal_form
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_analyticAt_chart
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
                                                            
                                                                           
                                                                         
                                              

open Geometry.Equichordal Topology Filter Set
open scoped Manifold

set_option autoImplicit false

-- Centering both chart coordinates identifies the exponent with the intrinsic local degree.
theorem _root_.P2M_Sol_a1bc9cb3c57f43ca9d79aebbb895d745.solution {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (a : M) (hnonconst : ¬ ∀ᶠ x in 𝓝 a, f x = f a)
    (V : Set M) (hV : V ∈ 𝓝 a) :
    0 < curveLocalDegree f a ∧
      ∃ c : OpenPartialHomeomorph M ℂ,
        a ∈ c.source ∧ c.source ⊆ V ∧ c a = 0 ∧
        MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c c.source ∧
        MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) c.symm c.target ∧
        MapsTo f c.source (chartAt ℂ (f a)).source ∧
        ∀ x ∈ c.source, (chartAt ℂ (f a)) (f x) =
          (chartAt ℂ (f a)) (f a) + c x ^ curveLocalDegree f a := by
  let ex := chartAt ℂ a
  let ey := chartAt ℂ (f a)
  let F : ℂ → ℂ := fun z => ey (f (ex.symm z))
  have hax : a ∈ ex.source := mem_chart_source ℂ a
  have hay : f a ∈ ey.source := mem_chart_source ℂ (f a)
  have hF : AnalyticAt ℂ F (ex a) := mdifferentiable_analyticAt_chart f hf a
  have hF0 : F (ex a) = ey (f a) := by simp only [F, ex.left_inv hax]
  have ht : Tendsto ex.symm (𝓝 (ex a)) (𝓝 a) := by
    simpa only [ex.left_inv hax] using
      (ex.symm.continuousAt (ex.map_source hax)).tendsto
  have htarget : ∀ᶠ z in 𝓝 (ex a), f (ex.symm z) ∈ ey.source :=
    (hf.continuous.continuousAt.tendsto.comp ht) (ey.open_source.mem_nhds hay)
  have hnon : ¬ ∀ᶠ z in 𝓝 (ex a), F z = F (ex a) := by
    intro hlocal
    apply hnonconst
    have hpull := (ex.continuousAt hax).eventually hlocal
    filter_upwards [hpull, ex.open_source.mem_nhds hax,
      hf.continuous.continuousAt.preimage_mem_nhds (ey.open_source.mem_nhds hay)]
      with x hx hxx hxy
    apply ey.injOn hxy hay
    simpa only [F, ex.left_inv hax, ex.left_inv hxx] using hx
  let W : Set ℂ := ex.target ∩ ex.symm ⁻¹' V ∩ (f ∘ ex.symm) ⁻¹' ey.source
  have hW : W ∈ 𝓝 (ex a) := inter_mem
    (inter_mem (ex.open_target.mem_nhds (ex.map_source hax)) (ht hV)) htarget
  obtain ⟨n, hn, horder, k, hak, hkW, hk0, hka, hkia, hpower⟩ :=
    analyticAt_local_power_normal_form F (ex a) hF hnon W hW
  have hdeg : curveLocalDegree f a = n := by
    have ho : analyticOrderAt (fun z => F z - ey (f a)) (ex a) = (n : ℕ∞) := by
      simpa only [hF0] using horder
    change (analyticOrderAt (fun z => F z - ey (f a)) (ex a)).toNat = n
    simp only [ho, ENat.toNat_natCast]
  rw [hdeg]
  let c := ex.trans k
  have hac : a ∈ c.source := ⟨hax, hak⟩
  have hcV : c.source ⊆ V := by
    intro x hx
    have hxV := (hkW hx.2).1.2
    change ex.symm (ex x) ∈ V at hxV
    simpa only [ex.left_inv hx.1] using hxV
  have hmap : MapsTo f c.source ey.source := by
    intro x hx
    have hxy := (hkW hx.2).2
    change f (ex.symm (ex x)) ∈ ey.source at hxy
    simpa only [ex.left_inv hx.1] using hxy
  refine ⟨hn, c, hac, hcV, hk0, ?_, ?_, hmap, ?_⟩
  · intro x hx
    have heh : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ex x :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ a) hx.1
    have hkh : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k (ex x) :=
      mdifferentiableAt_iff_differentiableAt.mpr (hka (ex x) hx.2).differentiableAt
    exact (hkh.comp x heh).mdifferentiableWithinAt
  · intro z hz
    have heh : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ex.symm (k.symm z) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ a) hz.2
    have hkh : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) k.symm z :=
      mdifferentiableAt_iff_differentiableAt.mpr (hkia z hz.1).differentiableAt
    exact (heh.comp z hkh).mdifferentiableWithinAt
  · intro x hx
    change ey (f x) = ey (f a) + k (ex x) ^ n
    simpa only [F, ex.left_inv hx.1, ex.left_inv hax] using hpower (ex x) hx.2

