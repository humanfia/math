import Submission.P2M.Context_f955f865c90f4d03ba7c67d5fbb699b2
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_image_germ_lift_of_locally_injective
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
                                                                                      
                                                
                                     

open Geometry.Equichordal Topology TopologicalSpace Filter Set
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_9582e0d870f84df3a60ee66e78afff23.solution {I M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : I → OpenPartialHomeomorph ℂ M)
    (hcover : ∀ p : M, ∃ i, p ∈ (A i).target)
    (k : M → M → E)
    (hkinj : ∀ p : M, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ InjOn (k p) W)
    (han : ∀ i z, z ∈ (A i).source → AnalyticAt ℂ ((k (A i z)) ∘ A i) z) :
    (∀ i j, AnalyticOnNhd ℂ ((A i).trans (A j).symm)
      ((A i).trans (A j).symm).source) ∧
    ∃ a : ChartedSpace ℂ M,
      a.atlas = range (fun i => (A i).symm) ∧
      (letI := a; IsManifold 𝓘(ℂ, ℂ) ω M ∧
        ∀ p : M, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (k p) p) := by
  classical
  have htrans : ∀ i j, AnalyticOnNhd ℂ ((A i).trans (A j).symm)
      ((A i).trans (A j).symm).source := by
    intro i j z hz
    let p := A i z
    let w := (A j).symm p
    have hpj : p ∈ (A j).target := hz.2
    have hwj : w ∈ (A j).source := (A j).map_target hpj
    have hjw : A j w = p := (A j).right_inv hpj
    obtain ⟨W, hW, hpW, hkW⟩ := hkinj p
    let V := (A j).source ∩ (A j) ⁻¹' W
    have hV : V ∈ 𝓝 w := inter_mem ((A j).open_source.mem_nhds hwj)
      (((A j).continuousAt hwj).preimage_mem_nhds (by
        simpa only [hjw] using hW.mem_nhds hpW))
    have hgj : InjOn ((k p) ∘ A j) V := by
      intro s hs t ht heq
      exact (A j).injOn hs.1 ht.1 (hkW hs.2 ht.2 heq)
    have hja : AnalyticAt ℂ ((k p) ∘ A j) w := by
      simpa only [hjw] using han j w hwj
    have hcenter : ((k p) ∘ A i) z = ((k p) ∘ A j) w := by
      simp only [Function.comp_apply, hjw, p]
    have hmap : Filter.map ((k p) ∘ A i) (𝓝 z) =
        Filter.map ((k p) ∘ A j) (𝓝 w) := by
      rw [← Filter.map_map, ← Filter.map_map, (A i).map_nhds_eq hz.1,
        (A j).map_nhds_eq hwj, hjw]
    obtain ⟨h, _, hh, _, huniq⟩ := analytic_image_germ_lift_of_locally_injective
      ((k p) ∘ A i) ((k p) ∘ A j) z w (han i z hz.1) hja
        V hV hgj hcenter hmap.le
    have heq : (((A i).trans (A j).symm : ℂ → ℂ)) =ᶠ[𝓝 z] h := by
      apply huniq _ rfl (((A i).trans (A j).symm).continuousAt hz)
      filter_upwards [((A i).trans (A j).symm).open_source.mem_nhds hz] with t ht
      change k p (A j ((A j).symm (A i t))) = k p (A i t)
      exact congrArg (k p) ((A j).right_inv ht.2)
    exact hh.congr heq.symm
  choose index hindex using hcover
  let a : ChartedSpace ℂ M := {
    atlas := range (fun i => (A i).symm)
    chartAt := fun p => (A (index p)).symm
    mem_chart_source := hindex
    chart_mem_atlas := fun p => ⟨index p, rfl⟩ }
  refine ⟨htrans, a, rfl, ?_⟩
  letI := a
  have hmanifold : IsManifold 𝓘(ℂ, ℂ) ω M := by
    apply isManifold_of_contDiffOn 𝓘(ℂ, ℂ) ω M
    rintro e e' ⟨i, rfl⟩ ⟨j, rfl⟩
    simpa only [OpenPartialHomeomorph.symm_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
      preimage_id, range_id, inter_univ] using
        (htrans i j).contDiffOn ((A i).trans (A j).symm).open_source.uniqueDiffOn
  letI := hmanifold
  refine ⟨hmanifold, ?_⟩
  intro p
  let i := index p
  have hpi : p ∈ (A i).target := hindex p
  have hmem : (A i).symm ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω M := by
    apply StructureGroupoid.subset_maximalAtlas
    exact ⟨i, rfl⟩
  have hzi : (A i).symm p ∈ (A i).source := (A i).map_target hpi
  have hpa : AnalyticAt ℂ ((k p) ∘ A i) ((A i).symm p) := by
    simpa only [(A i).right_inv hpi] using han i ((A i).symm p) hzi
  have hcoord : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (A i).symm p :=
    contMDiffAt_of_mem_maximalAtlas hmem hpi
  have heq : ((k p) ∘ A i ∘ (A i).symm) =ᶠ[𝓝 p] k p := by
    filter_upwards [(A i).open_target.mem_nhds hpi] with y hy
    simp only [Function.comp_apply, (A i).right_inv hy]
  exact (hpa.contDiffAt.contMDiffAt.comp p hcoord).congr_of_eventuallyEq heq.symm

