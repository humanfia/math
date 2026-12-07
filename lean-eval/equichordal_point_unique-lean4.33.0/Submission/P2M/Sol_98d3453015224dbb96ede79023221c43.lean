import Submission.P2M.Context_3de18b5019dc439f929f34cdfd6efef8
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic
                                                 
                                      
                                     

open Topology TopologicalSpace Filter Set
open scoped Manifold ContDiff

private noncomputable def parameterHomeomorph
    {I M : Type*} [TopologicalSpace M]
    (U : I → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty)
    (q : ∀ i, U i → M) (hq : ∀ i, IsOpenEmbedding (q i))
    (i : I) : OpenPartialHomeomorph ℂ M := by
  letI : Nonempty (U i) := (hne i).to_subtype
  exact ((hU i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : U i → ℂ)).symm.trans ((hq i).toOpenPartialHomeomorph (q i))

private theorem parameterHomeomorph_source
    {I M : Type*} [TopologicalSpace M]
    (U : I → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty)
    (q : ∀ i, U i → M) (hq : ∀ i, IsOpenEmbedding (q i))
    (i : I) : (parameterHomeomorph U hU hne q hq i).source = U i := by
  simp [parameterHomeomorph]

private theorem parameterHomeomorph_apply
    {I M : Type*} [TopologicalSpace M]
    (U : I → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty)
    (q : ∀ i, U i → M) (hq : ∀ i, IsOpenEmbedding (q i))
    (i : I) (z : U i) : parameterHomeomorph U hU hne q hq i z.1 = q i z := by
  let : Nonempty (U i) := (hne i).to_subtype
  simp only [parameterHomeomorph, OpenPartialHomeomorph.trans_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

theorem _root_.P2M_Sol_98d3453015224dbb96ede79023221c43.solution {I M : Type*} [TopologicalSpace M]
    (U : I → Set ℂ) (hU : ∀ i, IsOpen (U i))
    (hne : ∀ i, (U i).Nonempty)
    (q : ∀ i, U i → M) (hq : ∀ i, IsOpenEmbedding (q i))
    (hcover : ∀ x : M, ∃ i, ∃ z : U i, q i z = x)
    (hchange : ∀ i j (z : U i) (w : U j), q i z = q j w →
      ∃ e : OpenPartialHomeomorph ℂ ℂ,
        z.1 ∈ e.source ∧ e z.1 = w.1 ∧ AnalyticOnNhd ℂ e e.source ∧
        ∃ hs : e.source ⊆ U i, ∃ ht : e.target ⊆ U j,
          ∀ t (hts : t ∈ e.source),
            q i ⟨t, hs hts⟩ = q j ⟨e t, ht (e.map_source hts)⟩) :
    ∃ A : I → OpenPartialHomeomorph ℂ M,
      (∀ i, (A i).source = U i) ∧
      (∀ i (z : U i), A i z.1 = q i z) ∧
      (∀ i j, AnalyticOnNhd ℂ ((A i).trans (A j).symm)
        ((A i).trans (A j).symm).source) ∧
      ∃ c : ChartedSpace ℂ M,
        c.atlas = Set.range (fun i => (A i).symm) ∧
        (letI := c; IsManifold 𝓘(ℂ, ℂ) ω M) := by
  classical
  let A := parameterHomeomorph U hU hne q hq
  have hsource := parameterHomeomorph_source U hU hne q hq
  have hparam := parameterHomeomorph_apply U hU hne q hq
  have htrans : ∀ i j, AnalyticOnNhd ℂ ((A i).trans (A j).symm)
      ((A i).trans (A j).symm).source := by
    intro i j z hz
    have hzi : z ∈ (A i).source := hz.1
    have hzj : A i z ∈ (A j).target := hz.2
    have hwi : (A j).symm (A i z) ∈ (A j).source := (A j).map_target hzj
    let zi : U i := ⟨z, by rwa [hsource i] at hzi⟩
    let wj : U j := ⟨(A j).symm (A i z), by rwa [hsource j] at hwi⟩
    have hqw : q i zi = q j wj := by
      rw [← hparam i zi, ← hparam j wj]
      exact ((A j).right_inv hzj).symm
    obtain ⟨e, hez, hew, hean, hs, ht, heq⟩ := hchange i j zi wj hqw
    have hagree : ((A i).trans (A j).symm : ℂ → ℂ) =ᶠ[𝓝 z] e := by
      filter_upwards [e.open_source.mem_nhds hez] with t hte
      have hpoint : A i t = A j (e t) := by
        rw [hparam i ⟨t, hs hte⟩, hparam j ⟨e t, ht (e.map_source hte)⟩]
        exact heq t hte
      change (A j).symm (A i t) = e t
      rw [hpoint]
      exact (A j).left_inv (by rw [hsource j]; exact ht (e.map_source hte))
    exact (hean z hez).congr hagree.symm
  choose index parameter hparameter using hcover
  let c : ChartedSpace ℂ M := {
    atlas := Set.range (fun i => (A i).symm)
    chartAt := fun x => (A (index x)).symm
    mem_chart_source := fun x => by
      have h := (A (index x)).map_source
        (show (parameter x).1 ∈ (A (index x)).source by
          rw [hsource]; exact (parameter x).2)
      simpa only [A, hparam, hparameter, OpenPartialHomeomorph.symm_source] using h
    chart_mem_atlas := fun x => ⟨index x, rfl⟩ }
  refine ⟨A, hsource, hparam, htrans, c, rfl, ?_⟩
  let := c
  apply isManifold_of_contDiffOn 𝓘(ℂ, ℂ) ω M
  rintro e e' ⟨i, rfl⟩ ⟨j, rfl⟩
  simpa only [OpenPartialHomeomorph.symm_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    preimage_id, range_id, inter_univ] using
      (htrans i j).contDiffOn ((A i).trans (A j).symm).open_source.uniqueDiffOn

