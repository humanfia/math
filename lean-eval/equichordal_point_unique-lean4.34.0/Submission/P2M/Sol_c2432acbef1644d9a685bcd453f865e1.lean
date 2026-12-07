import Submission.P2M.Context_59f1e063822a410198b23beba7bcd8cc
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
                                                
                                     

open Set Topology Filter
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_c2432acbef1644d9a685bcd453f865e1.solution {ι E Y : Type*}
    (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ℂ (X i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) ω (X i)]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y] :
    ∃ c : ChartedSpace ℂ (Σ i, X i),
      (letI := c; IsManifold 𝓘(ℂ, ℂ) ω (Σ i, X i) ∧
        (∀ i, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Sigma.mk i : X i → Σ i, X i)) ∧
        ∀ f : (Σ i, X i) → Y,
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f ↔
            ∀ i, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (f ∘ Sigma.mk i)) := by
  classical
  let q (i : ι) : X i → (Σ i, X i) := Sigma.mk i
  have hq (i : ι) : IsOpenEmbedding (q i) := .sigmaMk
  let A (i : ι) (e : OpenPartialHomeomorph (X i) ℂ) := e.lift_openEmbedding (hq i)
  let c : ChartedSpace ℂ (Σ i, X i) := {
    atlas := ⋃ i, A i '' atlas ℂ (X i)
    chartAt := fun z => A z.1 (chartAt ℂ z.2)
    mem_chart_source := fun z => ⟨z.2, mem_chart_source ℂ z.2, rfl⟩
    chart_mem_atlas := fun z => mem_iUnion.mpr ⟨z.1,
      chartAt ℂ z.2, chart_mem_atlas ℂ z.2, rfl⟩ }
  refine ⟨c, ?_⟩
  let := c
  have hg : HasGroupoid (Σ i, X i) (contDiffGroupoid ω 𝓘(ℂ, ℂ)) := by
    constructor
    intro e d he hd
    change e ∈ ⋃ i, A i '' atlas ℂ (X i) at he
    change d ∈ ⋃ i, A i '' atlas ℂ (X i) at hd
    rcases mem_iUnion.mp he with ⟨i, e, hei, rfl⟩
    rcases mem_iUnion.mp hd with ⟨j, d, hdj, rfl⟩
    by_cases hij : i = j
    · subst j
      change (e.lift_openEmbedding (hq i)).symm.trans (d.lift_openEmbedding (hq i)) ∈ _
      rw [OpenPartialHomeomorph.lift_openEmbedding_trans]
      exact (contDiffGroupoid ω 𝓘(ℂ, ℂ)).compatible hei hdj
    · have hs : ((A i e).symm.trans (A j d)).source = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        rcases hz.2 with ⟨w, _, hw⟩
        exact hij (congrArg Sigma.fst hw).symm
      apply (contDiffGroupoid ω 𝓘(ℂ, ℂ)).mem_of_eqOnSource
        (ofSet_mem_contDiffGroupoid (I := 𝓘(ℂ, ℂ)) (n := ω) isOpen_empty)
      refine ⟨hs, ?_⟩
      intro z hz
      simp only [hs, mem_empty_iff_false] at hz
  let := hg
  have hm : IsManifold 𝓘(ℂ, ℂ) ω (Σ i, X i) := IsManifold.mk' _ _ _
  let := hm
  have hqa (i : ι) : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (q i) := by
    intro x
    let e := chartAt ℂ x
    have he : A i e ∈ atlas ℂ (Σ i, X i) :=
      mem_iUnion.mpr ⟨i, e, chart_mem_atlas ℂ x, rfl⟩
    have hc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e x :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
        (mem_chart_source ℂ x)
    have hi : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (A i e).symm (e x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ he)
        (e.map_source (mem_chart_source ℂ x))
    apply (hi.comp x hc).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
    change q i y = q i (e.symm (e y))
    rw [e.left_inv hy]
  refine ⟨hm, hqa, ?_⟩
  intro f
  constructor
  · intro hf i
    exact hf.comp (hqa i)
  · intro hf z
    rcases z with ⟨i, x⟩
    let e := chartAt ℂ x
    have he : A i e ∈ atlas ℂ (Σ i, X i) :=
      mem_iUnion.mpr ⟨i, e, chart_mem_atlas ℂ x, rfl⟩
    have hz : q i x ∈ (A i e).source := ⟨x, mem_chart_source ℂ x, rfl⟩
    have hAx : A i e (q i x) = e x := e.lift_openEmbedding_apply (hq i)
    have hc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (A i e) (q i x) :=
      contMDiffAt_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas _ he) hz
    have hi : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm (A i e (q i x)) := by
      rw [hAx]
      exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
        (e.map_source (mem_chart_source ℂ x))
    have hfi : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (f ∘ q i ∘ e.symm)
        (A i e (q i x)) := (hf i _).comp _ hi
    apply (hfi.comp (q i x) hc).congr_of_eventuallyEq
    filter_upwards [(A i e).open_source.mem_nhds hz] with y hy
    rcases hy with ⟨w, hw, rfl⟩
    change f (q i w) = f (q i (e.symm (A i e (q i w))))
    rw [e.lift_openEmbedding_apply (hq i), e.left_inv hw]

