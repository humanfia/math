import Submission.P2M.Context_465f8a0be663405b8f463e90837696e7
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_open_embeddings
import Submission.Theorems.Thm_Geometry_Equichordal_contMDiffOn_openPartialHomeomorph_symm
                                                                    
                                                                               

open Geometry.Equichordal Set Topology Filter
open scoped Manifold ContDiff

private theorem lifted_chart_mem {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [IsManifold 𝓘(ℂ, ℂ) ω N]
    (f : M → N) (hf : IsOpenEmbedding f)
    (ha : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (e : OpenPartialHomeomorph M ℂ) (he : e ∈ atlas ℂ M) :
    e.lift_openEmbedding hf ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω N := by
  have hi : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (e.lift_openEmbedding hf).symm (e.lift_openEmbedding hf).target :=
    ha.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (StructureGroupoid.subset_maximalAtlas _ he))
  exact (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).mpr
    ⟨contMDiffOn_openPartialHomeomorph_symm (e.lift_openEmbedding hf).symm hi, hi⟩

theorem _root_.P2M_Sol_c06fcbe5660a494888ed6e0e513edcb3.solution {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, ChartedSpace ℂ (X i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) ω (X i)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (ha : ∀ i j h, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f i j h)) :
    ∃ c : ChartedSpace ℂ (DirectLimit X f),
      (letI := c;
        IsManifold 𝓘(ℂ, ℂ) ω (DirectLimit X f) ∧
        ∀ i, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun x : X i => (⟦⟨i, x⟩⟧ : DirectLimit X f))) := by
  classical
  let q : ∀ i, X i → DirectLimit X f := fun i x => ⟦⟨i, x⟩⟧
  have hq := directLimit_open_embeddings X f hf
  let A (i : ι) (e : OpenPartialHomeomorph (X i) ℂ) := e.lift_openEmbedding (hq i)
  choose ind rep hrep using fun z : DirectLimit X f => DirectLimit.exists_eq_mk f z
  let c : ChartedSpace ℂ (DirectLimit X f) := {
    atlas := ⋃ i, A i '' atlas ℂ (X i)
    chartAt := fun z => A (ind z) (chartAt ℂ (rep z))
    mem_chart_source := fun z => ⟨rep z, mem_chart_source ℂ (rep z), (hrep z).symm⟩
    chart_mem_atlas := fun z => mem_iUnion.mpr ⟨ind z,
      chartAt ℂ (rep z), chart_mem_atlas ℂ (rep z), rfl⟩ }
  refine ⟨c, ?_⟩
  let := c
  have hcompat (i k : ι) (hik : i ≤ k) (e : OpenPartialHomeomorph (X i) ℂ) :
      A i e ≈ (e.lift_openEmbedding (hf i k hik)).lift_openEmbedding (hq k) := by
    apply OpenPartialHomeomorph.EqOnSource.symm'
      (e := (A i e).symm) (e' :=
        ((e.lift_openEmbedding (hf i k hik)).lift_openEmbedding (hq k)).symm)
    refine ⟨rfl, ?_⟩
    intro z _
    exact (DirectLimit.mk_apply i k (e.symm z) hik).symm
  have hg : HasGroupoid (DirectLimit X f) (contDiffGroupoid ω 𝓘(ℂ, ℂ)) := by
    constructor
    intro e d he hd
    change e ∈ ⋃ i, A i '' atlas ℂ (X i) at he
    change d ∈ ⋃ i, A i '' atlas ℂ (X i) at hd
    rcases mem_iUnion.mp he with ⟨i, e, hei, rfl⟩
    rcases mem_iUnion.mp hd with ⟨j, d, hdi, rfl⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have hei := lifted_chart_mem (f i k hik) (hf i k hik) (ha i k hik) e hei
    have hdj := lifted_chart_mem (f j k hjk) (hf j k hjk) (ha j k hjk) d hdi
    have htrans := (contDiffGroupoid ω 𝓘(ℂ, ℂ)).compatible_of_mem_maximalAtlas hei hdj
    apply (contDiffGroupoid ω 𝓘(ℂ, ℂ)).mem_of_eqOnSource htrans
    have h := OpenPartialHomeomorph.EqOnSource.trans'
      (hcompat i k hik e).symm' (hcompat j k hjk d)
    rwa [OpenPartialHomeomorph.lift_openEmbedding_trans] at h
  let := hg
  have hm : IsManifold 𝓘(ℂ, ℂ) ω (DirectLimit X f) := IsManifold.mk' _ _ _
  let := hm
  refine ⟨hm, ?_⟩
  intro i x
  let e := chartAt ℂ x
  have he : A i e ∈ atlas ℂ (DirectLimit X f) :=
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

