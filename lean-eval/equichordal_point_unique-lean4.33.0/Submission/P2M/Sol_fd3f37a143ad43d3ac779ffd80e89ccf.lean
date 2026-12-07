import Submission.P2M.Context_96fad4211cc34e1683dc8d9e125cb70c
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_manifold_compatible_germ
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_image_germ_of_accumulating_equalizer
import Mathlib.Topology.DerivedSet
                                                                             
                                                                                         
                                  

open Geometry.Equichordal Set Filter Topology IsManifold
open scoped Manifold ContDiff

private theorem accumulating_equalizer {ι M N Y E : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (f : M → Y) (g : N → Y) (a : M) (b : N)
    (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f a)
    (hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g b)
    (hfn : ¬ ∀ᶠ x in 𝓝 a, f x = f a)
    (hgn : ¬ ∀ᶠ y in 𝓝 b, g y = g b)
    (l : Filter ι) [NeBot l] (u : ι → M) (v : ι → N)
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (heq : ∀ᶠ i in l, f (u i) = g (v i)) (hne : ∃ᶠ i in l, u i ≠ a) :
    f a = g b ∧ Filter.map f (𝓝 a) = Filter.map g (𝓝 b) := by
  have hbase : f a = g b := tendsto_nhds_unique
    (hf.continuousAt.tendsto.comp hu)
    ((hg.continuousAt.tendsto.comp hv).congr' (Filter.EventuallyEq.symm heq))
  let c := chartAt E (f a)
  have hca : f a ∈ c.source := mem_chart_source E (f a)
  have hcb : g b ∈ c.source := hbase ▸ hca
  have hcf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (c ∘ f) a :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (f a)) hca).comp a hf
  have hcg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (c ∘ g) b :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (f a)) hcb).comp b hg
  have hnf : ¬ ∀ᶠ x in 𝓝 a, c (f x) = c (f a) := by
    intro h
    apply hfn
    filter_upwards [h, hf.continuousAt.eventually (c.open_source.mem_nhds hca)] with x hx hxc
    exact c.injOn hxc hca hx
  have hng : ¬ ∀ᶠ y in 𝓝 b, c (g y) = c (g b) := by
    intro h
    apply hgn
    filter_upwards [h, hg.continuousAt.eventually (c.open_source.mem_nhds hcb)] with y hy hyc
    exact c.injOn hyc hcb hy
  have h := holomorphic_image_germ_of_accumulating_equalizer (c ∘ f) (c ∘ g) a b
    hcf hcg hnf hng l u v hu hv (heq.mono fun _ h => congrArg c h) hne
  have hbackf : (c.symm ∘ (c ∘ f)) =ᶠ[𝓝 a] f := by
    filter_upwards [hf.continuousAt.eventually (c.open_source.mem_nhds hca)] with x hx
    exact c.left_inv hx
  have hbackg : (c.symm ∘ (c ∘ g)) =ᶠ[𝓝 b] g := by
    filter_upwards [hg.continuousAt.eventually (c.open_source.mem_nhds hcb)] with y hy
    exact c.left_inv hy
  refine ⟨hbase, ?_⟩
  calc
    Filter.map f (𝓝 a) = Filter.map (c.symm ∘ (c ∘ f)) (𝓝 a) :=
      (Filter.map_congr hbackf).symm
    _ = Filter.map (c.symm ∘ (c ∘ g)) (𝓝 b) := by
      simpa only [Filter.map_map, Function.comp_assoc] using congrArg (Filter.map c.symm) h.2
    _ = Filter.map g (𝓝 b) := Filter.map_congr hbackg

theorem _root_.P2M_Sol_fd3f37a143ad43d3ac779ffd80e89ccf.solution {M N Y E : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (f : M → Y) (g : N → Y)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y) :
    derivedSet {p : M × N | f p.1 = g p.2} =
      {p : M × N | f p.1 = g p.2 ∧
        Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)} := by
  classical
  ext p
  constructor
  · intro hp
    let l : Filter (M × N) := 𝓝[{q : M × N | f q.1 = g q.2} \ {p}] p
    have : NeBot l := accPt_principal_iff_nhdsWithin.mp hp
    have hevent : ∀ᶠ q in l, f q.1 = g q.2 ∧ q ≠ p := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact ⟨hq.1, hq.2⟩
    have hu : Tendsto Prod.fst l (𝓝 p.1) :=
      continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hv : Tendsto Prod.snd l (𝓝 p.2) :=
      continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    by_cases hfirst : ∃ᶠ q in l, q.1 ≠ p.1
    · exact accumulating_equalizer f g p.1 p.2
        (hf p.1) (hg p.2) (hfn p.1) (hgn p.2) l Prod.fst Prod.snd
        hu hv (hevent.mono fun _ h => h.1) hfirst
    · have heq : ∀ᶠ q in l, q.1 = p.1 := by simpa using hfirst
      have hsecond : ∃ᶠ q in l, q.2 ≠ p.2 := by
        apply Filter.Eventually.frequently
        filter_upwards [hevent, heq] with q hq hq1
        intro hq2
        exact hq.2 (Prod.ext hq1 hq2)
      have h := accumulating_equalizer g f p.2 p.1
        (hg p.2) (hf p.1) (hgn p.2) (hfn p.1) l Prod.snd Prod.fst
        hv hu (hevent.mono fun _ h => h.1.symm) hsecond
      exact ⟨h.1.symm, h.2.symm⟩
  · intro hp
    obtain ⟨q, O, hO, hz, heq, han, hinj, hmap⟩ :=
      holomorphic_manifold_compatible_germ f g p.1 p.2 (hf p.1) (hg p.2)
        (hfn p.1) (hgn p.2) hp.1 hp.2
    have hcont : ContinuousAt q 0 :=
      (han 0 hz).continuousWithinAt.continuousAt (hO.mem_nhds hz)
    apply accPt_iff_nhds.mpr
    intro U hU
    have hmem : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ∈ O ∧ q w ∈ U ∧ w ≠ 0 := by
      have hU' : q ⁻¹' U ∈ 𝓝 0 :=
        hcont.preimage_mem_nhds (by simpa only [heq] using hU)
      filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hz),
        nhdsWithin_le_nhds hU', self_mem_nhdsWithin] with w hwO hwU hwne
      exact ⟨hwO, hwU, hwne⟩
    obtain ⟨w, hwO, hwU, hwne⟩ := hmem.exists
    refine ⟨q w, ⟨hwU, hmap w hwO⟩, ?_⟩
    intro hwp
    exact hwne (hinj hwO hz (hwp.trans heq.symm))

