import Submission.P2M.Context_1fcdea27408243aaa6431c68d09e7909
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_common_image_normalization_lift_everywhere
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
                                                                                              
                                                
                                                      

open Geometry.Equichordal Set Filter Topology IsManifold
open scoped Manifold ContDiff

private theorem nonconstant_target_chart {M Y E : Type*}
    [TopologicalSpace M] [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : M → Y) (a : M) (hf : ContinuousAt f a)
    (c : OpenPartialHomeomorph Y E) (ha : f a ∈ c.source)
    (hn : ¬ ∀ᶠ x in 𝓝 a, f x = f a) :
    ¬ ∀ᶠ x in 𝓝 a, c (f x) = c (f a) := by
  intro h
  apply hn
  filter_upwards [h, hf.eventually (c.open_source.mem_nhds ha)] with x hx hxc
  exact c.injOn hxc ha hx

theorem _root_.P2M_Sol_214489661cd7490d983a58da761b6da7.solution {M N Y E : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (f : M → Y) (g : N → Y) (a : M) (b : N)
    (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f a)
    (hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g b)
    (hfn : ¬ ∀ᶠ x in 𝓝 a, f x = f a)
    (hgn : ¬ ∀ᶠ y in 𝓝 b, g y = g b)
    (heq : f a = g b) (hgerm : Filter.map f (𝓝 a) = Filter.map g (𝓝 b)) :
    ∃ (q : ℂ → M × N) (U : Set ℂ),
      IsOpen U ∧ (0 : ℂ) ∈ U ∧ q 0 = (a, b) ∧
      ContMDiffOn 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω q U ∧
      InjOn q U ∧ ∀ z ∈ U, f (q z).1 = g (q z).2 := by
  classical
  let ex := chartAt ℂ a
  let ey := chartAt ℂ b
  let c := chartAt E (f a)
  let A := ex a
  let B := ey b
  let F : ℂ → E := c ∘ f ∘ ex.symm
  let G : ℂ → E := c ∘ g ∘ ey.symm
  have ha : a ∈ ex.source := mem_chart_source ℂ a
  have hb : b ∈ ey.source := mem_chart_source ℂ b
  have hA : A ∈ ex.target := ex.map_source ha
  have hB : B ∈ ey.target := ey.map_source hb
  have hca : f a ∈ c.source := mem_chart_source E (f a)
  have hcb : g b ∈ c.source := heq ▸ hca
  have hex : ex.symm A = a := ex.left_inv ha
  have hey : ey.symm B = b := ey.left_inv hb
  have hcf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (c ∘ f) a :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (f a)) hca).comp a hf
  have hcg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (c ∘ g) b :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (f a)) hcb).comp b hg
  have hF : AnalyticAt ℂ F A :=
    (hcf.comp_of_eq (contMDiffAt_symm_of_mem_maximalAtlas
      (chart_mem_maximalAtlas a) hA) hex).contDiffAt.analyticAt
  have hG : AnalyticAt ℂ G B :=
    (hcg.comp_of_eq (contMDiffAt_symm_of_mem_maximalAtlas
      (chart_mem_maximalAtlas b) hB) hey).contDiffAt.analyticAt
  have hmF : Filter.map F (𝓝 A) = Filter.map (c ∘ f) (𝓝 a) := by
    change Filter.map ((c ∘ f) ∘ ex.symm) _ = _
    rw [← Filter.map_map, ex.symm.map_nhds_eq hA, hex]
  have hmG : Filter.map G (𝓝 B) = Filter.map (c ∘ g) (𝓝 b) := by
    change Filter.map ((c ∘ g) ∘ ey.symm) _ = _
    rw [← Filter.map_map, ey.symm.map_nhds_eq hB, hey]
  have hFn : ¬ ∀ᶠ z in 𝓝 A, F z = F A := by
    intro h
    apply nonconstant_target_chart f a hf.continuousAt c hca hfn
    have h' : ∀ᶠ y in Filter.map F (𝓝 A), y = F A := Filter.eventually_map.mpr h
    rw [hmF] at h'
    simpa only [F, Function.comp_apply, hex] using Filter.eventually_map.mp h'
  have hGn : ¬ ∀ᶠ z in 𝓝 B, G z = G B := by
    intro h
    apply nonconstant_target_chart g b hg.continuousAt c hcb hgn
    have h' : ∀ᶠ y in Filter.map G (𝓝 B), y = G B := Filter.eventually_map.mpr h
    rw [hmG] at h'
    simpa only [G, Function.comp_apply, hey] using Filter.eventually_map.mp h'
  have hFG : F A = G B := by simp only [F, G, Function.comp_apply, hex, hey, heq]
  have hmap : Filter.map F (𝓝 A) = Filter.map G (𝓝 B) := by
    rw [hmF, hmG, ← Filter.map_map, ← Filter.map_map, hgerm]
  let U₀ := ex.target ∩ (f ∘ ex.symm) ⁻¹' c.source
  let V₀ := ey.target ∩ (g ∘ ey.symm) ⁻¹' c.source
  have hU₀ : U₀ ∈ 𝓝 A := by
    apply inter_mem (ex.open_target.mem_nhds hA)
    exact (hf.continuousAt.comp_of_eq (ex.symm.continuousAt hA) hex).preimage_mem_nhds
      (by simpa only [Function.comp_apply, hex] using c.open_source.mem_nhds hca)
  have hV₀ : V₀ ∈ 𝓝 B := by
    apply inter_mem (ey.open_target.mem_nhds hB)
    exact (hg.continuousAt.comp_of_eq (ey.symm.continuousAt hB) hey).preimage_mem_nhds
      (by simpa only [Function.comp_apply, hey] using c.open_source.mem_nhds hcb)
  obtain ⟨m, n, _, _, _, _, U, V, Ω, param,
    _, _, hU, _, _, hV, hΩ, hzero, han, hinj, _, _, hparam, _⟩ :=
    analyticAt_common_image_normalization_lift_everywhere F G A B hF hG hFn hGn
      hFG hmap U₀ V₀ hU₀ hV₀
  let ζ : {ζ : ℂ | ζ ^ m.gcd n = 1} := ⟨1, one_pow _⟩
  let O : Set ℂ := {z | (ζ, z) ∈ Ω}
  let q : ℂ → M × N := fun z => (ex.symm (param (ζ, z)).1, ey.symm (param (ζ, z)).2)
  have htarget {z : ℂ} (hz : z ∈ O) :
      (param (ζ, z)).1 ∈ U₀ ∧ (param (ζ, z)).2 ∈ V₀ :=
    ⟨hU (hparam hz).1, hV (hparam hz).2.1⟩
  refine ⟨q, O, hΩ.preimage (continuous_const.prodMk continuous_id), (hzero ζ).1, ?_, ?_, ?_, ?_⟩
  · simp only [q, (hzero ζ).2, hex, hey]
  · intro z hz
    have ht := htarget hz
    have hπ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω
        (fun z => param (ζ, z)) z := (han ζ z hz).contDiffAt.contMDiffAt
    exact (((contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a) ht.1.1).comp z
      ((contMDiffAt_prod_module_iff _).mp hπ).1).prodMk
      ((contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas b) ht.2.1).comp z
        ((contMDiffAt_prod_module_iff _).mp hπ).2)).contMDiffWithinAt
  · intro z hz w hw hzw
    apply hinj ζ hz hw
    exact Prod.ext
      (ex.symm.injOn (htarget hz).1.1 (htarget hw).1.1 (congrArg Prod.fst hzw))
      (ey.symm.injOn (htarget hz).2.1 (htarget hw).2.1 (congrArg Prod.snd hzw))
  · intro z hz
    exact c.injOn (htarget hz).1.2 (htarget hz).2.2 (hparam hz).2.2

