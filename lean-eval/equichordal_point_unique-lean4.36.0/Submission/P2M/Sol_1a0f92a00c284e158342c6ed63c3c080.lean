import Submission.P2M.Context_8e2159e8d0a34de5941bca488b57bcb4
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_curve_germs_eq_or_isolated
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
                                                                               
                                                
                                                      

open Geometry.Equichordal Topology Filter Set Function IsManifold
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_1a0f92a00c284e158342c6ed63c3c080.solution {ι X Y E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : X → E) (g : Y → E) (a : X) (b : Y)
    (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f a)
    (hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g b)
    (hfn : ¬ ∀ᶠ x in 𝓝 a, f x = f a)
    (hgn : ¬ ∀ᶠ y in 𝓝 b, g y = g b)
    (l : Filter ι) [NeBot l] (u : ι → X) (v : ι → Y)
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (heq : ∀ᶠ i in l, f (u i) = g (v i))
    (hne : ∃ᶠ i in l, u i ≠ a) :
    f a = g b ∧ Filter.map f (𝓝 a) = Filter.map g (𝓝 b) := by
  have hbase : f a = g b := tendsto_nhds_unique
    (hf.continuousAt.tendsto.comp hu)
    ((hg.continuousAt.tendsto.comp hv).congr' (Filter.EventuallyEq.symm heq))
  refine ⟨hbase, ?_⟩
  let e := chartAt ℂ a
  let d := chartAt ℂ b
  let A := e a
  let B := d b
  let F : ℂ → E := f ∘ e.symm
  let G : ℂ → E := g ∘ d.symm
  have hae : a ∈ e.source := mem_chart_source ℂ a
  have hbd : b ∈ d.source := mem_chart_source ℂ b
  have hA : A ∈ e.target := e.map_source hae
  have hB : B ∈ d.target := d.map_source hbd
  have hea : e.symm A = a := e.left_inv hae
  have hdb : d.symm B = b := d.left_inv hbd
  have hF : AnalyticAt ℂ F A := by
    exact (hf.comp_of_eq
      (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a) hA)
      hea).contDiffAt.analyticAt
  have hG : AnalyticAt ℂ G B := by
    exact (hg.comp_of_eq
      (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas b) hB)
      hdb).contDiffAt.analyticAt
  have hFn : ¬ ∀ᶠ z in 𝓝 A, F z = F A := by
    intro h
    apply hfn
    have h' : ∀ᶠ x in Filter.map e.symm (𝓝 A), f x = f (e.symm A) := h
    rwa [e.symm.map_nhds_eq hA, hea] at h'
  have hGn : ¬ ∀ᶠ z in 𝓝 B, G z = G B := by
    intro h
    apply hgn
    have h' : ∀ᶠ y in Filter.map d.symm (𝓝 B), g y = g (d.symm B) := h
    rwa [d.symm.map_nhds_eq hB, hdb] at h'
  have hFG : F A = G B := by simpa only [F, G, comp_apply, hea, hdb] using hbase
  rcases holomorphic_curve_germs_eq_or_isolated F G A B hF hG hFn hGn hFG with h | h
  · have hmF : Filter.map F (𝓝 A) = Filter.map f (𝓝 a) := by
      change Filter.map (f ∘ e.symm) (𝓝 A) = _
      rw [← Filter.map_map, e.symm.map_nhds_eq hA, hea]
    have hmG : Filter.map G (𝓝 B) = Filter.map g (𝓝 b) := by
      change Filter.map (g ∘ d.symm) (𝓝 B) = _
      rw [← Filter.map_map, d.symm.map_nhds_eq hB, hdb]
    exact hmF.symm.trans (h.trans hmG)
  · obtain ⟨U, V, hU, hAU, hV, hBV, hiso⟩ := h
    have hu' : Tendsto (fun i => e (u i)) l (𝓝 A) :=
      (e.continuousAt hae).tendsto.comp hu
    have hv' : Tendsto (fun i => d (v i)) l (𝓝 B) :=
      (d.continuousAt hbd).tendsto.comp hv
    have hevent : ∀ᶠ i in l, u i = a := by
      filter_upwards [hu'.eventually (hU.mem_nhds hAU),
        hv'.eventually (hV.mem_nhds hBV), hu.eventually (e.open_source.mem_nhds hae),
        hv.eventually (d.open_source.mem_nhds hbd), heq] with i hiU hiV hiE hiD hi
      have hmatch : F (e (u i)) = G (d (v i)) := by
        simpa only [F, G, comp_apply, e.left_inv hiE, d.left_inv hiD] using hi
      exact e.injOn hiE hae ((hiso _ hiU _ hiV).mp hmatch).1
    obtain ⟨i, hi, hi'⟩ := (hne.and_eventually hevent).exists
    exact (hi hi').elim

