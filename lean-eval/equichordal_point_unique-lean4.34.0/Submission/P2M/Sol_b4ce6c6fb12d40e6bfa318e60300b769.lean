import Submission.P2M.Context_a3f9b8b981984f6894df390644f074c5
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
                                                
                                                      
                                              
                                     

open Topology Filter Set IsManifold
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_b4ce6c6fb12d40e6bfa318e60300b769.solution {Y E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y]
    (f g : ℂ → Y) (a : ℂ)
    (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f a)
    (hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g a) :
    (f =ᶠ[𝓝 a] g) ∨ ∀ᶠ z in 𝓝[≠] a, f z ≠ g z := by
  by_cases ha : f a = g a
  · let c := chartAt E (f a)
    have hcf : f a ∈ c.source := mem_chart_source E (f a)
    have hcg : g a ∈ c.source := ha ▸ hcf
    have hca : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c (f a) :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (f a)) hcf
    have hcb : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c (g a) := ha ▸ hca
    have hfa : AnalyticAt ℂ (c ∘ f) a := (hca.comp a hf).contDiffAt.analyticAt
    have hga : AnalyticAt ℂ (c ∘ g) a := (hcb.comp a hg).contDiffAt.analyticAt
    rcases hfa.eventually_eq_or_eventually_ne hga with h | h
    · left
      have hff := hf.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hcf)
      have hgg := hg.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hcg)
      filter_upwards [h, hff, hgg] with z hz hzf hzg
      exact c.injOn hzf hzg hz
    · right
      filter_upwards [h] with z hz heq
      exact hz (congrArg c heq)
  · right
    exact ((hf.continuousAt.ne_iff_eventually_ne hg.continuousAt).mp ha).filter_mono
      nhdsWithin_le_nhds

