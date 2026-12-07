import Submission.P2M.Context_7504de8091bf4b06b9efbea0705241ef
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
                                                
                                              
                                                         

open Topology Filter Set IsManifold
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_bd33805bfd154288a86181677d35c71d.solution {X Y E : Type*}
    [TopologicalSpace X] [PreconnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y]
    (f g : X → Y)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (x₀ : X) (hseed : f =ᶠ[𝓝 x₀] g) : f = g := by
  let S : Set X := {x | f =ᶠ[𝓝 x] g}
  have hSo : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hclosed : closure S ∩ univ ⊆ S := by
    rintro x ⟨hx, _⟩
    by_contra hxS
    have hxeq : f x = g x := by
      exact (isClosed_eq hf.continuous hg.continuous).closure_subset
        (closure_mono (fun y hy => Filter.EventuallyEq.eq_of_nhds hy) hx)
    let e := (chartAt ℂ x).symm
    let a := e.symm x
    let c := chartAt E (f x)
    have hex : x ∈ e.target := mem_chart_source ℂ x
    have hea : e a = x := e.right_inv hex
    have hec : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e a :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x)
        (e.map_target hex)
    have hcf : f x ∈ c.source := mem_chart_source E (f x)
    have hcg : g x ∈ c.source := hxeq ▸ hcf
    have hcc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c (f x) :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (f x)) hcf
    have hcg' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c (g x) := hxeq ▸ hcc
    have hfa : AnalyticAt ℂ (c ∘ f ∘ e) a :=
      (hcc.comp_of_eq ((hf x).comp_of_eq hec hea) (congrArg f hea)).contDiffAt.analyticAt
    have hga : AnalyticAt ℂ (c ∘ g ∘ e) a :=
      (hcg'.comp_of_eq ((hg x).comp_of_eq hec hea) (congrArg g hea)).contDiffAt.analyticAt
    have hfreq : ∃ᶠ z in 𝓝 a, e z ∈ S := by
      have h := mem_closure_iff_frequently.mp hx
      rw [← hea, ← e.map_nhds_eq (e.map_target hex)] at h
      exact h
    have hmeet : ∃ᶠ z in 𝓝[≠] a, (c ∘ f ∘ e) z = (c ∘ g ∘ e) z := by
      rw [nhdsWithin, frequently_inf_principal]
      apply hfreq.mono
      intro z hz
      have hzeq : f (e z) = g (e z) :=
        (show f =ᶠ[𝓝 (e z)] g from hz).eq_of_nhds
      refine ⟨?_, congrArg c hzeq⟩
      intro hza
      change z = a at hza
      subst z
      exact hxS (hea ▸ hz)
    have hcoord := (hfa.frequently_eq_iff_eventually_eq hga).mp hmeet
    have hlocal : ∀ᶠ z in 𝓝 a, f (e z) = g (e z) := by
      have hfc := hf.continuous.continuousAt.comp (e.continuousAt (e.map_target hex))
      have hgc := hg.continuous.continuousAt.comp (e.continuousAt (e.map_target hex))
      have hff : ∀ᶠ z in 𝓝 a, f (e z) ∈ c.source :=
        hfc.preimage_mem_nhds (by
          simpa only [Function.comp_apply, e.right_inv hex] using c.open_source.mem_nhds hcf)
      have hgg : ∀ᶠ z in 𝓝 a, g (e z) ∈ c.source :=
        hgc.preimage_mem_nhds (by
          simpa only [Function.comp_apply, e.right_inv hex] using c.open_source.mem_nhds hcg)
      filter_upwards [hcoord, hff, hgg] with z hz hzf hzg
      exact c.injOn hzf hzg hz
    apply hxS
    change f =ᶠ[𝓝 x] g
    rw [← hea, ← e.map_nhds_eq (e.map_target hex)]
    exact hlocal
  have hall : (univ : Set X) ⊆ S :=
    isPreconnected_univ.subset_of_closure_inter_subset hSo
      ⟨x₀, mem_univ _, hseed⟩ hclosed
  funext x
  exact Filter.EventuallyEq.eq_of_nhds (hall (mem_univ x))

