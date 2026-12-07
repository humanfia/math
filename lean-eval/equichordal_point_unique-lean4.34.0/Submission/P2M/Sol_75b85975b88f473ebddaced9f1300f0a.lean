import Submission.P2M.Context_ea368935c42c4d24aed36632d6e9fdb4
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.RemovableSingularity
                                                
                                                      
                                                    

open Filter Topology Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_75b85975b88f473ebddaced9f1300f0a.solution {M N E : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ω N]
    (f : M → N) (a : M)
    (hf : ∀ᶠ z in 𝓝[≠] a, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f z)
    (hc : ContinuousAt f a) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f a := by
  let e := chartAt ℂ a
  let d := chartAt E (f a)
  have ha : a ∈ e.source := mem_chart_source ℂ a
  have hfa : f a ∈ d.source := mem_chart_source E (f a)
  have hea : e a ∈ e.target := e.map_source ha
  have heT : Tendsto e.symm (𝓝 (e a)) (𝓝 a) := e.tendsto_symm ha
  have heNE : Tendsto e.symm (𝓝[≠] (e a)) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨heT.mono_left nhdsWithin_le_nhds, ?_⟩
    simpa only [e.left_inv ha, mem_compl_iff, mem_singleton_iff] using
      e.symm.eventually_ne_nhdsWithin hea
  let k : ℂ → E := d ∘ f ∘ e.symm
  have hkc : ContinuousAt k (e a) := by
    have ht : Tendsto k (𝓝 (e a)) (𝓝 (d (f a))) :=
      (d.continuousAt hfa).tendsto.comp (hc.tendsto.comp heT)
    simpa only [ContinuousAt, k, Function.comp_apply, e.left_inv ha] using ht
  have hdsource : ∀ᶠ z in 𝓝[≠] (e a), f (e.symm z) ∈ d.source :=
    ((hc.tendsto.comp heT).eventually (d.open_source.mem_nhds hfa)).filter_mono
      nhdsWithin_le_nhds
  have hks : ∀ᶠ z in 𝓝[≠] (e a), DifferentiableAt ℂ k z := by
    filter_upwards [heNE.eventually hf, hdsource,
      (mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds hea))] with z hz hdz hez
    have hehol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm z :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) hez
    have hdhol : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω d (f (e.symm z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f a)) hdz
    exact (contMDiffAt_iff_contDiffAt.mp (hdhol.comp z (hz.comp z hehol))).differentiableAt
      (by simp)
  have hka := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hks hkc
  apply contMDiffAt_iff.mpr
  refine ⟨hc, ?_⟩
  simpa [extChartAt, OpenPartialHomeomorph.extend, k, d, e] using
    (hka.contDiffAt (n := ω)).contDiffWithinAt

