import Submission.P2M.Context_2c32493b1500481fa7e70e35ac392f8d
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCoordinateRatios
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_analyticAt_chart
import Mathlib.Analysis.Analytic.Composition
                                                                      
                                                                         
                                            

open Geometry.Equichordal Set Filter Topology Function
open scoped Manifold ContDiff

set_option autoImplicit false

theorem _root_.P2M_Sol_d51ebc01bfb548f8b85dc6e1d061cb7d.solution {M N : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    (n : ℕ) (p : N → CP n) (hp : HasLocalHolomorphicProjectiveLifts n p)
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f) :
    HasLocalHolomorphicProjectiveLifts n (p ∘ f) := by
  intro a
  obtain ⟨V, hV, hVne, hVe⟩ := hp (f a)
  let ex := extChartAt 𝓘(ℂ, ℂ) a
  let ey := extChartAt 𝓘(ℂ, ℂ) (f a)
  let g : ℂ → ℂ := fun z => ey (f (ex.symm z))
  have hga : g (ex a) = ey (f a) := by
    simp only [g, ex.left_inv (mem_extChartAt_source a)]
  have hg : AnalyticAt ℂ g (ex a) := mdifferentiable_analyticAt_chart f hf a
  have hVat : AnalyticAt ℂ V (g (ex a)) := hga.symm ▸ hV
  refine ⟨V ∘ g, hVat.comp hg, ?_, ?_⟩
  · change V (g (ex a)) ≠ 0
    rw [hga]
    exact hVne
  · have ht : Tendsto g (𝓝 (ex a)) (𝓝 (ey (f a))) := by
      simpa only [hga] using hg.continuousAt.tendsto
    have hfy : ∀ᶠ z in 𝓝 (ex a), f (ex.symm z) ∈ ey.source := by
      have hex : Tendsto ex.symm (𝓝 (ex a)) (𝓝 a) := by
        have hh := continuousAt_extChartAt_symm (I := 𝓘(ℂ, ℂ)) a
        change Tendsto ex.symm (𝓝 (ex a)) (𝓝 (ex.symm (ex a))) at hh
        simpa only [ex.left_inv (mem_extChartAt_source a)] using hh
      apply (hf.continuous.continuousAt.tendsto.comp hex).eventually
      change (extChartAt 𝓘(ℂ, ℂ) (f a)).source ∈ 𝓝 (f a)
      rw [extChartAt_source]
      exact (chartAt ℂ (f a)).open_source.mem_nhds (mem_chart_source ℂ (f a))
    filter_upwards [ht.eventually hVe, hfy] with z hz hzf
    obtain ⟨hnz, heq⟩ := hz
    refine ⟨hnz, ?_⟩
    change p (f (ex.symm z)) = projectivizeVector n (V (g z)) hnz
    change p (ey.symm (ey (f (ex.symm z)))) = _ at heq
    rwa [ey.left_inv hzf] at heq

