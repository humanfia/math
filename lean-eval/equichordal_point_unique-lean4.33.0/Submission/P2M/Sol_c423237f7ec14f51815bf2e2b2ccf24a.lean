import Submission.P2M.Context_f53e51e1ccaf4f86b3ebda4080343831
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_chart_of_open_analytic_parameter
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Maps.OpenQuotient
                                                                                    
                                                
                                         

open Geometry.Equichordal Topology Filter Set
open IsManifold
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_c423237f7ec14f51815bf2e2b2ccf24a.solution {X Y M E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ, ℂ) ω X] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    (q : X → Y) (hq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q)
    (hopen : IsOpenQuotientMap q)
    (g : X → M) (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hker : ∀ x y, q x = q y → g x = g y) :
    ∃! h : Y → M, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω h ∧ h ∘ q = g := by
  classical
  obtain ⟨r, hr⟩ := hopen.surjective.hasRightInverse
  let h : Y → M := g ∘ r
  have hfactor : h ∘ q = g := by
    funext x
    exact hker (r (q x)) x (hr (q x))
  have hcont : Continuous h := hopen.isQuotientMap.continuous_iff.mpr
    (hfactor.symm ▸ hg.continuous)
  have hhol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω h := by
    intro p
    obtain ⟨x, hxp⟩ := hopen.surjective p
    let S := (chartAt ℂ x).symm
    let A := (chartAt ℂ p).symm
    let a := (chartAt ℂ x) x
    let F : ℂ → Y := q ∘ S
    let C := chartAt E (h p)
    have hpC : h p ∈ C.source := mem_chart_source E (h p)
    have hgxh : g x = h p := by
      exact (congrFun hfactor x).symm.trans (congrArg h hxp)
    have hCc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω C (h p) :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (h p)) hpC
    have hxs : x ∈ S.target := mem_chart_source ℂ x
    have has : a ∈ S.source := S.map_target hxs
    have hSa : S a = x := S.right_inv hxs
    have hpA : p ∈ A.target := mem_chart_source ℂ p
    have hFa : F a = p := by
      change q (S a) = p
      rw [hSa, hxp]
    have hsc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω S a :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) has
    have hAc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω A.symm p :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hpA
    have hFc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F a :=
      (hq x).comp_of_eq hsc hSa
    have hparam : AnalyticAt ℂ (A.symm ∘ F) a :=
      (hAc.comp_of_eq hFc hFa).contDiffAt.analyticAt
    have hFopen : Filter.map F (𝓝 a) = 𝓝 (F a) := by
      rw [show F = q ∘ S from rfl, ← Filter.map_map, S.map_nhds_eq has,
        hopen.map_nhds_eq]
      rfl
    have hgcomp : AnalyticAt ℂ ((C ∘ h) ∘ F) a := by
      have heq : (C ∘ h) ∘ F = C ∘ g ∘ S := by
        funext z
        exact congrArg C (congrFun hfactor (S z))
      rw [heq]
      have hgS := (hg x).comp_of_eq hsc hSa
      exact (hCc.comp_of_eq hgS ((congrArg g hSa).trans hgxh)).contDiffAt.analyticAt
    have hhA := analyticAt_chart_of_open_analytic_parameter A F (C ∘ h) a
      (hFa.symm ▸ hpA) hFopen hparam hgcomp
    rw [hFa] at hhA
    have hcoord : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (C ∘ h) p := by
      have heq : ((C ∘ h) ∘ A ∘ A.symm) =ᶠ[𝓝 p] C ∘ h := by
        filter_upwards [A.open_target.mem_nhds hpA] with y hy
        simp only [Function.comp_apply, A.right_inv hy]
      exact (hhA.contDiffAt.contMDiffAt.comp p hAc).congr_of_eventuallyEq heq.symm
    have hback : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω C.symm (C (h p)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (h p))
        (C.map_source hpC)
    have heq : (C.symm ∘ C ∘ h) =ᶠ[𝓝 p] h := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds
        (C.open_source.mem_nhds hpC)] with y hy
      exact C.left_inv hy
    exact (hback.comp p hcoord).congr_of_eventuallyEq heq.symm
  refine ⟨h, ⟨hhol, hfactor⟩, ?_⟩
  intro h' hh'
  funext p
  obtain ⟨x, rfl⟩ := hopen.surjective p
  exact (congrFun hh'.2 x).trans (congrFun hfactor x).symm

