import Submission.P2M.Context_ca48271dfa6545e3ae0c80dcd73f6240
import Submission.Theorems.Thm_Geometry_Equichordal_open_analytic_parameter_exists_primitive_chart
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_chart_of_open_analytic_parameter
import Submission.Theorems.Thm_Geometry_Equichordal_complex_manifold_of_primitive_projection_charts
                                                                                       
                                                                                    
                                                                                        

open Geometry.Equichordal Topology TopologicalSpace Filter Set
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_db1ca60d12cd4ca8807e300968ed125f.solution {I M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (U : I → Set ℂ) (hU : ∀ i, IsOpen (U i)) (f : I → ℂ → M)
    (hopen : ∀ i z, z ∈ U i → Filter.map (f i) (𝓝 z) = 𝓝 (f i z))
    (hcover : ∀ p : M, ∃ i z, z ∈ U i ∧ f i z = p)
    (k : M → M → E)
    (hkinj : ∀ p : M, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ InjOn (k p) W)
    (han : ∀ i z, z ∈ U i → AnalyticAt ℂ ((k (f i z)) ∘ f i) z)
    (hnon : ∀ i z, z ∈ U i → ¬ ∀ᶠ w in 𝓝 z, k (f i z) (f i w) = k (f i z) (f i z)) :
    ∃ a : ChartedSpace ℂ M,
      (letI := a; IsManifold 𝓘(ℂ, ℂ) ω M ∧
        (∀ p : M, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (k p) p) ∧
        ∀ i, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f i) (U i)) := by
  classical
  let J := Σ i, U i
  have hlocal : ∀ j : J, ∃ A : OpenPartialHomeomorph ℂ M,
      0 ∈ A.source ∧ A 0 = f j.1 j.2.1 ∧
      ∃ V : Set ℂ, IsOpen V ∧ j.2.1 ∈ V ∧ V ⊆ U j.1 ∧
        f j.1 '' V = A.target ∧ AnalyticOnNhd ℂ (A.symm ∘ f j.1) V := by
    intro j
    obtain ⟨W, hW, hpW, hkW⟩ := hkinj (f j.1 j.2.1)
    obtain ⟨A, hA0, hAc, _, _, _, V, hV, hzV, hVU, hVA, hVparam⟩ :=
      open_analytic_parameter_exists_primitive_chart (f j.1) (k (f j.1 j.2.1))
        j.2.1 (U j.1) (hU j.1) j.2.2 (hopen j.1) W hW hpW hkW
          (han j.1 j.2.1 j.2.2) (hnon j.1 j.2.1 j.2.2)
    exact ⟨A, hA0, hAc, V, hV, hzV, hVU, hVA, hVparam⟩
  choose A hA0 hAc V hV hzV hVU hVA hVparam using hlocal
  have hAcover : ∀ p : M, ∃ j : J, p ∈ (A j).target := by
    intro p
    obtain ⟨i, z, hz, hzp⟩ := hcover p
    let j : J := ⟨i, ⟨z, hz⟩⟩
    refine ⟨j, ?_⟩
    rw [← hzp, ← hAc j]
    exact (A j).map_source (hA0 j)
  have hAanalytic : ∀ j t, t ∈ (A j).source →
      AnalyticAt ℂ ((k (A j t)) ∘ A j) t := by
    intro j t ht
    have him : A j t ∈ f j.1 '' V j := by
      rw [hVA j]
      exact (A j).map_source ht
    obtain ⟨z, hz, hzt⟩ := him
    have hztarget : f j.1 z ∈ (A j).target := by
      rw [hzt]
      exact (A j).map_source ht
    have hcomp : AnalyticAt ℂ ((k (A j t)) ∘ f j.1) z := by
      rw [← hzt]
      exact han j.1 z (hVU j hz)
    have ha := analyticAt_chart_of_open_analytic_parameter (A j) (f j.1)
      (k (A j t)) z hztarget (hopen j.1 z (hVU j hz)) (hVparam j z hz) hcomp
    simpa only [hzt, (A j).left_inv ht] using ha
  obtain ⟨_, a, hatlas, hman, hk⟩ :=
    complex_manifold_of_primitive_projection_charts A hAcover k hkinj hAanalytic
  refine ⟨a, ?_⟩
  letI := a
  letI := hman
  refine ⟨hman, hk, ?_⟩
  intro i z hz
  let j : J := ⟨i, ⟨z, hz⟩⟩
  have hmem : (A j).symm ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω M := by
    apply StructureGroupoid.subset_maximalAtlas
    rw [show atlas ℂ M = _ from hatlas]
    exact ⟨j, rfl⟩
  have hinverse : (A j).symm (f i z) = 0 := by
    rw [← hAc j]
    exact (A j).left_inv (hA0 j)
  have hparam : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ((A j).symm ∘ f i) z :=
    (hVparam j z (hzV j)).contDiffAt.contMDiffAt
  have hchart : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (A j) 0 :=
    contMDiffAt_symm_of_mem_maximalAtlas hmem (hA0 j)
  have heq : ((A j) ∘ (A j).symm ∘ f i) =ᶠ[𝓝 z] f i := by
    filter_upwards [(hV j).mem_nhds (hzV j)] with w hw
    change A j ((A j).symm (f i w)) = f i w
    apply (A j).right_inv
    rw [← hVA j]
    exact ⟨w, hw, rfl⟩
  exact ((hchart.comp_of_eq hparam hinverse).congr_of_eventuallyEq heq.symm).contMDiffWithinAt

