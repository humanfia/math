import Submission.P2M.Context_28afacafb6be4dcfbb8b61839aaa798f
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_openPartialHomeomorph_inverse
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
                                                                                 
                                                

open Geometry.Equichordal Filter Set
open scoped Topology Manifold ContDiff

theorem _root_.P2M_Sol_bdef3d79581947079be12ebef3debdaf.solution {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [IsManifold 𝓘(ℂ, ℂ) ω N]
    (e : OpenPartialHomeomorph M N)
    (he : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e e.source) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm e.target := by
  intro y hy
  let x := e.symm y
  let cx := chartAt ℂ x
  let cy := chartAt ℂ y
  let c : OpenPartialHomeomorph ℂ ℂ := cx.symm.trans (e.trans cy)
  have hx : x ∈ e.source := e.map_target hy
  have hxy : e x = y := e.right_inv hy
  have hcx : cx x ∈ cx.target := cx.map_source (mem_chart_source ℂ x)
  have hcsource : cx x ∈ c.source := by
    change cx x ∈ cx.target ∧ cx.symm (cx x) ∈ e.source ∩ e ⁻¹' cy.source
    rw [cx.left_inv (mem_chart_source ℂ x)]
    refine ⟨hcx, hx, ?_⟩
    change e x ∈ cy.source
    rw [hxy]
    exact mem_chart_source ℂ y
  have hccenter : c (cx x) = cy y := by
    change cy (e (cx.symm (cx x))) = cy y
    rw [cx.left_inv (mem_chart_source ℂ x), hxy]
  have hca : AnalyticAt ℂ c (cx x) := by
    have h₁ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω cx.symm (cx x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hcx
    have h₂ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (e ∘ cx.symm) (cx x) :=
      (he.contMDiffAt (e.open_source.mem_nhds hx)).comp_of_eq h₁
        (cx.left_inv (mem_chart_source ℂ x))
    have h₃ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω cy y :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y)
        (mem_chart_source ℂ y)
    have h₄ := h₃.comp_of_eq h₂
      (show (e ∘ cx.symm) (cx x) = y by
        rw [Function.comp_apply, cx.left_inv (mem_chart_source ℂ x), hxy])
    exact h₄.contDiffAt.analyticAt
  have hi := (analyticAt_openPartialHomeomorph_inverse c (cx x) hcsource hca).1
  rw [hccenter] at hi
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_iff_of_mem_source (I := 𝓘(ℂ, ℂ))
    (mem_chart_source ℂ y) (mem_chart_source ℂ x)).mpr
  refine ⟨e.symm.continuousAt hy, ?_⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  exact hi.contDiffAt

