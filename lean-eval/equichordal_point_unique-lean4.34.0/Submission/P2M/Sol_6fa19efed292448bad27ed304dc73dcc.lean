import Submission.P2M.Context_26e22a28017a4619ab9c1a58f70e299d
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_equalizer_germ_nonconstant_projections
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_analyticAt_chart
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_isOpenMap_and_discrete_fibers
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
                                                                                        
                                                                         
                                                                                      
                                                      

open Geometry.Equichordal Set Filter Topology
open scoped Manifold

private theorem nonconstant_inverse_chart {X E : Type*} [TopologicalSpace X]
    (f : X → E) (e : OpenPartialHomeomorph X ℂ) {z : ℂ} (hz : z ∈ e.target)
    (hn : ¬ ∀ᶠ x in 𝓝 (e.symm z), f x = f (e.symm z)) :
    ¬ ∀ᶠ w in 𝓝 z, (f ∘ e.symm) w = (f ∘ e.symm) z := by
  intro h
  apply hn
  have h' : {x | f x = f (e.symm z)} ∈ Filter.map e.symm (𝓝 z) := h
  rwa [e.symm.map_nhds_eq hz] at h'

theorem _root_.P2M_Sol_6fa19efed292448bad27ed304dc73dcc.solution {E X Y Z : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) 1 X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) 1 Y]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ, ℂ) 1 Z]
    (f : X → E) (g : Y → E) (F : Z → X × Y)
    (hF : MDifferentiable 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) F)
    (hFn : ∀ z, ¬ ∀ᶠ w in 𝓝 z, F w = F z)
    (hfn : ∀ z, ¬ ∀ᶠ x in 𝓝 (F z).1, f x = f (F z).1)
    (hgn : ∀ z, ¬ ∀ᶠ y in 𝓝 (F z).2, g y = g (F z).2)
    (hrel : ∀ z, f (F z).1 = g (F z).2) :
    (IsOpenMap (fun z => (F z).1) ∧
      ∀ x : X, IsDiscrete ((fun z => (F z).1) ⁻¹' {x})) ∧
    (IsOpenMap (fun z => (F z).2) ∧
      ∀ y : Y, IsDiscrete ((fun z => (F z).2) ⁻¹' {y})) ∧
    ∀ z,
      (¬ ∀ᶠ w in 𝓝 z, (F w).1 = (F z).1) ∧
      (¬ ∀ᶠ w in 𝓝 z, (F w).2 = (F z).2) ∧
      (¬ ∀ᶠ w in 𝓝 z, f (F w).1 = f (F z).1) ∧
      Filter.map f (𝓝 (F z).1) = Filter.map g (𝓝 (F z).2) := by
  have hF₁ := hF.fst
  have hF₂ := hF.snd
  have hpure (z : Z) :
      (¬ ∀ᶠ w in 𝓝 z, (F w).1 = (F z).1) ∧
      (¬ ∀ᶠ w in 𝓝 z, (F w).2 = (F z).2) ∧
      Filter.map f (𝓝 (F z).1) = Filter.map g (𝓝 (F z).2) := by
    let ez := chartAt ℂ z
    let ex := chartAt ℂ (F z).1
    let ey := chartAt ℂ (F z).2
    let e : OpenPartialHomeomorph (X × Y) (ℂ × ℂ) := ex.prod ey
    let q : ℂ → ℂ × ℂ := fun w => e (F (ez.symm w))
    let fc : ℂ → E := f ∘ ex.symm
    let gc : ℂ → E := g ∘ ey.symm
    have hz : z ∈ ez.source := mem_chart_source ℂ z
    have hx : (F z).1 ∈ ex.source := mem_chart_source ℂ (F z).1
    have hy : (F z).2 ∈ ey.source := mem_chart_source ℂ (F z).2
    have hq0 : q (ez z) = e (F z) := by simp only [q, ez.left_inv hz]
    have hq : AnalyticAt ℂ q (ez z) :=
      (mdifferentiable_analyticAt_chart _ hF₁ z).prod
        (mdifferentiable_analyticAt_chart _ hF₂ z)
    have hcont : Tendsto (F ∘ ez.symm) (𝓝 (ez z)) (𝓝 (F z)) := by
      simpa only [Function.comp_apply, ez.left_inv hz] using
        (hF.continuous.continuousAt.comp (ez.symm.continuousAt (ez.map_source hz))).tendsto
    have hback : ∀ᶠ w in 𝓝 (ez z), e.symm (q w) = F (ez.symm w) := by
      filter_upwards [hcont.eventually (e.open_source.mem_nhds ⟨hx, hy⟩)] with w hw
      exact e.left_inv hw
    have hqn : ¬ ∀ᶠ w in 𝓝 (ez z), q w = q (ez z) := by
      intro hc
      have he : ∀ᶠ w in 𝓝 (ez z), F (ez.symm w) = F z := by
        filter_upwards [hback, hc] with w hw hcw
        rw [← hw, hcw, hq0, e.left_inv ⟨hx, hy⟩]
      have he' : {w | F w = F z} ∈ Filter.map ez.symm (𝓝 (ez z)) := he
      rw [ez.symm_map_nhds_eq hz] at he'
      exact hFn z he'
    have hfc : ¬ ∀ᶠ w in 𝓝 (q (ez z)).1, fc w = fc (q (ez z)).1 := by
      rw [hq0]
      apply nonconstant_inverse_chart f ex (ex.map_source hx)
      simpa only [ex.left_inv hx] using hfn z
    have hgc : ¬ ∀ᶠ w in 𝓝 (q (ez z)).2, gc w = gc (q (ez z)).2 := by
      rw [hq0]
      apply nonconstant_inverse_chart g ey (ey.map_source hy)
      simpa only [ey.left_inv hy] using hgn z
    have hqc : ∀ᶠ w in 𝓝 (ez z), fc (q w).1 = gc (q w).2 := by
      filter_upwards [hback] with w hw
      change f (e.symm (q w)).1 = g (e.symm (q w)).2
      rw [hw]
      exact hrel _
    obtain ⟨hqn₁, hqn₂, heq⟩ :=
      analytic_equalizer_germ_nonconstant_projections fc gc q (ez z) hq hfc hgc hqn hqc
    have hes : Tendsto ez.symm (𝓝 (ez z)) (𝓝 z) := by
      simpa only [ez.left_inv hz] using (ez.symm.continuousAt (ez.map_source hz)).tendsto
    refine ⟨?_, ?_, ?_⟩
    · intro hc
      apply hqn₁
      filter_upwards [hes.eventually hc] with w hw
      change ex (F (ez.symm w)).1 = ex (F (ez.symm (ez z))).1
      rw [hw, ez.left_inv hz]
    · intro hc
      apply hqn₂
      filter_upwards [hes.eventually hc] with w hw
      change ey (F (ez.symm w)).2 = ey (F (ez.symm (ez z))).2
      rw [hw, ez.left_inv hz]
    · rw [hq0] at heq
      change Filter.map (f ∘ ex.symm) (𝓝 (ex (F z).1)) =
        Filter.map (g ∘ ey.symm) (𝓝 (ey (F z).2)) at heq
      rwa [← Filter.map_map, ← Filter.map_map,
        ex.symm_map_nhds_eq hx, ey.symm_map_nhds_eq hy] at heq
  obtain ⟨hopen₁, hdisc₁⟩ := mdifferentiable_isOpenMap_and_discrete_fibers _ hF₁
    (fun z => (hpure z).1)
  obtain ⟨hopen₂, hdisc₂⟩ := mdifferentiable_isOpenMap_and_discrete_fibers _ hF₂
    (fun z => (hpure z).2.1)
  refine ⟨⟨hopen₁, hdisc₁⟩, ⟨hopen₂, hdisc₂⟩, fun z =>
    ⟨(hpure z).1, (hpure z).2.1, ?_, (hpure z).2.2⟩⟩
  intro hc
  apply hfn z
  have hc' : {x | f x = f (F z).1} ∈ Filter.map (fun w => (F w).1) (𝓝 z) := hc
  rwa [hopen₁.map_nhds_eq hF₁.continuous.continuousAt] at hc'

