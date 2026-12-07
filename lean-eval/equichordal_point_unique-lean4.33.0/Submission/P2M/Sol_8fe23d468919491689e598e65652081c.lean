import Submission.P2M.Context_ffa6c330b9b94cde91330d2985eb0968
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_of_continuous_germ_of_analytic_comp
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
                                                                                       
                                                
                                                      

open Geometry.Equichordal Topology Filter Set Function IsManifold
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_8fe23d468919491689e598e65652081c.solution {X Y E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (p : Y → E) (q : X → Y)
    (hp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω p)
    (hnon : ∀ y, ¬ ∀ᶠ z in 𝓝 y, p z = p y)
    (hq : Continuous q)
    (hpq : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (p ∘ q)) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q := by
  intro x
  let e := chartAt ℂ x
  let d := chartAt ℂ (q x)
  let a := e x
  let b := d (q x)
  let G : ℂ → E := p ∘ d.symm
  let h : ℂ → ℂ := d ∘ q ∘ e.symm
  have hxe : x ∈ e.source := mem_chart_source ℂ x
  have hyd : q x ∈ d.source := mem_chart_source ℂ (q x)
  have hae : a ∈ e.target := e.map_source hxe
  have hbd : b ∈ d.target := d.map_source hyd
  have heax : e.symm a = x := e.left_inv hxe
  have hdby : d.symm b = q x := d.left_inv hyd
  have hab : h a = b := congrArg (d ∘ q) heax
  have hG : AnalyticAt ℂ G b := by
    have hgm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω G b :=
      (hp (q x)).comp_of_eq
        (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (q x)) hbd) hdby
    exact hgm.contDiffAt.analyticAt
  have hGn : ¬ ∀ᶠ z in 𝓝 b, G z = G b := by
    intro hc
    apply hnon (q x)
    have hc' : ∀ᶠ y in Filter.map d.symm (𝓝 b), p y = p (d.symm b) := hc
    rwa [d.symm.map_nhds_eq hbd, hdby] at hc'
  have hqe : ContinuousAt (q ∘ e.symm) a :=
    hq.continuousAt.comp (e.continuousAt_symm hae)
  have hnear : ∀ᶠ z in 𝓝 a, q (e.symm z) ∈ d.source := by
    apply hqe
    exact d.open_source.mem_nhds (by simpa only [Function.comp_apply, heax] using hyd)
  have hhc : ∀ᶠ z in 𝓝 a, ContinuousAt h z := by
    filter_upwards [e.open_target.mem_nhds hae, hnear] with z hz hzd
    exact ((d.continuousAt hzd).comp
      (hq.continuousAt : ContinuousAt q (e.symm z))).comp (e.continuousAt_symm hz)
  have hcomp : AnalyticAt ℂ (G ∘ h) a := by
    have hh : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω ((p ∘ q) ∘ e.symm) a :=
      (hpq x).comp_of_eq
        (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hae) heax
    apply hh.contDiffAt.analyticAt.congr
    filter_upwards [hnear] with z hz
    exact congrArg p (d.left_inv hz).symm
  have hhan : AnalyticAt ℂ h a :=
    analyticAt_of_continuous_germ_of_analytic_comp G h a
      (hab.symm ▸ hG) (hab.symm ▸ hGn) hhc hcomp
  have he : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hxe
  have hd : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω d.symm b :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (q x)) hbd
  have hl : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (d.symm ∘ h ∘ e) x :=
    hd.comp_of_eq (hhan.contDiffAt.contMDiffAt.comp x he) hab
  apply hl.congr_of_eventuallyEq
  have hqx : ∀ᶠ y in 𝓝 x, q y ∈ d.source := hq.continuousAt (d.open_source.mem_nhds hyd)
  filter_upwards [e.open_source.mem_nhds hxe, hqx] with y hy hqy
  change q y = d.symm (d (q (e.symm (e y))))
  rw [e.left_inv hy, d.left_inv hqy]

