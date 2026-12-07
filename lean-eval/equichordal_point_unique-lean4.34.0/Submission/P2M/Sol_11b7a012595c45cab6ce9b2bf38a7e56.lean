import Submission.P2M.Context_5dd3e85a39e04d92b777203893722545
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_image_germ_exists_open_lift_in_chart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
                                                                  
                                                                                      
                                                
                                                      

open Geometry.Equichordal
open Topology Filter Metric Set Function IsManifold
open scoped Manifold ContDiff

private theorem coordinate_analytic {M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [ChartedSpace E M] (F : ℂ → M) (a : ℂ)
    (hF : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F a) :
    AnalyticAt ℂ ((chartAt E (F a)) ∘ F) a := by
  have h := (contMDiffAt_iff_target.mp hF).2
  have h' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω ((chartAt E (F a)) ∘ F) a := by
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using h
  exact h'.contDiffAt.analyticAt

private theorem chart_pointed_germ {X M : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] (f : X → M) (x : X) :
    pointedImageGerm (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) =
      pointedImageGerm f x := by
  have hx := mem_chart_source ℂ x
  apply Prod.ext
  · exact congrArg f ((chartAt ℂ x).left_inv hx)
  · change Filter.map (f ∘ (chartAt ℂ x).symm) (𝓝 (chartAt ℂ x x)) = _
    rw [← Filter.map_map, (chartAt ℂ x).symm.map_nhds_eq ((chartAt ℂ x).map_source hx),
      (chartAt ℂ x).left_inv hx]
    rfl

theorem _root_.P2M_Sol_11b7a012595c45cab6ce9b2bf38a7e56.solution {X Y M E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    (f : X → M) (p : Y → M)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω p)
    (hpinj : ∀ y, ∃ V ∈ 𝓝 y, InjOn p V)
    (hsep : Injective (pointedImageGerm p))
    (hrep : ∀ x, ∃ y, pointedImageGerm f x = pointedImageGerm p y) :
    ∃ q : X → Y,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q ∧ IsOpenMap q ∧ p ∘ q = f ∧
      (∀ x, pointedImageGerm p (q x) = pointedImageGerm f x) ∧
      (∀ k : X → Y, (∀ x, pointedImageGerm p (k x) = pointedImageGerm f x) → k = q) ∧
      ∀ k : X → Y, Continuous k → IsOpenMap k → p ∘ k = f → k = q := by
  classical
  choose q hq using hrep
  have hlocal : ∀ x, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q x ∧
      Filter.map q (𝓝 x) = 𝓝 (q x) := by
    intro x
    let e := chartAt ℂ x
    let d := chartAt ℂ (q x)
    let a := e x
    let b := d (q x)
    let F := f ∘ e.symm
    let G := p ∘ d.symm
    have hxe : x ∈ e.source := mem_chart_source ℂ x
    have hyd : q x ∈ d.source := mem_chart_source ℂ (q x)
    have hae : a ∈ e.target := e.map_source hxe
    have hbd : b ∈ d.target := d.map_source hyd
    have heax : e.symm a = x := e.left_inv hxe
    have hdby : d.symm b = q x := d.left_inv hyd
    have hFa : F a = f x := congrArg f heax
    have hGb : G b = p (q x) := congrArg p hdby
    have hFaGb : F a = G b := hFa.trans ((congrArg Prod.fst (hq x)).trans hGb.symm)
    have hF : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F a :=
      (hf x).comp_of_eq
        (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hae) heax
    have hG : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω G b :=
      (hp (q x)).comp_of_eq
        (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (q x)) hbd) hdby
    have hFG : Filter.map F (𝓝 a) = Filter.map G (𝓝 b) :=
      congrArg Prod.snd ((chart_pointed_germ f x).trans
        ((hq x).trans (chart_pointed_germ p (q x)).symm))
    obtain ⟨V, hV, hVp⟩ := hpinj (q x)
    let W := d.target ∩ d.symm ⁻¹' V
    have hW : W ∈ 𝓝 b := inter_mem (d.open_target.mem_nhds hbd)
      (d.continuousAt_symm hbd (hdby.symm ▸ hV))
    have hWG : InjOn G W := by
      intro z hz w hw heq
      exact d.symm.injOn hz.1 hw.1 (hVp hz.2 hw.2 heq)
    -- A represented germ cannot be constant: the primitive target parameter has no isolated points.
    have hnon : ¬ ∀ᶠ z in 𝓝 a, F z = F a := by
      intro hconst
      have hconstG : ∀ᶠ z in 𝓝 b, G z = G b := by
        have h' : ∀ᶠ v in Filter.map F (𝓝 a), v = F a := hconst
        rw [hFG, hFaGb] at h'
        exact h'
      have hsingle : {b} ∈ 𝓝 b := by
        filter_upwards [hW, hconstG] with z hz heq
        exact hWG hz (mem_of_mem_nhds hW) heq
      exact not_isOpen_singleton b (isOpen_iff_mem_nhds.mpr (by
        intro z hz
        rcases mem_singleton_iff.mp hz with rfl
        exact hsingle))
    let c := chartAt E (F a)
    have hc : F a ∈ c.source := mem_chart_source E (F a)
    have hcoordG : AnalyticAt ℂ (c ∘ G) b := by
      simpa only [c, hFaGb] using coordinate_analytic G b hG
    obtain ⟨r, hr, h, hrd, hab, hhan, hhW, hfac, hopen, hfilters, _⟩ :=
      analytic_image_germ_exists_open_lift_in_chart F G a b c hc
        hF.continuousAt hG.continuousAt (coordinate_analytic F a hF) hcoordG hnon
        e.target W (e.open_target.mem_nhds hae) hW hWG hFaGb hFG.le
    let l : X → Y := d.symm ∘ h ∘ e
    have hnear : q =ᶠ[𝓝 x] l := by
      have hball : ∀ᶠ w in 𝓝 x, e w ∈ ball a r :=
        e.continuousAt hxe (ball_mem_nhds a hr)
      filter_upwards [e.open_source.mem_nhds hxe, hball] with w hw hwr
      apply hsep
      apply (hq w).symm.trans
      have hd : h (e w) ∈ d.target := (hhW hwr).1
      have hval : f w = p (l w) := by
        have hh := (hfac (e w) hwr).symm
        simpa only [F, G, l, Function.comp_apply, e.left_inv hw] using hh
      apply Prod.ext hval
      change Filter.map f (𝓝 w) = Filter.map p (𝓝 (l w))
      have hff := hfilters (e w) hwr
      dsimp only [F, G] at hff
      rw [← Filter.map_map, e.symm.map_nhds_eq (e.map_source hw), e.left_inv hw,
        ← Filter.map_map, d.symm.map_nhds_eq hd] at hff
      exact hff
    have hla : l x = q x := by
      change d.symm (h a) = q x
      rw [hab, hdby]
    have hl : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω l x := by
      have he : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e x :=
        contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hxe
      have hh : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h a :=
        (hhan a (mem_ball_self hr)).contDiffAt.contMDiffAt
      have hd : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω d.symm b :=
        contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (q x)) hbd
      exact hd.comp_of_eq (hh.comp x he) hab
    refine ⟨hl.congr_of_eventuallyEq hnear, ?_⟩
    rw [Filter.map_congr hnear]
    change Filter.map (d.symm ∘ h ∘ e) (𝓝 x) = _
    rw [← Filter.map_map, ← Filter.map_map, e.map_nhds_eq hxe,
      hopen a (mem_ball_self hr), hab, d.symm.map_nhds_eq hbd, hdby]
  refine ⟨q, fun x => (hlocal x).1,
    isOpenMap_iff_nhds_le.mpr (fun x => (hlocal x).2.ge), ?_, fun x => (hq x).symm, ?_, ?_⟩
  · funext x
    exact (congrArg Prod.fst (hq x)).symm
  · intro k hk
    funext x
    exact hsep ((hk x).trans (hq x))
  · intro k hk hko hkf
    funext x
    apply hsep
    apply Eq.trans _ (hq x)
    apply Prod.ext
    · exact congrFun hkf x
    · change Filter.map p (𝓝 (k x)) = Filter.map f (𝓝 x)
      rw [← hko.map_nhds_eq (hk.continuousAt : ContinuousAt k x),
        Filter.map_map, hkf]

