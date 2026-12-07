import Submission.P2M.Context_680828247e804e14b31f3ee037ab100e
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_common_image_normalization_lift_everywhere
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_curve_germs_locally_same_branch
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.OpenMapping
                                                                                              
                                                                                    
                                                                  
                                                
                                                      
                                           

open Geometry.Equichordal Set Filter Topology IsManifold
open scoped Manifold ContDiff

private theorem map_inverse_chart {X E : Type*} [TopologicalSpace X]
    (f : X → E) (e : OpenPartialHomeomorph X ℂ) {z : ℂ} (hz : z ∈ e.target) :
    Filter.map (f ∘ e.symm) (𝓝 z) = Filter.map f (𝓝 (e.symm z)) := by
  rw [← Filter.map_map, e.symm.map_nhds_eq hz]

private theorem nonconstant_inverse_chart {X E : Type*} [TopologicalSpace X]
    (f : X → E) (e : OpenPartialHomeomorph X ℂ) {z : ℂ} (hz : z ∈ e.target)
    (hn : ¬ ∀ᶠ x in 𝓝 (e.symm z), f x = f (e.symm z)) :
    ¬ ∀ᶠ w in 𝓝 z, (f ∘ e.symm) w = (f ∘ e.symm) z := by
  intro h
  apply hn
  have h' : {x | f x = f (e.symm z)} ∈ Filter.map e.symm (𝓝 z) := h
  rwa [e.symm.map_nhds_eq hz] at h'

private theorem inverse_chart_analytic {X E : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : X → E) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (x : X) {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) :
    AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) z := by
  apply ContDiffAt.analyticAt
  apply contMDiffAt_iff_contDiffAt.mp
  exact (hf _).comp z (contMDiffAt_symm_of_mem_maximalAtlas
    (chart_mem_maximalAtlas x) hz)

theorem _root_.P2M_Sol_5067516e1bc34336bf5ad5be8e5bd14e.solution {X Y E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : X → E) (g : Y → E)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (p : X × Y) (hp : f p.1 = g p.2 ∧ Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)) :
    let S : Set (X × Y) := {v | f v.1 = g v.2 ∧
      Filter.map f (𝓝 v.1) = Filter.map g (𝓝 v.2)}
    ∃ (R : Set ℂ) (W : Set (X × Y)) (O : R → Set ℂ) (ν : R → ℂ → X × Y),
      R.Finite ∧ IsOpen W ∧ p ∈ W ∧
      (∀ i, IsOpen (O i) ∧ (O i).Nonempty ∧
        ContMDiffOn 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω (ν i) (O i) ∧
        InjOn (ν i) (O i) ∧ MapsTo (ν i) (O i) S) ∧
      (∀ q ∈ S ∩ W, ∃ i z, z ∈ O i ∧ ν i z = q) ∧
      ∀ (q : ℂ → X × Y) (a : ℂ), ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω q a →
        q a ∈ S ∩ W → (¬ ∀ᶠ z in 𝓝 a, q z = q a) →
        (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
        ∃ i z, z ∈ O i ∧ pointedImageGerm q a = pointedImageGerm (ν i) z := by
  classical
  dsimp only
  let S : Set (X × Y) := {v | f v.1 = g v.2 ∧
    Filter.map f (𝓝 v.1) = Filter.map g (𝓝 v.2)}
  let ex := chartAt ℂ p.1
  let ey := chartAt ℂ p.2
  let e : OpenPartialHomeomorph (X × Y) (ℂ × ℂ) := ex.prod ey
  let F : ℂ → E := f ∘ ex.symm
  let G : ℂ → E := g ∘ ey.symm
  have hx : p.1 ∈ ex.source := mem_chart_source ℂ p.1
  have hy : p.2 ∈ ey.source := mem_chart_source ℂ p.2
  have hx' : ex p.1 ∈ ex.target := ex.map_source hx
  have hy' : ey p.2 ∈ ey.target := ey.map_source hy
  have hF := inverse_chart_analytic f hf p.1 hx'
  have hG := inverse_chart_analytic g hg p.2 hy'
  have hFn : ¬ ∀ᶠ z in 𝓝 (ex p.1), F z = F (ex p.1) :=
    nonconstant_inverse_chart f ex hx' (hfn _)
  have hGn : ¬ ∀ᶠ z in 𝓝 (ey p.2), G z = G (ey p.2) :=
    nonconstant_inverse_chart g ey hy' (hgn _)
  have hval : F (ex p.1) = G (ey p.2) := by
    simpa only [F, G, Function.comp_apply, ex.left_inv hx, ey.left_inv hy] using hp.1
  have hmap : Filter.map F (𝓝 (ex p.1)) = Filter.map G (𝓝 (ey p.2)) := by
    rw [map_inverse_chart f ex hx', map_inverse_chart g ey hy', ex.left_inv hx, ey.left_inv hy]
    exact hp.2
  obtain ⟨A, B, hAo, hxA, hBo, hyB, hsame⟩ :=
    holomorphic_curve_germs_locally_same_branch F G (ex p.1) (ey p.2)
      hF hG hFn hGn hval hmap
  obtain ⟨m, n, _hm, _hn, hR, _hRc, A', B', Ω, param,
    hA'o, hxA', hA'sub, hB'o, hyB', hB'sub, hΩo, hzero,
    han, hinj, _horders, hlift, hparam, _hproper, hsurj, _hfinite⟩ :=
    analyticAt_common_image_normalization_lift_everywhere F G (ex p.1) (ey p.2)
      hF hG hFn hGn hval hmap (ex.target ∩ A) (ey.target ∩ B)
      (inter_mem (ex.open_target.mem_nhds hx') (hAo.mem_nhds hxA))
      (inter_mem (ey.open_target.mem_nhds hy') (hBo.mem_nhds hyB))
  let R : Set ℂ := {ζ | ζ ^ m.gcd n = 1}
  let O : R → Set ℂ := fun i => {z | (i, z) ∈ Ω}
  let ν : R → ℂ → X × Y := fun i z => e.symm (param (i, z))
  let W : Set (X × Y) := e.source ∩ e ⁻¹' (A' ×ˢ B')
  have htarget (i : R) {z : ℂ} (hz : z ∈ O i) : param (i, z) ∈ e.target :=
    ⟨(hA'sub (hparam hz).1).1, (hB'sub (hparam hz).2.1).1⟩
  have hνS (i : R) {z : ℂ} (hz : z ∈ O i) : ν i z ∈ S := by
    obtain ⟨hs, ht, he⟩ := hparam hz
    refine ⟨he, ?_⟩
    change Filter.map f (𝓝 (ex.symm (param (i,z)).1)) =
      Filter.map g (𝓝 (ey.symm (param (i,z)).2))
    rw [← map_inverse_chart f ex (hA'sub hs).1,
      ← map_inverse_chart g ey (hB'sub ht).1]
    exact hsame _ (hA'sub hs).2 _ (hB'sub ht).2 he
  refine ⟨R, W, O, ν, hR, e.isOpen_inter_preimage (hA'o.prod hB'o),
    ⟨⟨hx, hy⟩, hxA', hyB'⟩, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hΩo.preimage (continuous_const.prodMk continuous_id),
      ⟨0, (hzero i).1⟩, ?_, ?_, fun z hz => hνS i hz⟩
    · intro z hz
      have ht := htarget i hz
      have hπ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω
          (fun z => param (i,z)) z :=
        contMDiffAt_iff_contDiffAt.mpr ((han i z hz).contDiffAt)
      exact ((contMDiffAt_symm_of_mem_maximalAtlas
        (chart_mem_maximalAtlas p.1) ht.1).comp z ((contMDiffAt_prod_module_iff _).mp hπ).1).prodMk
        ((contMDiffAt_symm_of_mem_maximalAtlas
          (chart_mem_maximalAtlas p.2) ht.2).comp z ((contMDiffAt_prod_module_iff _).mp hπ).2) |>.contMDiffWithinAt
    · intro z hz w hw hzw
      apply hinj i hz hw
      exact e.symm.injOn (htarget i hz) (htarget i hw) hzw
  · intro v hv
    have hvs : v ∈ e.source := hv.2.1
    let v' : {v : ℂ × ℂ | v.1 ∈ A' ∧ v.2 ∈ B' ∧ F v.1 = G v.2} :=
      ⟨e v, hv.2.2.1, hv.2.2.2, by
        simpa only [F, G, e, OpenPartialHomeomorph.prod_apply, Function.comp_apply,
          ex.left_inv hvs.1, ey.left_inv hvs.2] using hv.1.1⟩
    obtain ⟨t, ht⟩ := hsurj v'
    refine ⟨t.val.1, t.val.2, t.property, ?_⟩
    change e.symm (param t.val) = v
    rw [show param t.val = e v from congrArg Subtype.val ht, e.left_inv hvs]
  · intro q a hq hqa hqn hrel
    have hqs : q a ∈ e.source := hqa.2.1
    let q' : ℂ → ℂ × ℂ := e ∘ q
    have hq' : AnalyticAt ℂ q' a := by
      have hcx : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun z => ex (q z).1) a :=
        (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p.1) hqs.1).comp a hq.fst
      have hcy : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun z => ey (q z).2) a :=
        (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p.2) hqs.2).comp a hq.snd
      exact (contMDiffAt_iff_contDiffAt.mp (hcx.prodMk_space hcy)).analyticAt
    have hqback : q =ᶠ[𝓝 a] e.symm ∘ q' := by
      filter_upwards [hq.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hqs)] with z hz
      exact (e.left_inv hz).symm
    have hqrel : ∀ᶠ z in 𝓝 a, F (q' z).1 = G (q' z).2 := by
      filter_upwards [hqback, hrel] with z hz hr
      change f (e.symm (q' z)).1 = g (e.symm (q' z)).2
      change q z = e.symm (q' z) at hz
      rw [← hz]
      exact hr
    obtain ⟨i, t, ht, hta, hqt, _⟩ :=
      hlift q' a hq' hqa.2.2.1 hqa.2.2.2 hqrel
    have heq' : q' =ᶠ[𝓝 a] (fun z => param (i, t z)) := hqt.mono fun _ h => h.2
    have heq : q =ᶠ[𝓝 a] (ν i ∘ t) := by
      filter_upwards [hqback, heq'] with z hz hz'
      exact hz.trans (congrArg e.symm hz')
    have htn : ¬ ∀ᶠ z in 𝓝 a, t z = t a := by
      intro hc
      apply hqn
      filter_upwards [heq, hc] with z hz hzc
      rw [hz, Function.comp_apply, hzc]
      exact heq.self_of_nhds.symm
    have htm : Filter.map t (𝓝 a) = 𝓝 (t a) :=
      le_antisymm ht.continuousAt (ht.eventually_constant_or_nhds_le_map_nhds.resolve_left htn)
    refine ⟨i, t a, hta, Prod.ext heq.self_of_nhds ?_⟩
    change Filter.map q (𝓝 a) = Filter.map (ν i) (𝓝 (t a))
    rw [Filter.map_congr heq, ← Filter.map_map, htm]

