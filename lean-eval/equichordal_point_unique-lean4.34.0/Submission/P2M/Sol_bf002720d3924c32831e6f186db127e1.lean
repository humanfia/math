import Submission.P2M.Context_fcb381a787674c469107c7dca57ed060
import Submission.Theorems.Thm_Geometry_Equichordal_isProperMap_iff_restrictPreimage_of_isOpenCover
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_primitive_curve_open_domain_lift
import Submission.Theorems.Thm_Geometry_Equichordal_holomorphic_curve_germs_locally_same_branch
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_common_image_normalization_lift_everywhere
import Submission.Theorems.Thm_Geometry_Equichordal_mdifferentiable_analyticAt_chart
import Mathlib.Analysis.Complex.OpenMapping
                                                                                        
                                                                                     
                                                                                    
                                                                                              
                                                                         
                                           

open Geometry.Equichordal Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

private theorem nonconstant_of_injective_nhds {E : Type*} (q : ℂ → E) (a : ℂ)
    (h : ∃ O ∈ 𝓝 a, InjOn q O) : ¬ ∀ᶠ z in 𝓝 a, q z = q a := by
  obtain ⟨O, hO, hi⟩ := h
  intro hc
  have he : ∀ᶠ z in 𝓝 a, z = a := by
    filter_upwards [hO, hc] with z hz he
    exact hi hz (mem_of_mem_nhds hO) he
  obtain ⟨z, hz, hzne⟩ :=
    ((he.filter_mono nhdsWithin_le_nhds).and (show ∀ᶠ z in 𝓝[≠] a, z ≠ a from
      self_mem_nhdsWithin)).exists
  exact hzne hz

private theorem chart_germ_nonconstant {X E : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] (π : X → E) (x : X)
    (hi : ∃ O ∈ 𝓝 x, InjOn π O) :
    ¬ ∀ᶠ z in 𝓝 (chartAt ℂ x x),
      (π ∘ (chartAt ℂ x).symm) z = (π ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨O, hO, hπO⟩ := hi
  apply nonconstant_of_injective_nhds
  refine ⟨e.target ∩ e.symm ⁻¹' O, inter_mem (e.open_target.mem_nhds (e.map_source hx))
    ((e.symm.continuousAt (e.map_source hx)).preimage_mem_nhds (by simpa [e.left_inv hx] using hO)), ?_⟩
  intro a ha b hb he
  exact e.symm.injOn ha.1 hb.1 (hπO ha.2 hb.2 he)

theorem _root_.P2M_Sol_bf002720d3924c32831e6f186db127e1.solution {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X]
    (f g : ℂ → E) (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g V)
    (hfn : ∀ x ∈ U, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y ∈ V, ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (π : X → ℂ × ℂ) (hπ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω π)
    (hlocal : ∀ x, ∃ O ∈ 𝓝 x, InjOn π O)
    (hsep : Function.Injective (pointedImageGerm π)) :
    let S : Set (ℂ × ℂ) := {p | p.1 ∈ U ∧ p.2 ∈ V ∧ f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
    ∀ hmap : ∀ x, π x ∈ S,
      (∀ (q : ℂ → ℂ × ℂ) (a : ℂ), AnalyticAt ℂ q a → q a ∈ S →
        (¬ ∀ᶠ z in 𝓝 a, q z = q a) →
        (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
        ∃ x, pointedImageGerm π x = pointedImageGerm q a) →
      IsProperMap (fun x : X => (⟨π x, hmap x⟩ : S)) := by
  classical
  dsimp only
  let S : Set (ℂ × ℂ) := {p | p.1 ∈ U ∧ p.2 ∈ V ∧ f p.1 = g p.2 ∧
    Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
  intro hmap hcomplete
  let P : X → S := fun x => ⟨π x, hmap x⟩
  have hP : Continuous P := hπ.continuous.subtype_mk _
  have hproperLocal (p : S) :
      ∃ W : Opens S, p ∈ W ∧ IsProperMap (W.1.restrictPreimage P) := by
    obtain ⟨A, B, hAo, hxA, hBo, hyB, hsame⟩ :=
      holomorphic_curve_germs_locally_same_branch f g p.val.1 p.val.2
        (hf _ p.property.1) (hg _ p.property.2.1)
        (hfn _ p.property.1) (hgn _ p.property.2.1)
        p.property.2.2.1 p.property.2.2.2
    obtain ⟨m, n, _hm, _hn, hR, _hRcard, A', B', Ω, param,
      hA'o, hxA', hA'sub, hB'o, hyB', hB'sub, hΩo, hzero,
      han, hinj, _horders, hlift, hparam, hproper, _hsurj, _hfibers⟩ :=
      analyticAt_common_image_normalization_lift_everywhere f g p.val.1 p.val.2
        (hf _ p.property.1) (hg _ p.property.2.1)
        (hfn _ p.property.1) (hgn _ p.property.2.1)
        p.property.2.2.1 p.property.2.2.2
        (U ∩ A) (V ∩ B)
        (inter_mem (hU.mem_nhds p.property.1) (hAo.mem_nhds hxA))
        (inter_mem (hV.mem_nhds p.property.2.1) (hBo.mem_nhds hyB))
    let R : Set ℂ := {ζ | ζ ^ m.gcd n = 1}
    let : Finite R := hR.to_subtype
    let O : R → Opens ℂ := fun i =>
      ⟨{z | (i, z) ∈ Ω}, hΩo.preimage (continuous_const.prodMk continuous_id)⟩
    let ν : R → ℂ → ℂ × ℂ := fun i z => param (i, z)
    have hνS (i : R) (z : ℂ) (hz : z ∈ O i) : ν i z ∈ S := by
      obtain ⟨ha, hb, he⟩ := hparam hz
      exact ⟨(hA'sub ha).1, (hB'sub hb).1, he,
        hsame _ (hA'sub ha).2 _ (hB'sub hb).2 he⟩
    have hrlift (i : R) : ∃ r : O i → X,
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω r ∧ IsOpenEmbedding r ∧
        (∀ z, π (r z) = ν i z) ∧
        (∀ z, pointedImageGerm π (r z) = pointedImageGerm (ν i) z.val) := by
      obtain ⟨r, hr, hemb, heq, hge, _⟩ :=
        holomorphic_primitive_curve_open_domain_lift π hπ hlocal hsep (O i) (ν i)
          (han i) (hinj i) (fun z hz => by
            obtain ⟨x, hx⟩ := hcomplete (ν i) z (han i z hz) (hνS i z hz)
              (nonconstant_of_injective_nhds _ _ ⟨O i, (O i).isOpen.mem_nhds hz, hinj i⟩)
              (by
                filter_upwards [(O i).isOpen.mem_nhds hz] with w hw
                exact (hνS i w hw).2.2.1)
            exact ⟨x, hx.symm⟩)
      exact ⟨r, hr, hemb, heq, hge⟩
    choose r hr hemb heq hge using hrlift
    let i₀ : R := ⟨1, one_pow _⟩
    let x₀ : X := r i₀ ⟨0, (hzero i₀).1⟩
    let r₀ : R × ℂ → X := fun z =>
      if hz : z ∈ Ω then r z.1 ⟨z.2, hz⟩ else x₀
    have hr₀ : ContinuousOn r₀ Ω := by
      apply continuousOn_prod_of_discrete_left.mpr
      intro i
      apply continuousOn_iff_continuous_domRestrict.mpr
      change Continuous (fun z : O i => r₀ (i, z.val))
      convert (hr i).continuous using 1
      funext z
      exact dif_pos z.property
    let rΩ : Ω → X := fun z => r z.val.1 ⟨z.val.2, z.property⟩
    have hrΩ : Continuous rΩ := by
      have he : Ω.domRestrict r₀ = rΩ := by
        funext z
        exact dif_pos z.property
      exact he ▸ continuousOn_iff_continuous_domRestrict.mp hr₀
    have hπr (z : Ω) : π (rΩ z) = param z.val := heq z.val.1 ⟨z.val.2, z.property⟩
    let W : Opens S := ⟨{q | q.val.1 ∈ A' ∧ q.val.2 ∈ B'},
      (hA'o.prod hB'o).preimage continuous_subtype_val⟩
    let T : Set (ℂ × ℂ) := {q | q.1 ∈ A' ∧ q.2 ∈ B' ∧ f q.1 = g q.2}
    let N : Ω → T := hparam.restrict param Ω T
    let e : T ≃ₜ W := {
      toFun := fun q => ⟨⟨q.val, (hA'sub q.property.1).1, (hB'sub q.property.2.1).1,
        q.property.2.2, hsame _ (hA'sub q.property.1).2 _
          (hB'sub q.property.2.1).2 q.property.2.2⟩, q.property.1, q.property.2.1⟩
      invFun := fun q => ⟨q.val.val, q.property.1, q.property.2, q.val.property.2.2.1⟩
      left_inv := fun q => by apply Subtype.ext; rfl
      right_inv := fun q => by apply Subtype.ext; apply Subtype.ext; rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
    have hrW (z : Ω) : P (rΩ z) ∈ W := by
      change (π (rΩ z)).1 ∈ A' ∧ (π (rΩ z)).2 ∈ B'
      rw [hπr]
      exact ⟨(hparam z.property).1, (hparam z.property).2.1⟩
    let rW : Ω → P ⁻¹' (W : Set S) := fun z => ⟨rΩ z, hrW z⟩
    have hrWcont : Continuous rW := hrΩ.subtype_mk _
    have hcomp : W.1.restrictPreimage P ∘ rW = e ∘ N := by
      funext z
      apply Subtype.ext
      apply Subtype.ext
      exact hπr z
    have hrWsurj : Function.Surjective rW := by
      intro x
      let c := chartAt ℂ x.val
      let q : ℂ → ℂ × ℂ := π ∘ c.symm
      have hx : x.val ∈ c.source := mem_chart_source ℂ x.val
      have hq0 : q (c x.val) = π x.val := congrArg π (c.left_inv hx)
      have hπ₁ : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z => (π z).1) :=
        ((contMDiff_iff_contDiff.mpr contDiff_fst).comp hπ).mdifferentiable (by simp)
      have hπ₂ : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z => (π z).2) :=
        ((contMDiff_iff_contDiff.mpr contDiff_snd).comp hπ).mdifferentiable (by simp)
      have hqa : AnalyticAt ℂ q (c x.val) :=
        (mdifferentiable_analyticAt_chart _ hπ₁ x.val).prod
          (mdifferentiable_analyticAt_chart _ hπ₂ x.val)
      have hqn : ¬ ∀ᶠ z in 𝓝 (c x.val), q z = q (c x.val) :=
        chart_germ_nonconstant π x.val (hlocal x.val)
      have hrel : ∀ᶠ z in 𝓝 (c x.val), f (q z).1 = g (q z).2 :=
        Eventually.of_forall fun z => (hmap (c.symm z)).2.2.1
      obtain ⟨i, t, ht, hta, hqt, _⟩ := hlift q (c x.val) hqa
        (by rw [hq0]; exact x.property.1) (by rw [hq0]; exact x.property.2) hrel
      have hqeq : q =ᶠ[𝓝 (c x.val)] ν i ∘ t := hqt.mono fun _ hz => hz.2
      have htn : ¬ ∀ᶠ z in 𝓝 (c x.val), t z = t (c x.val) := by
        intro hc
        apply hqn
        filter_upwards [hqeq, hc] with z hz hzc
        rw [hz, Function.comp_apply, hzc]
        exact hqeq.self_of_nhds.symm
      have htm : Filter.map t (𝓝 (c x.val)) = 𝓝 (t (c x.val)) :=
        le_antisymm ht.continuousAt
          (ht.eventually_constant_or_nhds_le_map_nhds.resolve_left htn)
      have hqg : pointedImageGerm q (c x.val) = pointedImageGerm (ν i) (t (c x.val)) := by
        refine Prod.ext hqeq.self_of_nhds ?_
        change Filter.map q (𝓝 (c x.val)) = Filter.map (ν i) (𝓝 (t (c x.val)))
        rw [Filter.map_congr hqeq, ← Filter.map_map, htm]
      have hqc : pointedImageGerm q (c x.val) = pointedImageGerm π x.val := by
        refine Prod.ext hq0 ?_
        change Filter.map (π ∘ c.symm) (𝓝 (c x.val)) = Filter.map π (𝓝 x.val)
        rw [← Filter.map_map, c.symm_map_nhds_eq hx]
      refine ⟨⟨(i, t (c x.val)), hta⟩, ?_⟩
      apply Subtype.ext
      apply hsep
      exact (hge i ⟨t (c x.val), hta⟩).trans (hqg.symm.trans hqc)
    refine ⟨W, ⟨hxA', hyB'⟩, ?_⟩
    apply isProperMap_of_comp_of_surj hrWcont hP.restrictPreimage _ hrWsurj
    change IsProperMap (W.1.restrictPreimage P ∘ rW)
    rw [hcomp]
    exact e.isProperMap.comp hproper
  choose W hpW hproper using hproperLocal
  have hcover : IsOpenCover W := IsOpenCover.mk <| by
    apply top_unique
    intro p _
    exact Opens.mem_iSup.mpr ⟨p, hpW p⟩
  exact (isProperMap_iff_restrictPreimage_of_isOpenCover P hP W hcover).mpr hproper

