import Submission.P2M.Context_46bee5575f1c42b4b24eb63e9ca1d42c
import Submission.Theorems.Thm_Geometry_Equichordal_analytic_compatible_normalization_isProperMap
import Submission.Theorems.Thm_Geometry_Equichordal_isProperMap_iff_restrictPreimage_of_isOpenCover
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
                                                                                      
                                                                                        
                                                
                                                      

open Geometry.Equichordal Set Filter Topology TopologicalSpace IsManifold
open scoped Manifold ContDiff

private theorem inverse_chart_analytic {M E : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : M → E) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (x : M) {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) :
    AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) z := by
  apply ContDiffAt.analyticAt
  apply contMDiffAt_iff_contDiffAt.mp
  exact (hf _).comp z (contMDiffAt_symm_of_mem_maximalAtlas
    (chart_mem_maximalAtlas x) hz)

private theorem inverse_chart_nonconstant {M E : Type*} [TopologicalSpace M]
    (f : M → E) (e : OpenPartialHomeomorph M ℂ) {z : ℂ} (hz : z ∈ e.target)
    (hn : ¬ ∀ᶠ x in 𝓝 (e.symm z), f x = f (e.symm z)) :
    ¬ ∀ᶠ w in 𝓝 z, (f ∘ e.symm) w = (f ∘ e.symm) z := by
  intro h
  apply hn
  have h' : {x | f x = f (e.symm z)} ∈ Filter.map e.symm (𝓝 z) := h
  rwa [e.symm.map_nhds_eq hz] at h'

private theorem germ_postcomp {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    (f : A → C) (g : B → C) (k : C → D) (a : A) (b : B)
    (h : pointedImageGerm f a = pointedImageGerm g b) :
    pointedImageGerm (k ∘ f) a = pointedImageGerm (k ∘ g) b := by
  refine Prod.ext (congrArg k (congrArg Prod.fst h)) ?_
  change Filter.map (k ∘ f) (𝓝 a) = Filter.map (k ∘ g) (𝓝 b)
  rw [← Filter.map_map, ← Filter.map_map]
  exact congrArg (Filter.map k) (show Filter.map f (𝓝 a) = Filter.map g (𝓝 b) from
    congrArg Prod.snd h)

private theorem germ_eventuallyEq {A B : Type*} [TopologicalSpace A]
    {f g : A → B} {a : A} (h : f =ᶠ[𝓝 a] g) :
    pointedImageGerm f a = pointedImageGerm g a :=
  Prod.ext h.self_of_nhds (Filter.map_congr h)

private theorem germ_open_restriction {A B : Type*} [TopologicalSpace A]
    (f : A → B) (U : Opens A) (x : U) :
    pointedImageGerm (f ∘ Subtype.val : U → B) x = pointedImageGerm f x.val := by
  refine Prod.ext rfl ?_
  change Filter.map (f ∘ Subtype.val) (𝓝 x) = Filter.map f (𝓝 x.val)
  rw [← Filter.map_map]
  exact congrArg (Filter.map f) (U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x)

theorem _root_.P2M_Sol_9c0a16e57d124f3197266b2957a08482.solution {M N E X : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (f : M → E) (g : N → E)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (π : X → M × N)
    (hπ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π)
    (hlocal : ∀ x, ∃ O ∈ 𝓝 x, InjOn π O)
    (hsep : Function.Injective (pointedImageGerm π)) :
    let S : Set (M × N) := {p | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
    ∀ hmap : ∀ x, π x ∈ S,
      (∀ (q : ℂ → M × N) (a : ℂ),
        ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω q a → q a ∈ S →
        (¬ ∀ᶠ z in 𝓝 a, q z = q a) →
        (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
        ∃ x, pointedImageGerm π x = pointedImageGerm q a) →
      IsProperMap (fun x : X => (⟨π x, hmap x⟩ : S)) := by
  classical
  dsimp only
  let S : Set (M × N) := {p | f p.1 = g p.2 ∧
    Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
  intro hmap hcomplete
  let P : X → S := fun x => ⟨π x, hmap x⟩
  have hP : Continuous P := hπ.continuous.subtype_mk _
  have hproperLocal (p : S) :
      ∃ W : Opens S, p ∈ W ∧ IsProperMap (W.1.restrictPreimage P) := by
    let ex := chartAt ℂ p.val.1
    let ey := chartAt ℂ p.val.2
    let e := ex.prod ey
    let F := f ∘ ex.symm
    let G := g ∘ ey.symm
    let A : Set (ℂ × ℂ) := {z | z.1 ∈ ex.target ∧ z.2 ∈ ey.target ∧
      F z.1 = G z.2 ∧ Filter.map F (𝓝 z.1) = Filter.map G (𝓝 z.2)}
    let W : Opens S := ⟨Subtype.val ⁻¹' e.source, e.open_source.preimage continuous_subtype_val⟩
    let O : Opens X := ⟨π ⁻¹' e.source, e.open_source.preimage hπ.continuous⟩
    let πc : O → ℂ × ℂ := e ∘ π ∘ Subtype.val
    have hinverse (x : O) : e.symm (πc x) = π x.val := e.left_inv x.property
    have hπc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) ω πc := by
      intro x
      apply ContMDiffAt.prodMk_space
      · exact (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p.val.1)
          x.property.1).comp x ((contMDiff_fst.comp hπ).contMDiffAt.comp x
            (contMDiff_subtype_val x))
      · exact (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p.val.2)
          x.property.2).comp x ((contMDiff_snd.comp hπ).contMDiffAt.comp x
            (contMDiff_subtype_val x))
    have hπclocal (x : O) : ∃ V ∈ 𝓝 x, InjOn πc V := by
      obtain ⟨V, hV, hi⟩ := hlocal x.val
      refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hV, ?_⟩
      intro a ha b hb hab
      apply Subtype.ext
      apply hi ha hb
      exact e.injOn a.property b.property hab
    have hgerm (x : O) :
        pointedImageGerm (e.symm ∘ πc) x = pointedImageGerm π x.val := by
      have he : e.symm ∘ πc = π ∘ Subtype.val := funext hinverse
      rw [he]
      exact germ_open_restriction π O x
    have hπcsep : Function.Injective (pointedImageGerm πc) := by
      intro x y hxy
      apply Subtype.ext
      apply hsep
      exact (hgerm x).symm.trans
        ((germ_postcomp πc πc e.symm x y hxy).trans (hgerm y))
    have hA (z : ℂ × ℂ) (hz : z ∈ e.target) : z ∈ A ↔ e.symm z ∈ S := by
      have hfx : Filter.map F (𝓝 z.1) = Filter.map f (𝓝 (ex.symm z.1)) := by
        rw [← Filter.map_map, ex.symm.map_nhds_eq hz.1]
      have hgy : Filter.map G (𝓝 z.2) = Filter.map g (𝓝 (ey.symm z.2)) := by
        rw [← Filter.map_map, ey.symm.map_nhds_eq hz.2]
      change (z.1 ∈ ex.target ∧ z.2 ∈ ey.target ∧
        F z.1 = G z.2 ∧ Filter.map F (𝓝 z.1) = Filter.map G (𝓝 z.2)) ↔ _
      simp only [hz.1, hz.2, true_and, hfx, hgy]
      rfl
    have hπcmap (x : O) : πc x ∈ A :=
      (hA (πc x) (e.map_source x.property)).mpr (hinverse x ▸ hmap x.val)
    have hπccomplete (q : ℂ → ℂ × ℂ) (a : ℂ) (hq : AnalyticAt ℂ q a)
        (hqa : q a ∈ A) (hqn : ¬ ∀ᶠ z in 𝓝 a, q z = q a)
        (hrel : ∀ᶠ z in 𝓝 a, F (q z).1 = G (q z).2) :
        ∃ x : O, pointedImageGerm πc x = pointedImageGerm q a := by
      let Q : ℂ → M × N := e.symm ∘ q
      have hqt : q a ∈ e.target := ⟨hqa.1, hqa.2.1⟩
      have hQ : ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω Q a := by
        apply ContMDiffAt.prodMk
        · exact (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p.val.1)
            hqt.1).comp a (contMDiffAt_iff_contDiffAt.mpr
              ((analyticAt_fst.comp hq).contDiffAt))
        · exact (contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p.val.2)
            hqt.2).comp a (contMDiffAt_iff_contDiffAt.mpr
              ((analyticAt_snd.comp hq).contDiffAt))
      have hQinverse : e ∘ Q =ᶠ[𝓝 a] q := by
        filter_upwards [hq.continuousAt.eventually (e.open_target.mem_nhds hqt)] with z hz
        exact e.right_inv hz
      have hQn : ¬ ∀ᶠ z in 𝓝 a, Q z = Q a := by
        intro hc
        apply hqn
        filter_upwards [hc, hQinverse] with z hz hez
        rw [← hez, Function.comp_apply, hz]
        exact hQinverse.self_of_nhds
      obtain ⟨x, hx⟩ := hcomplete Q a hQ ((hA _ hqt).mp hqa) hQn hrel
      have hxval : π x = Q a := congrArg Prod.fst hx
      have hxO : x ∈ O := by
        change π x ∈ e.source
        rw [hxval]
        exact e.map_target hqt
      refine ⟨⟨x, hxO⟩, ?_⟩
      have hxg : pointedImageGerm πc ⟨x, hxO⟩ = pointedImageGerm (e ∘ π) x :=
        germ_open_restriction (e ∘ π) O ⟨x, hxO⟩
      exact hxg.trans ((germ_postcomp π Q e x a hx).trans (germ_eventuallyEq hQinverse))
    have hproper := analytic_compatible_normalization_isProperMap F G ex.target ey.target
      ex.open_target ey.open_target
      (fun _ hz => inverse_chart_analytic f hf p.val.1 hz)
      (fun _ hz => inverse_chart_analytic g hg p.val.2 hz)
      (fun z hz => inverse_chart_nonconstant f ex hz (hfn _))
      (fun z hz => inverse_chart_nonconstant g ey hz (hgn _))
      πc hπc hπclocal hπcsep hπcmap hπccomplete
    let E : A ≃ₜ W := {
      toFun := fun z => ⟨⟨e.symm z.val, (hA _ ⟨z.property.1, z.property.2.1⟩).mp z.property⟩,
        e.map_target ⟨z.property.1, z.property.2.1⟩⟩
      invFun := fun z => ⟨e z.val.val, (hA _ (e.map_source z.property)).mpr
        ((e.left_inv z.property).symm ▸ z.val.property)⟩
      left_inv := fun z => Subtype.ext (e.right_inv ⟨z.property.1, z.property.2.1⟩)
      right_inv := fun z => Subtype.ext (Subtype.ext (e.left_inv z.property))
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact e.symm.continuousOn.comp_continuous continuous_subtype_val
          (fun z => ⟨z.property.1, z.property.2.1⟩)
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact e.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) (fun z => z.property) }
    have hcomp : E ∘ (fun x : O => (⟨πc x, hπcmap x⟩ : A)) = W.1.restrictPreimage P := by
      funext x
      apply Subtype.ext
      apply Subtype.ext
      exact hinverse x
    refine ⟨W, ⟨mem_chart_source ℂ p.val.1, mem_chart_source ℂ p.val.2⟩, ?_⟩
    rw [← hcomp]
    exact E.isProperMap.comp hproper
  choose W hpW hproper using hproperLocal
  have hcover : IsOpenCover W := IsOpenCover.mk <| by
    apply top_unique
    intro p _
    exact Opens.mem_iSup.mpr ⟨p, hpW p⟩
  exact (isProperMap_iff_restrictPreimage_of_isOpenCover P hP W hcover).mpr hproper

