import Submission.P2M.Context_33ea98406c0e4248b9b31a75c9542542
import Submission.Theorems.Thm_Geometry_Equichordal_proper_primitive_curve_exists_unique_continuous_lift
import Submission.Theorems.Thm_Geometry_Equichordal_proper_holomorphic_image_germ_inclusion
                                                                                             
                                                                                

open Geometry.Equichordal Topology Filter Set Function
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_25cb11d204fd49dd84aba21c1a1505f7.solution {X Y A M E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M]
    (i : A → M) (hi : IsClosedEmbedding i)
    (f : X → A) (p : Y → A)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ f))
    (hp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ p))
    (hfproper : IsProperMap f) (hpproper : IsProperMap p)
    (hfinite : ∀ a, (f ⁻¹' {a}).Finite)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hpn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, p z = p y)
    (hpinj : ∀ y, ∃ V ∈ 𝓝 y, InjOn p V)
    (hsep : Injective (pointedImageGerm p))
    (hrange : range f ⊆ range p) :
    ∃ q : X → Y,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q ∧ IsOpenMap q ∧ IsProperMap q ∧
      (∀ y, (q ⁻¹' {y}).Finite) ∧ p ∘ q = f ∧
      (∀ x, pointedImageGerm p (q x) = pointedImageGerm f x) ∧
      (Surjective q ↔ range f = range p) ∧
      (∀ k : X → Y, Continuous k → p ∘ k = f → k = q) ∧
      ∀ k : X → Y, (∀ x, pointedImageGerm p (k x) = pointedImageGerm f x) → k = q := by
  have hifn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, (i ∘ f) z = (i ∘ f) x := by
    intro x he
    exact hfn x (he.mono fun _ h => hi.injective h)
  have hipn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, (i ∘ p) z = (i ∘ p) y := by
    intro y he
    exact hpn y (he.mono fun _ h => hi.injective h)
  have hipinj : ∀ y, ∃ V ∈ 𝓝 y, InjOn (i ∘ p) V := by
    intro y
    obtain ⟨V, hV, hinj⟩ := hpinj y
    exact ⟨V, hV, fun _ hx _ hy h => hinj hx hy (hi.injective h)⟩
  have hgerm : Injective (fun g : A × Filter A => (i g.1, Filter.map i g.2)) := by
    intro g h he
    exact Prod.ext (hi.injective (congrArg Prod.fst he))
      (Filter.map_injective hi.injective (congrArg Prod.snd he))
  have hisep : Injective (pointedImageGerm (i ∘ p)) := by
    intro y z h
    apply hsep
    apply hgerm
    simpa only [pointedImageGerm, Filter.map_map, comp_apply] using h
  have hirange : range (i ∘ f) ⊆ range (i ∘ p) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hrange (mem_range_self x)
    exact ⟨y, congrArg i hy⟩
  obtain ⟨q, hqa, hqo, hqeq, hqgerm, hqunique, hqcontinuous⟩ :=
    proper_primitive_curve_exists_unique_continuous_lift (i ∘ f) (i ∘ p)
      hf hp (hi.isProperMap.comp hpproper) hifn hipn hipinj hisep hirange
  have hfactor : p ∘ q = f := by
    funext x
    exact hi.injective (congrFun hqeq x)
  have hqproper : IsProperMap q :=
    isProperMap_of_comp_of_t2 hqa.continuous hpproper.continuous
      (hfactor.symm ▸ hfproper)
  have hrawgerm (x : X) : pointedImageGerm p (q x) = pointedImageGerm f x := by
    apply hgerm
    simpa only [pointedImageGerm, Filter.map_map, comp_apply] using hqgerm x
  refine ⟨q, hqa, hqo, hqproper, ?_, hfactor, hrawgerm, ?_, ?_, ?_⟩
  · intro y
    apply (hfinite (p y)).subset
    intro x hx
    change f x = p y
    rw [← hfactor]
    exact congrArg p hx
  · constructor
    · intro hsurj
      rw [← hfactor, range_comp, hsurj.range_eq, image_univ]
    · intro heq y
      have hrev : range (i ∘ p) ⊆ range (i ∘ f) := by
        rintro _ ⟨z, rfl⟩
        obtain ⟨x, hx⟩ := heq.symm ▸ mem_range_self z
        exact ⟨x, congrArg i hx⟩
      obtain ⟨x, hx⟩ := proper_holomorphic_image_germ_inclusion
        (i ∘ f) (i ∘ p) hf hp (hi.isProperMap.comp hfproper) hifn hipn hrev
        (mem_range_self y)
      exact ⟨x, hisep ((hqgerm x).trans hx)⟩
  · intro k hkc hk
    apply hqcontinuous k hkc
    simp only [comp_assoc, hk]
  · intro k hk
    funext x
    exact hsep ((hk x).trans (hrawgerm x).symm)

