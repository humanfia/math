import Submission.P2M.Context_cbb33f49841b4205bcfe2065cc01c304
import Submission.Theorems.Thm_Geometry_Equichordal_proper_holomorphic_image_germ_inclusion
import Submission.Definitions.Def_Geometry_Equichordal_CurrentImageGermQuotient
                                                                                
                                                                    

open Geometry.Equichordal Topology Filter Set TopologicalSpace
open scoped Manifold ContDiff

private theorem germ_open_restriction {A B : Type*} [TopologicalSpace A]
    (f : A → B) (U : Opens A) (x : U) :
    pointedImageGerm (f ∘ Subtype.val : U → B) x = pointedImageGerm f x.val := by
  refine Prod.ext rfl ?_
  change Filter.map (f ∘ Subtype.val) (𝓝 x) = Filter.map f (𝓝 x.val)
  rw [← Filter.map_map]
  exact congrArg (Filter.map f) (U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x)

private theorem germ_postcomp {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    (f : A → C) (g : B → C) (k : C → D) (a : A) (b : B)
    (h : pointedImageGerm f a = pointedImageGerm g b) :
    pointedImageGerm (k ∘ f) a = pointedImageGerm (k ∘ g) b := by
  refine Prod.ext (congrArg k (congrArg Prod.fst h)) ?_
  change Filter.map (k ∘ f) (𝓝 a) = Filter.map (k ∘ g) (𝓝 b)
  rw [← Filter.map_map, ← Filter.map_map]
  exact congrArg (Filter.map k) (congrArg Prod.snd h)

private theorem nonconstant_open_restriction {A B : Type*} [TopologicalSpace A]
    (f : A → B) (hn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x)
    (U : Opens A) (x : U) :
    ¬ ∀ᶠ y in 𝓝 x, f y.val = f x.val := by
  intro h
  apply hn x.val
  have h' : {y | f y = f x.val} ∈ Filter.map (Subtype.val : U → A) (𝓝 x) := h
  have hmap : Filter.map (Subtype.val : U → A) (𝓝 x) = 𝓝 x.val :=
    U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x
  exact hmap ▸ h'

theorem _root_.P2M_Sol_c07d6092f00e4629a0616d3845b05d19.solution {X Y E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (f : X → Y) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (U : Opens X) (V : Opens Y) (hUV : MapsTo f U V)
    (hproper : IsProperMap (fun x : U => (⟨f x.val, hUV x.property⟩ : V)))
    (himage : f '' (U : Set X) = range f ∩ (V : Set Y)) :
    currentImageGermQuotientMap f '' (U : Set X) =
        currentImageGermProjection f ⁻¹' (V : Set Y) ∧
      IsProperMap ((V : Set Y).restrictPreimage (currentImageGermProjection f)) := by
  classical
  let q := currentImageGermQuotientMap f
  let p := currentImageGermProjection f
  have hq : Continuous q := continuous_quotient_mk'
  have hp : Continuous p := hf.continuous.quotient_lift _
  let W : Opens X := ⟨f ⁻¹' (V : Set Y), V.isOpen.preimage hf.continuous⟩
  let F : U → V := fun x => ⟨f x.val, hUV x.property⟩
  let G : W → V := fun x => ⟨f x.val, x.property⟩
  have hF : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F := by
    intro x
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω) F univ x).mp
        ((hf.comp contMDiff_subtype_val) x)
  have hG : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω G := by
    intro x
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω) G univ x).mp
        ((hf.comp contMDiff_subtype_val) x)
  have hFn (x : U) : ¬ ∀ᶠ z in 𝓝 x, F z = F x := by
    intro h
    exact nonconstant_open_restriction f hn U x
      (h.mono fun z hz => congrArg Subtype.val hz)
  have hGn (x : W) : ¬ ∀ᶠ z in 𝓝 x, G z = G x := by
    intro h
    exact nonconstant_open_restriction f hn W x
      (h.mono fun z hz => congrArg Subtype.val hz)
  have hFG : range G ⊆ range F := by
    rintro _ ⟨x, rfl⟩
    have hx : f x.val ∈ f '' (U : Set X) := by
      rw [himage]
      exact ⟨mem_range_self x.val, x.property⟩
    obtain ⟨u, hu, he⟩ := hx
    exact ⟨⟨u, hu⟩, Subtype.ext he⟩
  have hbranches := proper_holomorphic_image_germ_inclusion F G hF hG hproper hFn hGn hFG
  have himageq : q '' (U : Set X) = p ⁻¹' (V : Set Y) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hUV hx
    · intro z hz
      obtain ⟨x, rfl⟩ := Quotient.exists_rep z
      have hx : x ∈ W := hz
      obtain ⟨u, hu⟩ := hbranches (mem_range_self (⟨x, hx⟩ : W))
      have hg : pointedImageGerm f u.val = pointedImageGerm f x := by
        have h := germ_postcomp F G Subtype.val u ⟨x, hx⟩ hu
        exact (germ_open_restriction f U u).symm.trans
          (h.trans (germ_open_restriction f W ⟨x, hx⟩))
      exact ⟨u.val, u.property, Quotient.sound hg⟩
  refine ⟨himageq, ?_⟩
  let k : U → p ⁻¹' (V : Set Y) := fun x => ⟨q x.val, hUV x.property⟩
  have hk : Continuous k := (hq.comp continuous_subtype_val).subtype_mk _
  have hks : Function.Surjective k := by
    intro z
    have hz : z.val ∈ q '' (U : Set X) := by
      rw [himageq]
      exact z.property
    obtain ⟨x, hx, he⟩ := hz
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  exact isProperMap_of_comp_of_surj hk hp.restrictPreimage hproper hks

