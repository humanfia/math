import Submission.P2M.Context_e8772e631ba84ff3bf34f1ef665bba6d
import Submission.Theorems.Thm_Geometry_Equichordal_currentImageGermQuotient_noncompact_holomorphic_normalization
import Mathlib.Topology.Maps.Proper.Basic
                                                                                                      
                                         

open Geometry.Equichordal Topology Filter Set
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_1af74bb3830049c0a5ba27a8dfa393c7.solution {X A Y E : Type*}
    [TopologicalSpace X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y]
    (i : A → Y) (hi : IsEmbedding i)
    (f : X → A) (hproper : IsProperMap f)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ f))
    (hnon : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    let N := CurrentImageGermQuotient (i ∘ f)
    let ν := currentImageGermQuotientMap (i ∘ f)
    T2Space N ∧ SecondCountableTopology N ∧
      IsOpenQuotientMap ν ∧ IsProperMap ν ∧
      (∀ z : N, (ν ⁻¹' {z}).Finite) ∧
      ∃ p : N → A,
        p ∘ ν = f ∧ IsProperMap p ∧
        (∀ a : A, (p ⁻¹' {a}).Finite) ∧ range p = range f ∧
        (∀ z : N, ∃ W : Set N, IsOpen W ∧ z ∈ W ∧ InjOn p W) ∧
        Function.Injective (pointedImageGerm p) ∧
        (∀ z : N, ¬ ∀ᶠ w in 𝓝 z, p w = p z) ∧
        (∀ x, pointedImageGerm p (ν x) = pointedImageGerm f x) ∧
        ∃ c : ChartedSpace ℂ N, letI := c;
          IsManifold 𝓘(ℂ, ℂ) ω N ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ν ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (i ∘ p) := by
  classical
  dsimp only
  have hFn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, (i ∘ f) y = (i ∘ f) x := by
    intro x h
    exact hnon x (h.mono fun _ he => hi.injective he)
  obtain ⟨hT2, hSC, hν, _, hdisc, _, hlocal, hsep, _, c, hM, hνa, hπa⟩ :=
    currentImageGermQuotient_noncompact_holomorphic_normalization (i ∘ f) hf hFn
  let N := CurrentImageGermQuotient (i ∘ f)
  let ν := currentImageGermQuotientMap (i ∘ f)
  let π := currentImageGermProjection (i ∘ f)
  let p : N → A := Quotient.lift f (fun _ _ he => hi.injective (congrArg Prod.fst he))
  letI := hT2
  have hpν : p ∘ ν = f := rfl
  have hip : i ∘ p = π := by
    funext z
    obtain ⟨x, rfl⟩ := hν.surjective z
    rfl
  have hpc : Continuous p := hν.isQuotientMap.continuous_iff.mpr hproper.continuous
  have hνproper : IsProperMap ν := isProperMap_of_comp_of_t2 hν.continuous hpc hproper
  have hpproper : IsProperMap p :=
    isProperMap_of_comp_of_surj hν.continuous hpc hproper hν.surjective
  have hffinite (a : A) : (f ⁻¹' {a}).Finite := by
    have heq : f ⁻¹' {a} = (i ∘ f) ⁻¹' {i a} := by
      ext x
      exact hi.injective.eq_iff.symm
    exact (hproper.isCompact_preimage isCompact_singleton).finite (heq ▸ hdisc (i a))
  refine ⟨hT2, hSC, hν, hνproper, ?_, p, hpν, hpproper, ?_, ?_, ?_, ?_, ?_, ?_,
    c, hM, hνa, ?_⟩
  · intro z
    exact (hffinite (p z)).subset fun x hx => congrArg p hx
  · intro a
    apply ((hffinite a).image ν).subset
    intro z hz
    obtain ⟨x, rfl⟩ := hν.surjective z
    exact mem_image_of_mem ν hz
  · ext a
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := hν.surjective z
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨ν x, rfl⟩
  · intro z
    obtain ⟨W, hW, hz, hWi⟩ := hlocal z
    refine ⟨W, hW, hz, fun a ha b hb he => hWi ha hb ?_⟩
    change π a = π b
    rw [← hip]
    exact congrArg i he
  · intro a b he
    apply hsep
    have hh := congrArg (fun v : A × Filter A => (i v.1, Filter.map i v.2)) he
    change pointedImageGerm π a = pointedImageGerm π b
    rw [← hip]
    simpa only [pointedImageGerm, Filter.map_map, Function.comp_apply] using hh
  · intro z he
    obtain ⟨x, rfl⟩ := hν.surjective z
    exact hnon x (hν.continuous.continuousAt.eventually he)
  · intro x
    apply Prod.ext
    · rfl
    · change Filter.map p (𝓝 (ν x)) = Filter.map f (𝓝 x)
      rw [← hν.isOpenMap.map_nhds_eq (hν.continuous.continuousAt (x := x)),
        Filter.map_map, hpν]
  · rwa [hip]

