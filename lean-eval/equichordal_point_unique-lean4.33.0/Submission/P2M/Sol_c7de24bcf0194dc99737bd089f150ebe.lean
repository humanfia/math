import Submission.P2M.Context_3a0932680a8647b5969b253bd85b81ac
import Submission.Theorems.Thm_Geometry_Equichordal_complex_curve_sigma_atlas
import Submission.Theorems.Thm_Geometry_Equichordal_currentImageGermQuotient_proper_normalization_of_local_models
import Submission.Theorems.Thm_Geometry_Equichordal_currentImageGermQuotient_local_proper_model
                                                                  
                                                                                                      
                                                                                    

open Geometry.Equichordal Topology Filter Set TopologicalSpace
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_c7de24bcf0194dc99737bd089f150ebe.solution {ι E Y : Type*} [Countable ι]
    (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, SecondCountableTopology (X i)]
    [∀ i, ChartedSpace ℂ (X i)] [∀ i, IsManifold 𝓘(ℂ, ℂ) ω (X i)]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (S : Set Y) (V : ι → Opens Y) (hcover : ∀ y : Y, ∃ i, y ∈ V i)
    (f : ∀ i, X i → Y)
    (hf : ∀ i, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (f i))
    (hn : ∀ i x, ¬ ∀ᶠ z in 𝓝 x, f i z = f i x)
    (hm : ∀ i x, f i x ∈ V i)
    (hproper : ∀ i, IsProperMap (fun x : X i => (⟨f i x, hm i x⟩ : V i)))
    (himage : ∀ i, range (f i) = S ∩ (V i : Set Y)) :
    let F : (Σ i, X i) → Y := fun z => f z.1 z.2
    T2Space (CurrentImageGermQuotient F) ∧
      SecondCountableTopology (CurrentImageGermQuotient F) ∧
      IsOpenQuotientMap (currentImageGermQuotientMap F) ∧
      IsProperMap (currentImageGermProjection F) ∧
      (∀ y : Y, (currentImageGermProjection F ⁻¹' {y}).Finite) ∧
      range (currentImageGermProjection F) = S ∧ IsClosed S ∧
      (∀ p : CurrentImageGermQuotient F, ∃ W : Set (CurrentImageGermQuotient F),
        IsOpen W ∧ p ∈ W ∧ InjOn (currentImageGermProjection F) W) ∧
      Function.Injective (pointedImageGerm (currentImageGermProjection F)) ∧
      ∃ a : ChartedSpace ℂ (CurrentImageGermQuotient F),
        (letI := a; IsManifold 𝓘(ℂ, ℂ) ω (CurrentImageGermQuotient F) ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (currentImageGermProjection F) ∧
          ∀ i, let q : X i → CurrentImageGermQuotient F :=
            currentImageGermQuotientMap F ∘ Sigma.mk i;
            ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q ∧ IsOpenMap q ∧
              IsProperMap (fun x : X i => (⟨q x, hm i x⟩ :
                currentImageGermProjection F ⁻¹' (V i : Set Y))) ∧
              range q = currentImageGermProjection F ⁻¹' (V i : Set Y) ∧
              currentImageGermProjection F ∘ q = f i ∧
              ∀ x, pointedImageGerm (currentImageGermProjection F) (q x) =
                pointedImageGerm (f i) x) := by
  classical
  dsimp only
  let F : (Σ i, X i) → Y := fun z => f z.1 z.2
  obtain ⟨c, hM, hqa, htest⟩ := complex_curve_sigma_atlas (E := E) (Y := Y) X
  letI := c
  letI := hM
  have hF : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω F := (htest F).mpr hf
  have hFn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, F z = F x := by
    rintro ⟨i, x⟩ h
    exact hn i x (h.filter_mono
      (show Filter.map (Sigma.mk i) (𝓝 x) ≤ 𝓝 (Sigma.mk i x) from
        continuous_sigmaMk.continuousAt))
  have hFrange : range F = S := by
    ext y
    constructor
    · rintro ⟨⟨i, x⟩, rfl⟩
      exact ((himage i) ▸ mem_range_self x).1
    · intro hy
      obtain ⟨i, hi⟩ := hcover y
      have hmem : y ∈ range (f i) := (himage i).symm ▸ ⟨hy, hi⟩
      obtain ⟨x, hx⟩ := hmem
      exact ⟨⟨i, x⟩, hx⟩
  let U (i : ι) : Opens (Σ i, X i) :=
    ⟨range (Sigma.mk i), (IsOpenEmbedding.sigmaMk (i := i)).isOpen_range⟩
  have hmodel (i : ι) : ∃ hUV : MapsTo F (U i) (V i),
      IsProperMap (fun x : U i => (⟨F x.val, hUV x.property⟩ : V i)) ∧
        F '' (U i : Set (Σ i, X i)) = range F ∩ (V i : Set Y) := by
    have hUV : MapsTo F (U i) (V i) := by
      rintro _ ⟨x, rfl⟩
      exact hm i x
    refine ⟨hUV, ?_, ?_⟩
    · let j : X i → U i := fun x => ⟨Sigma.mk i x, mem_range_self x⟩
      have hj : Continuous j := continuous_sigmaMk.subtype_mk _
      have hjs : Function.Surjective j := by
        rintro ⟨_, x, rfl⟩
        exact ⟨x, rfl⟩
      have hp : Continuous (fun x : U i => (⟨F x.val, hUV x.property⟩ : V i)) :=
        (hF.continuous.comp continuous_subtype_val).subtype_mk _
      exact isProperMap_of_comp_of_surj hj hp (hproper i) hjs
    · change F '' range (Sigma.mk i) = _
      rw [← range_comp, hFrange]
      exact himage i
  have hlocal : ∀ y : Y, ∃ (U : Opens (Σ i, X i)) (V : Opens Y), y ∈ V ∧
      ∃ hUV : MapsTo F U V,
        IsProperMap (fun x : U => (⟨F x.val, hUV x.property⟩ : V)) ∧
          F '' (U : Set (Σ i, X i)) = range F ∩ (V : Set Y) := by
    intro y
    obtain ⟨i, hi⟩ := hcover y
    exact ⟨U i, V i, hi, hmodel i⟩
  obtain ⟨hT2, hSC, hqo, hπp, hπfin, hrange, hclosed, hlocinj, hsep, hgerm,
    a, hNM, hνa, hπa⟩ :=
    currentImageGermQuotient_proper_normalization_of_local_models F hF hFn hlocal
  refine ⟨hT2, hSC, hqo, hπp, hπfin, hrange.trans hFrange, hFrange ▸ hclosed,
    hlocinj, hsep, a, hNM, hπa, ?_⟩
  letI := a
  letI := hNM
  letI := hT2
  intro i
  refine ⟨hνa.comp (hqa i), hqo.isOpenMap.comp isOpenMap_sigmaMk, ?_, ?_, rfl, ?_⟩
  · exact isProperMap_of_comp_of_t2
      ((hqo.continuous.comp continuous_sigmaMk).subtype_mk _)
      hπp.continuous.restrictPreimage (hproper i)
  · obtain ⟨hUV, hpr, him⟩ := hmodel i
    rw [range_comp]
    exact (currentImageGermQuotient_local_proper_model F hF hFn
      (U i) (V i) hUV hpr him).1
  · intro x
    apply (hgerm (Sigma.mk i x)).trans
    refine Prod.ext rfl ?_
    change Filter.map F (𝓝 (Sigma.mk i x)) = Filter.map (F ∘ Sigma.mk i) (𝓝 x)
    rw [← Filter.map_map, IsOpenEmbedding.sigmaMk.map_nhds_eq x]

