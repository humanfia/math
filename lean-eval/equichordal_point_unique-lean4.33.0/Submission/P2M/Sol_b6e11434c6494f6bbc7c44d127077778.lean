import Submission.P2M.Context_bf04523b91344184a111388a34566348
import Submission.Theorems.Thm_Geometry_Equichordal_currentImageGermQuotient_local_proper_model
import Submission.Theorems.Thm_Geometry_Equichordal_currentImageGermQuotient_noncompact_holomorphic_normalization
import Submission.Theorems.Thm_Geometry_Equichordal_isProperMap_iff_restrictPreimage_of_isOpenCover
import Mathlib.Topology.DiscreteSubset
                                                                                    
                                                                                                      
                                                                                        
                                      

open Geometry.Equichordal Topology Filter Set TopologicalSpace
open scoped Manifold ContDiff

theorem _root_.P2M_Sol_b6e11434c6494f6bbc7c44d127077778.solution {X Y E : Type*}
    [TopologicalSpace X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (f : X → Y) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hlocal : ∀ y : Y, ∃ (U : Opens X) (V : Opens Y), y ∈ V ∧
      ∃ hUV : MapsTo f U V,
        IsProperMap (fun x : U => (⟨f x.val, hUV x.property⟩ : V)) ∧
          f '' (U : Set X) = range f ∩ (V : Set Y)) :
    T2Space (CurrentImageGermQuotient f) ∧
      SecondCountableTopology (CurrentImageGermQuotient f) ∧
      IsOpenQuotientMap (currentImageGermQuotientMap f) ∧
      IsProperMap (currentImageGermProjection f) ∧
      (∀ y : Y, (currentImageGermProjection f ⁻¹' {y}).Finite) ∧
      range (currentImageGermProjection f) = range f ∧
      IsClosed (range f) ∧
      (∀ p : CurrentImageGermQuotient f, ∃ W : Set (CurrentImageGermQuotient f),
        IsOpen W ∧ p ∈ W ∧ InjOn (currentImageGermProjection f) W) ∧
      Function.Injective (pointedImageGerm (currentImageGermProjection f)) ∧
      (∀ x, pointedImageGerm (currentImageGermProjection f)
        (currentImageGermQuotientMap f x) = pointedImageGerm f x) ∧
      ∃ a : ChartedSpace ℂ (CurrentImageGermQuotient f),
        (letI := a; IsManifold 𝓘(ℂ, ℂ) ω (CurrentImageGermQuotient f) ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (currentImageGermQuotientMap f) ∧
          ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (currentImageGermProjection f)) := by
  classical
  obtain ⟨hT2, hSC, hqo, hπc, _, hrange, hlocinj, hsep, hgerm, a, hM, hqa, hπa⟩ :=
    currentImageGermQuotient_noncompact_holomorphic_normalization f hf hn
  choose U V hV hUV hproper himage using hlocal
  have hcover : IsOpenCover V := IsOpenCover.mk <| by
    apply top_unique
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, hV y⟩
  have hπp : IsProperMap (currentImageGermProjection f) :=
    (isProperMap_iff_restrictPreimage_of_isOpenCover _ hπc V hcover).mpr
      (fun y => (currentImageGermQuotient_local_proper_model f hf hn
        (U y) (V y) (hUV y) (hproper y) (himage y)).2)
  have hfinite (y : Y) : (currentImageGermProjection f ⁻¹' {y}).Finite := by
    apply (hπp.isCompact_preimage isCompact_singleton).finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    obtain ⟨W, hW, hxW, hi⟩ := hlocinj x
    refine ⟨W, hW, ?_⟩
    ext z
    constructor
    · rintro ⟨hzW, hz⟩
      have he : currentImageGermProjection f z = currentImageGermProjection f x :=
        (mem_singleton_iff.mp hz).trans (mem_singleton_iff.mp hx).symm
      exact hi hzW hxW he
    · rintro rfl
      exact ⟨hxW, hx⟩
  refine ⟨hT2, hSC, hqo, hπp, hfinite, hrange, ?_, hlocinj, hsep, hgerm,
    a, hM, hqa, hπa⟩
  rw [← hrange, ← image_univ]
  exact hπp.isClosedMap univ isClosed_univ

