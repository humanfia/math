import Submission.P2M.Sol_c7de24bcf0194dc99737bd089f150ebe
import Submission.Definitions.Def_Geometry_Equichordal_CurrentImageGermQuotient
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Bases

open Geometry.Equichordal Topology Filter Set TopologicalSpace
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_local_models_proper_normalization {ι E Y : Type*} [Countable ι]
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
  first
    | (revert ι E Y X S V hcover f hf hn hm hproper himage; exact @_root_.P2M_Sol_c7de24bcf0194dc99737bd089f150ebe.solution)
    | (revert ι E Y X S V hcover f hf hn hm hproper himage; exact no_implicit_lambda% _root_.P2M_Sol_c7de24bcf0194dc99737bd089f150ebe.solution)
    | (revert ι E Y X S V hcover f hf hn hm hproper himage; exact _root_.P2M_Sol_c7de24bcf0194dc99737bd089f150ebe.solution)
    | (apply _root_.P2M_Sol_c7de24bcf0194dc99737bd089f150ebe.solution <;> assumption)
    | exact _root_.P2M_Sol_c7de24bcf0194dc99737bd089f150ebe.solution
    | (intros; apply _root_.P2M_Sol_c7de24bcf0194dc99737bd089f150ebe.solution <;> assumption)
