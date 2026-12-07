import Submission.P2M.Sol_b6e11434c6494f6bbc7c44d127077778
import Submission.Definitions.Def_Geometry_Equichordal_CurrentImageGermQuotient
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Bases

open Geometry.Equichordal Topology Filter Set TopologicalSpace
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.currentImageGermQuotient_proper_normalization_of_local_models {X Y E : Type*}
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
  first
    | (revert X Y E f hf hn hlocal; exact @_root_.P2M_Sol_b6e11434c6494f6bbc7c44d127077778.solution)
    | (revert X Y E f hf hn hlocal; exact no_implicit_lambda% _root_.P2M_Sol_b6e11434c6494f6bbc7c44d127077778.solution)
    | (revert X Y E f hf hn hlocal; exact _root_.P2M_Sol_b6e11434c6494f6bbc7c44d127077778.solution)
    | (apply _root_.P2M_Sol_b6e11434c6494f6bbc7c44d127077778.solution <;> assumption)
    | exact _root_.P2M_Sol_b6e11434c6494f6bbc7c44d127077778.solution
    | (intros; apply _root_.P2M_Sol_b6e11434c6494f6bbc7c44d127077778.solution <;> assumption)
