import Submission.P2M.Sol_e41927728eae47098f787f72c2144f17
import Submission.Definitions.Def_Geometry_Equichordal_CurrentImageGermQuotient
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.Bases
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.OpenQuotient

open Geometry.Equichordal Topology Filter Set
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.currentImageGermQuotient_noncompact_holomorphic_normalization {X Y E : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y]
    (f : X → Y) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hnon : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    T2Space (CurrentImageGermQuotient f) ∧
      SecondCountableTopology (CurrentImageGermQuotient f) ∧
      IsOpenQuotientMap (currentImageGermQuotientMap f) ∧
      Continuous (currentImageGermProjection f) ∧
      (∀ y : Y, IsDiscrete (f ⁻¹' {y})) ∧
      range (currentImageGermProjection f) = range f ∧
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
    | (revert X Y E f hf hnon; exact @_root_.P2M_Sol_e41927728eae47098f787f72c2144f17.solution)
    | (revert X Y E f hf hnon; exact no_implicit_lambda% _root_.P2M_Sol_e41927728eae47098f787f72c2144f17.solution)
    | (revert X Y E f hf hnon; exact _root_.P2M_Sol_e41927728eae47098f787f72c2144f17.solution)
    | (apply _root_.P2M_Sol_e41927728eae47098f787f72c2144f17.solution <;> assumption)
    | exact _root_.P2M_Sol_e41927728eae47098f787f72c2144f17.solution
    | (intros; apply _root_.P2M_Sol_e41927728eae47098f787f72c2144f17.solution <;> assumption)
