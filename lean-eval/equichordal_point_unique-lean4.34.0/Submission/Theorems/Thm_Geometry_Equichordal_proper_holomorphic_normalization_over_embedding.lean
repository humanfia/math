import Submission.P2M.Sol_1af74bb3830049c0a5ba27a8dfa393c7
import Submission.Definitions.Def_Geometry_Equichordal_CurrentImageGermQuotient
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.OpenQuotient

open Geometry.Equichordal Topology Filter Set
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_holomorphic_normalization_over_embedding {X A Y E : Type*}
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
  first
    | (revert X A Y E i hi f hproper hf hnon; exact @_root_.P2M_Sol_1af74bb3830049c0a5ba27a8dfa393c7.solution)
    | (revert X A Y E i hi f hproper hf hnon; exact no_implicit_lambda% _root_.P2M_Sol_1af74bb3830049c0a5ba27a8dfa393c7.solution)
    | (revert X A Y E i hi f hproper hf hnon; exact _root_.P2M_Sol_1af74bb3830049c0a5ba27a8dfa393c7.solution)
    | (apply _root_.P2M_Sol_1af74bb3830049c0a5ba27a8dfa393c7.solution <;> assumption)
    | exact _root_.P2M_Sol_1af74bb3830049c0a5ba27a8dfa393c7.solution
    | (intros; apply _root_.P2M_Sol_1af74bb3830049c0a5ba27a8dfa393c7.solution <;> assumption)
