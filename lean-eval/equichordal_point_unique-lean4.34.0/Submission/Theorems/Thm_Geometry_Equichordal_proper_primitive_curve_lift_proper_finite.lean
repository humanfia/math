import Submission.P2M.Sol_25cb11d204fd49dd84aba21c1a1505f7
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic

open Geometry.Equichordal Topology Filter Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_primitive_curve_lift_proper_finite {X Y A M E : Type*}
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
  first
    | (revert X Y A M E i hi f p hf hp hfproper hpproper hfinite hfn hpn hpinj hsep hrange; exact @_root_.P2M_Sol_25cb11d204fd49dd84aba21c1a1505f7.solution)
    | (revert X Y A M E i hi f p hf hp hfproper hpproper hfinite hfn hpn hpinj hsep hrange; exact no_implicit_lambda% _root_.P2M_Sol_25cb11d204fd49dd84aba21c1a1505f7.solution)
    | (revert X Y A M E i hi f p hf hp hfproper hpproper hfinite hfn hpn hpinj hsep hrange; exact _root_.P2M_Sol_25cb11d204fd49dd84aba21c1a1505f7.solution)
    | (apply _root_.P2M_Sol_25cb11d204fd49dd84aba21c1a1505f7.solution <;> assumption)
    | exact _root_.P2M_Sol_25cb11d204fd49dd84aba21c1a1505f7.solution
    | (intros; apply _root_.P2M_Sol_25cb11d204fd49dd84aba21c1a1505f7.solution <;> assumption)
