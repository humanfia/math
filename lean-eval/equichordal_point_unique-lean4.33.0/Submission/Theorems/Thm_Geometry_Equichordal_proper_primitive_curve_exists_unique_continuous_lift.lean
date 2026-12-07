import Submission.P2M.Sol_decbcdfaa66f4f169a9ad40f4e3bf821
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic

open Geometry.Equichordal Topology Filter Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_primitive_curve_exists_unique_continuous_lift {X Y M E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ω M]
    (f : X → M) (p : Y → M)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω p)
    (hproper : IsProperMap p)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hpn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, p z = p y)
    (hpinj : ∀ y, ∃ V ∈ 𝓝 y, InjOn p V)
    (hsep : Injective (pointedImageGerm p))
    (hrange : range f ⊆ range p) :
    ∃ q : X → Y,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q ∧ IsOpenMap q ∧ p ∘ q = f ∧
      (∀ x, pointedImageGerm p (q x) = pointedImageGerm f x) ∧
      (∀ k : X → Y, (∀ x, pointedImageGerm p (k x) = pointedImageGerm f x) → k = q) ∧
      ∀ k : X → Y, Continuous k → p ∘ k = f → k = q := by
  first
    | (revert X Y M E f p hf hp hproper hfn hpn hpinj hsep hrange; exact @_root_.P2M_Sol_decbcdfaa66f4f169a9ad40f4e3bf821.solution)
    | (revert X Y M E f p hf hp hproper hfn hpn hpinj hsep hrange; exact no_implicit_lambda% _root_.P2M_Sol_decbcdfaa66f4f169a9ad40f4e3bf821.solution)
    | (revert X Y M E f p hf hp hproper hfn hpn hpinj hsep hrange; exact _root_.P2M_Sol_decbcdfaa66f4f169a9ad40f4e3bf821.solution)
    | (apply _root_.P2M_Sol_decbcdfaa66f4f169a9ad40f4e3bf821.solution <;> assumption)
    | exact _root_.P2M_Sol_decbcdfaa66f4f169a9ad40f4e3bf821.solution
    | (intros; apply _root_.P2M_Sol_decbcdfaa66f4f169a9ad40f4e3bf821.solution <;> assumption)
