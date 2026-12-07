import Submission.P2M.Sol_11b7a012595c45cab6ce9b2bf38a7e56
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Topology Filter Metric Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_primitive_curve_universal_lift {X Y M E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    (f : X → M) (p : Y → M)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hp : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω p)
    (hpinj : ∀ y, ∃ V ∈ 𝓝 y, InjOn p V)
    (hsep : Injective (pointedImageGerm p))
    (hrep : ∀ x, ∃ y, pointedImageGerm f x = pointedImageGerm p y) :
    ∃ q : X → Y,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω q ∧ IsOpenMap q ∧ p ∘ q = f ∧
      (∀ x, pointedImageGerm p (q x) = pointedImageGerm f x) ∧
      (∀ k : X → Y, (∀ x, pointedImageGerm p (k x) = pointedImageGerm f x) → k = q) ∧
      ∀ k : X → Y, Continuous k → IsOpenMap k → p ∘ k = f → k = q := by
  first
    | (revert X Y M E f p hf hp hpinj hsep hrep; exact @_root_.P2M_Sol_11b7a012595c45cab6ce9b2bf38a7e56.solution)
    | (revert X Y M E f p hf hp hpinj hsep hrep; exact no_implicit_lambda% _root_.P2M_Sol_11b7a012595c45cab6ce9b2bf38a7e56.solution)
    | (revert X Y M E f p hf hp hpinj hsep hrep; exact _root_.P2M_Sol_11b7a012595c45cab6ce9b2bf38a7e56.solution)
    | (apply _root_.P2M_Sol_11b7a012595c45cab6ce9b2bf38a7e56.solution <;> assumption)
    | exact _root_.P2M_Sol_11b7a012595c45cab6ce9b2bf38a7e56.solution
    | (intros; apply _root_.P2M_Sol_11b7a012595c45cab6ce9b2bf38a7e56.solution <;> assumption)
