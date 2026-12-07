import Submission.P2M.Sol_674c3f8ede604a619d6fc1f7614723e8
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.Basic

open Geometry.Equichordal Topology Filter Set
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_holomorphic_image_germ_inclusion {X Z Y E : Type*}
    [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ, ℂ) ω Z]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y]
    (f : X → Y) (g : Z → Y)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hproper : IsProperMap f)
    (hfn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x)
    (hgn : ∀ z, ¬ ∀ᶠ w in 𝓝 z, g w = g z)
    (hrange : range g ⊆ range f) :
    range (pointedImageGerm g) ⊆ range (pointedImageGerm f) := by
  first
    | (revert X Z Y E f g hf hg hproper hfn hgn hrange; exact @_root_.P2M_Sol_674c3f8ede604a619d6fc1f7614723e8.solution)
    | (revert X Z Y E f g hf hg hproper hfn hgn hrange; exact no_implicit_lambda% _root_.P2M_Sol_674c3f8ede604a619d6fc1f7614723e8.solution)
    | (revert X Z Y E f g hf hg hproper hfn hgn hrange; exact _root_.P2M_Sol_674c3f8ede604a619d6fc1f7614723e8.solution)
    | (apply _root_.P2M_Sol_674c3f8ede604a619d6fc1f7614723e8.solution <;> assumption)
    | exact _root_.P2M_Sol_674c3f8ede604a619d6fc1f7614723e8.solution
    | (intros; apply _root_.P2M_Sol_674c3f8ede604a619d6fc1f7614723e8.solution <;> assumption)
