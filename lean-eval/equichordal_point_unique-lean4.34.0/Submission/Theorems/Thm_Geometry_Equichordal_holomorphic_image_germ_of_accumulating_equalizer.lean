import Submission.P2M.Sol_1a0f92a00c284e158342c6ed63c3c080
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic

open Topology Filter Set Function IsManifold
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_image_germ_of_accumulating_equalizer {ι X Y E : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : X → E) (g : Y → E) (a : X) (b : Y)
    (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f a)
    (hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g b)
    (hfn : ¬ ∀ᶠ x in 𝓝 a, f x = f a)
    (hgn : ¬ ∀ᶠ y in 𝓝 b, g y = g b)
    (l : Filter ι) [NeBot l] (u : ι → X) (v : ι → Y)
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (heq : ∀ᶠ i in l, f (u i) = g (v i))
    (hne : ∃ᶠ i in l, u i ≠ a) :
    f a = g b ∧ Filter.map f (𝓝 a) = Filter.map g (𝓝 b) := by
  first
    | (revert ι X Y E f g a b hf hg hfn hgn l u v hu hv heq hne; exact @_root_.P2M_Sol_1a0f92a00c284e158342c6ed63c3c080.solution)
    | (revert ι X Y E f g a b hf hg hfn hgn l u v hu hv heq hne; exact no_implicit_lambda% _root_.P2M_Sol_1a0f92a00c284e158342c6ed63c3c080.solution)
    | (revert ι X Y E f g a b hf hg hfn hgn l u v hu hv heq hne; exact _root_.P2M_Sol_1a0f92a00c284e158342c6ed63c3c080.solution)
    | (apply _root_.P2M_Sol_1a0f92a00c284e158342c6ed63c3c080.solution <;> assumption)
    | exact _root_.P2M_Sol_1a0f92a00c284e158342c6ed63c3c080.solution
    | (intros; apply _root_.P2M_Sol_1a0f92a00c284e158342c6ed63c3c080.solution <;> assumption)
