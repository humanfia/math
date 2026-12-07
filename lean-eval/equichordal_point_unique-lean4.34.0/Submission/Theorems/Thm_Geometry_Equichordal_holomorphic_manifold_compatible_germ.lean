import Submission.P2M.Sol_214489661cd7490d983a58da761b6da7
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic

open Set Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_manifold_compatible_germ {M N Y E : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (f : M → Y) (g : N → Y) (a : M) (b : N)
    (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f a)
    (hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g b)
    (hfn : ¬ ∀ᶠ x in 𝓝 a, f x = f a)
    (hgn : ¬ ∀ᶠ y in 𝓝 b, g y = g b)
    (heq : f a = g b) (hgerm : Filter.map f (𝓝 a) = Filter.map g (𝓝 b)) :
    ∃ (q : ℂ → M × N) (U : Set ℂ),
      IsOpen U ∧ (0 : ℂ) ∈ U ∧ q 0 = (a, b) ∧
      ContMDiffOn 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω q U ∧
      InjOn q U ∧ ∀ z ∈ U, f (q z).1 = g (q z).2 := by
  first
    | (revert M N Y E f g a b hf hg hfn hgn heq hgerm; exact @_root_.P2M_Sol_214489661cd7490d983a58da761b6da7.solution)
    | (revert M N Y E f g a b hf hg hfn hgn heq hgerm; exact no_implicit_lambda% _root_.P2M_Sol_214489661cd7490d983a58da761b6da7.solution)
    | (revert M N Y E f g a b hf hg hfn hgn heq hgerm; exact _root_.P2M_Sol_214489661cd7490d983a58da761b6da7.solution)
    | (apply _root_.P2M_Sol_214489661cd7490d983a58da761b6da7.solution <;> assumption)
    | exact _root_.P2M_Sol_214489661cd7490d983a58da761b6da7.solution
    | (intros; apply _root_.P2M_Sol_214489661cd7490d983a58da761b6da7.solution <;> assumption)
