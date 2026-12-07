import Submission.P2M.Sol_9c0a16e57d124f3197266b2957a08482
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Complex.Basic

open Geometry.Equichordal Set Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_compatible_normalization_isProperMap {M N E X : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (f : M → E) (g : N → E)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y)
    (π : X → M × N)
    (hπ : ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω π)
    (hlocal : ∀ x, ∃ O ∈ 𝓝 x, InjOn π O)
    (hsep : Function.Injective (pointedImageGerm π)) :
    let S : Set (M × N) := {p | f p.1 = g p.2 ∧
      Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)}
    ∀ hmap : ∀ x, π x ∈ S,
      (∀ (q : ℂ → M × N) (a : ℂ),
        ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)) ω q a → q a ∈ S →
        (¬ ∀ᶠ z in 𝓝 a, q z = q a) →
        (∀ᶠ z in 𝓝 a, f (q z).1 = g (q z).2) →
        ∃ x, pointedImageGerm π x = pointedImageGerm q a) →
      IsProperMap (fun x : X => (⟨π x, hmap x⟩ : S)) := by
  first
    | (revert M N E X f g hf hg hfn hgn π hπ hlocal hsep; exact @_root_.P2M_Sol_9c0a16e57d124f3197266b2957a08482.solution)
    | (revert M N E X f g hf hg hfn hgn π hπ hlocal hsep; exact no_implicit_lambda% _root_.P2M_Sol_9c0a16e57d124f3197266b2957a08482.solution)
    | (revert M N E X f g hf hg hfn hgn π hπ hlocal hsep; exact _root_.P2M_Sol_9c0a16e57d124f3197266b2957a08482.solution)
    | (apply _root_.P2M_Sol_9c0a16e57d124f3197266b2957a08482.solution <;> assumption)
    | exact _root_.P2M_Sol_9c0a16e57d124f3197266b2957a08482.solution
    | (intros; apply _root_.P2M_Sol_9c0a16e57d124f3197266b2957a08482.solution <;> assumption)
