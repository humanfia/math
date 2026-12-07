import Submission.P2M.Sol_fd3f37a143ad43d3ac779ffd80e89ccf
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.DerivedSet

open Set Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_manifold_equalizer_derivedSet {M N Y E : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ, ℂ) ω N]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (f : M → Y) (g : N → Y)
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f)
    (hg : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g)
    (hfn : ∀ x, ¬ ∀ᶠ z in 𝓝 x, f z = f x)
    (hgn : ∀ y, ¬ ∀ᶠ z in 𝓝 y, g z = g y) :
    derivedSet {p : M × N | f p.1 = g p.2} =
      {p : M × N | f p.1 = g p.2 ∧
        Filter.map f (𝓝 p.1) = Filter.map g (𝓝 p.2)} := by
  first
    | (revert M N Y E f g hf hg hfn hgn; exact @_root_.P2M_Sol_fd3f37a143ad43d3ac779ffd80e89ccf.solution)
    | (revert M N Y E f g hf hg hfn hgn; exact no_implicit_lambda% _root_.P2M_Sol_fd3f37a143ad43d3ac779ffd80e89ccf.solution)
    | (revert M N Y E f g hf hg hfn hgn; exact _root_.P2M_Sol_fd3f37a143ad43d3ac779ffd80e89ccf.solution)
    | (apply _root_.P2M_Sol_fd3f37a143ad43d3ac779ffd80e89ccf.solution <;> assumption)
    | exact _root_.P2M_Sol_fd3f37a143ad43d3ac779ffd80e89ccf.solution
    | (intros; apply _root_.P2M_Sol_fd3f37a143ad43d3ac779ffd80e89ccf.solution <;> assumption)
