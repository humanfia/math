import Submission.P2M.Sol_26f9b7fa45ea4b79a68a58ee1f63fe3e
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Order.Filter.Finite
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic

open Topology Filter Set Function Metric
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.continuous_finite_holomorphic_germ_selection {I Y E : Type*} [Finite I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y]
    (f : ℂ → Y) (g : I → ℂ → Y) (a : ℂ)
    (hg : ∀ i, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (g i) a)
    (hf : ∀ᶠ z in 𝓝[≠] a, ContinuousAt f z)
    (hmem : ∀ᶠ z in 𝓝[≠] a, ∃ i, f z = g i z) :
    ∃ i, f =ᶠ[𝓝[≠] a] g i ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (Function.update f a (g i a)) a := by
  first
    | (revert I Y E f g a hg hf hmem; exact @_root_.P2M_Sol_26f9b7fa45ea4b79a68a58ee1f63fe3e.solution)
    | (revert I Y E f g a hg hf hmem; exact no_implicit_lambda% _root_.P2M_Sol_26f9b7fa45ea4b79a68a58ee1f63fe3e.solution)
    | (revert I Y E f g a hg hf hmem; exact _root_.P2M_Sol_26f9b7fa45ea4b79a68a58ee1f63fe3e.solution)
    | (apply _root_.P2M_Sol_26f9b7fa45ea4b79a68a58ee1f63fe3e.solution <;> assumption)
    | exact _root_.P2M_Sol_26f9b7fa45ea4b79a68a58ee1f63fe3e.solution
    | (intros; apply _root_.P2M_Sol_26f9b7fa45ea4b79a68a58ee1f63fe3e.solution <;> assumption)
