import Submission.P2M.Sol_b4ce6c6fb12d40e6bfa318e60300b769
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic

open Topology Filter Set IsManifold
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_map_germ_dichotomy {Y E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y]
    (f g : ℂ → Y) (a : ℂ)
    (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f a)
    (hg : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω g a) :
    (f =ᶠ[𝓝 a] g) ∨ ∀ᶠ z in 𝓝[≠] a, f z ≠ g z := by
  first
    | (revert Y E f g a hf hg; exact @_root_.P2M_Sol_b4ce6c6fb12d40e6bfa318e60300b769.solution)
    | (revert Y E f g a hf hg; exact no_implicit_lambda% _root_.P2M_Sol_b4ce6c6fb12d40e6bfa318e60300b769.solution)
    | (revert Y E f g a hf hg; exact _root_.P2M_Sol_b4ce6c6fb12d40e6bfa318e60300b769.solution)
    | (apply _root_.P2M_Sol_b4ce6c6fb12d40e6bfa318e60300b769.solution <;> assumption)
    | exact _root_.P2M_Sol_b4ce6c6fb12d40e6bfa318e60300b769.solution
    | (intros; apply _root_.P2M_Sol_b4ce6c6fb12d40e6bfa318e60300b769.solution <;> assumption)
