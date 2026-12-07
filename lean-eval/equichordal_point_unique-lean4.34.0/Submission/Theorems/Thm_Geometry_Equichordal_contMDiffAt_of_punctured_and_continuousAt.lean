import Submission.P2M.Sol_75b85975b88f473ebddaced9f1300f0a
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Complex.RemovableSingularity

open Filter Topology Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.contMDiffAt_of_punctured_and_continuousAt {M N E : Type*}
    [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ω N]
    (f : M → N) (a : M)
    (hf : ∀ᶠ z in 𝓝[≠] a, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f z)
    (hc : ContinuousAt f a) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω f a := by
  first
    | (revert M N E f a hf hc; exact @_root_.P2M_Sol_75b85975b88f473ebddaced9f1300f0a.solution)
    | (revert M N E f a hf hc; exact no_implicit_lambda% _root_.P2M_Sol_75b85975b88f473ebddaced9f1300f0a.solution)
    | (revert M N E f a hf hc; exact _root_.P2M_Sol_75b85975b88f473ebddaced9f1300f0a.solution)
    | (apply _root_.P2M_Sol_75b85975b88f473ebddaced9f1300f0a.solution <;> assumption)
    | exact _root_.P2M_Sol_75b85975b88f473ebddaced9f1300f0a.solution
    | (intros; apply _root_.P2M_Sol_75b85975b88f473ebddaced9f1300f0a.solution <;> assumption)
