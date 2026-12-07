import Submission.P2M.Sol_9582e0d870f84df3a60ee66e78afff23
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

open Topology TopologicalSpace Filter Set
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.complex_manifold_of_primitive_projection_charts {I M E : Type*} [TopologicalSpace M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : I → OpenPartialHomeomorph ℂ M)
    (hcover : ∀ p : M, ∃ i, p ∈ (A i).target)
    (k : M → M → E)
    (hkinj : ∀ p : M, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ InjOn (k p) W)
    (han : ∀ i z, z ∈ (A i).source → AnalyticAt ℂ ((k (A i z)) ∘ A i) z) :
    (∀ i j, AnalyticOnNhd ℂ ((A i).trans (A j).symm)
      ((A i).trans (A j).symm).source) ∧
    ∃ a : ChartedSpace ℂ M,
      a.atlas = range (fun i => (A i).symm) ∧
      (letI := a; IsManifold 𝓘(ℂ, ℂ) ω M ∧
        ∀ p : M, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) ω (k p) p) := by
  first
    | (revert I M E A hcover k hkinj han; exact @_root_.P2M_Sol_9582e0d870f84df3a60ee66e78afff23.solution)
    | (revert I M E A hcover k hkinj han; exact no_implicit_lambda% _root_.P2M_Sol_9582e0d870f84df3a60ee66e78afff23.solution)
    | (revert I M E A hcover k hkinj han; exact _root_.P2M_Sol_9582e0d870f84df3a60ee66e78afff23.solution)
    | (apply _root_.P2M_Sol_9582e0d870f84df3a60ee66e78afff23.solution <;> assumption)
    | exact _root_.P2M_Sol_9582e0d870f84df3a60ee66e78afff23.solution
    | (intros; apply _root_.P2M_Sol_9582e0d870f84df3a60ee66e78afff23.solution <;> assumption)
