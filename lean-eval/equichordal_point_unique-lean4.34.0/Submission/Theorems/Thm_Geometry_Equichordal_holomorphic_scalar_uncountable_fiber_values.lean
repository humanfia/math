import Submission.P2M.Sol_a5d271a1eb6a4fa893c8c7ad6bf46c02
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Compactness.Lindelof

open Topology Filter Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_scalar_uncountable_fiber_values {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (f : X → ℂ) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f) :
    {c : ℂ | ¬ (f ⁻¹' {c}).Countable}.Countable ∧
      ∀ c : ℂ, ¬ (f ⁻¹' {c}).Countable →
        ∃ x : X, f x = c ∧ ∀ᶠ y in 𝓝 x, f y = c := by
  first
    | (revert X f hf; exact @_root_.P2M_Sol_a5d271a1eb6a4fa893c8c7ad6bf46c02.solution)
    | (revert X f hf; exact no_implicit_lambda% _root_.P2M_Sol_a5d271a1eb6a4fa893c8c7ad6bf46c02.solution)
    | (revert X f hf; exact _root_.P2M_Sol_a5d271a1eb6a4fa893c8c7ad6bf46c02.solution)
    | (apply _root_.P2M_Sol_a5d271a1eb6a4fa893c8c7ad6bf46c02.solution <;> assumption)
    | exact _root_.P2M_Sol_a5d271a1eb6a4fa893c8c7ad6bf46c02.solution
    | (intros; apply _root_.P2M_Sol_a5d271a1eb6a4fa893c8c7ad6bf46c02.solution <;> assumption)
