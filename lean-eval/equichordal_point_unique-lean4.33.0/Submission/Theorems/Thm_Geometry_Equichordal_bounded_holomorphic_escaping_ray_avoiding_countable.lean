import Submission.P2M.Sol_6f5c265cf5ba43838a0e60bc9ac51538
import Submission.Definitions.Def_Geometry_Equichordal_CurveRamification
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic
open Geometry.Equichordal Topology Filter Set
open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.bounded_holomorphic_escaping_ray_avoiding_countable
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [Nonempty M] [PreconnectedSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) 1 M]
    (f : M → ℂ) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (hbound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (hnonconstant : ¬ ∃ c : ℂ, ∀ x, f x = c)
    (A : Set ℂ) (hA : A.Countable) :
    ∃ c ∉ A, ∃ F : ℝ → M, Continuous F ∧
      Tendsto (fun t => f (F t)) atTop (𝓝 c) ∧
      ∀ x : M, ¬Tendsto F atTop (𝓝 x) := by
  first
    | (revert M f hf hbound hnonconstant A hA; exact @_root_.P2M_Sol_6f5c265cf5ba43838a0e60bc9ac51538.solution)
    | (revert M f hf hbound hnonconstant A hA; exact no_implicit_lambda% _root_.P2M_Sol_6f5c265cf5ba43838a0e60bc9ac51538.solution)
    | (revert M f hf hbound hnonconstant A hA; exact _root_.P2M_Sol_6f5c265cf5ba43838a0e60bc9ac51538.solution)
    | (apply _root_.P2M_Sol_6f5c265cf5ba43838a0e60bc9ac51538.solution <;> assumption)
    | exact _root_.P2M_Sol_6f5c265cf5ba43838a0e60bc9ac51538.solution
    | (intros; apply _root_.P2M_Sol_6f5c265cf5ba43838a0e60bc9ac51538.solution <;> assumption)
