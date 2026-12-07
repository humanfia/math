import Submission.P2M.Sol_5e83e8e77ab346508aac12b8ae152cb3
import Submission.Definitions.Def_Geometry_Equichordal_CurveLocalDegree
import Submission.Definitions.Def_Geometry_Equichordal_CurveRamification
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Data.Set.Card

open Geometry.Equichordal Topology Filter Set
open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_mdifferentiable_weighted_fiber_degree {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [Nonempty M]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    [PreconnectedSpace N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (hproper : IsProperMap f)
    (hn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    ∃ d : ℕ, 0 < d ∧
      (∀ a : M, 0 < curveLocalDegree f a) ∧
      (∀ y : N, (f ⁻¹' {y}).Finite ∧ curveFiberDegree f y = d) ∧
      (∀ y ∉ branchLocus f, (f ⁻¹' {y}).ncard = d) := by
  first
    | (revert M N f hf hproper hn; exact @_root_.P2M_Sol_5e83e8e77ab346508aac12b8ae152cb3.solution)
    | (revert M N f hf hproper hn; exact no_implicit_lambda% _root_.P2M_Sol_5e83e8e77ab346508aac12b8ae152cb3.solution)
    | (revert M N f hf hproper hn; exact _root_.P2M_Sol_5e83e8e77ab346508aac12b8ae152cb3.solution)
    | (apply _root_.P2M_Sol_5e83e8e77ab346508aac12b8ae152cb3.solution <;> assumption)
    | exact _root_.P2M_Sol_5e83e8e77ab346508aac12b8ae152cb3.solution
    | (intros; apply _root_.P2M_Sol_5e83e8e77ab346508aac12b8ae152cb3.solution <;> assumption)
