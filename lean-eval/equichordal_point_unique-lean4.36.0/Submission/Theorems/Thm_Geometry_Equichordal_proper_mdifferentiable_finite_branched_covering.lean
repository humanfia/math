import Submission.P2M.Sol_678e3e811df3436f94dcb1fe594bb3f5
import Submission.Definitions.Def_Geometry_Equichordal_CurveRamification
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Data.Set.Card

open Geometry.Equichordal Topology Filter Set
open scoped Manifold
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.proper_mdifferentiable_finite_branched_covering {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T1Space N] [Nonempty M]
    [ChartedSpace ℂ M] [ChartedSpace ℂ N]
    [IsManifold 𝓘(ℂ, ℂ) 1 M] [IsManifold 𝓘(ℂ, ℂ) 1 N]
    [PreconnectedSpace N]
    (f : M → N) (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f)
    (hproper : IsProperMap f)
    (hnon : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    IsClosed (ramificationLocus f) ∧ IsDiscrete (ramificationLocus f) ∧
    IsClosed (branchLocus f) ∧ IsDiscrete (branchLocus f) ∧
    Function.Surjective f ∧ IsOpenMap f ∧
    (∀ y : N, (f ⁻¹' {y}).Finite) ∧
    IsCoveringMapOn f (branchLocus f)ᶜ ∧
    Dense (branchLocus f)ᶜ ∧ IsPreconnected (branchLocus f)ᶜ ∧
    ∃ d : ℕ, 0 < d ∧
      (∀ y ∉ branchLocus f, (f ⁻¹' {y}).ncard = d) ∧
      (∀ y : N, (f ⁻¹' {y}).ncard ≤ d) ∧
      (∀ y : N, y ∈ branchLocus f ↔ (f ⁻¹' {y}).ncard < d) ∧
      Finite (ConnectedComponents M) ∧ Nat.card (ConnectedComponents M) ≤ d := by
  first
    | (revert M N f hf hproper hnon; exact @_root_.P2M_Sol_678e3e811df3436f94dcb1fe594bb3f5.solution)
    | (revert M N f hf hproper hnon; exact no_implicit_lambda% _root_.P2M_Sol_678e3e811df3436f94dcb1fe594bb3f5.solution)
    | (revert M N f hf hproper hnon; exact _root_.P2M_Sol_678e3e811df3436f94dcb1fe594bb3f5.solution)
    | (apply _root_.P2M_Sol_678e3e811df3436f94dcb1fe594bb3f5.solution <;> assumption)
    | exact _root_.P2M_Sol_678e3e811df3436f94dcb1fe594bb3f5.solution
    | (intros; apply _root_.P2M_Sol_678e3e811df3436f94dcb1fe594bb3f5.solution <;> assumption)
