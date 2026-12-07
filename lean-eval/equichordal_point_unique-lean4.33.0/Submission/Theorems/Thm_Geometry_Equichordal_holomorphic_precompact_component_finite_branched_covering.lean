import Submission.P2M.Sol_56df505b95504d278132a97eea8a26d7
import Submission.Definitions.Def_Geometry_Equichordal_CurveLocalDegree
import Submission.Definitions.Def_Geometry_Equichordal_CurveRamification
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Connected.Basic

open Geometry.Equichordal Topology TopologicalSpace Filter Set Function
open scoped Manifold ContDiff
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.holomorphic_precompact_component_finite_branched_covering {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    (f : X → ℂ) (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f)
    (hn : ∀ x, ¬ ∀ᶠ y in 𝓝 x, f y = f x)
    (U : Opens ℂ) (hU : IsConnected (U : Set ℂ))
    (x : X) (hx : f x ∈ U)
    (hcompact : IsCompact (closure (connectedComponentIn (f ⁻¹' U) x))) :
    ∃ V : Opens X, (V : Set X) = connectedComponentIn (f ⁻¹' U) x ∧
      IsConnected (V : Set X) ∧
      ∃ g : V → U, (∀ y, (g y : ℂ) = f y) ∧
        ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g ∧
        IsProperMap g ∧ IsOpenMap g ∧ Surjective g ∧
        (∀ y, y ∈ ramificationLocus g ↔ y.val ∈ ramificationLocus f) ∧
        (ramificationLocus g).Finite ∧ (branchLocus g).Finite ∧
        IsCoveringMapOn g (branchLocus g)ᶜ ∧
        ∃ d : ℕ, 0 < d ∧
          (∀ y : U, (g ⁻¹' {y}).Finite ∧ curveFiberDegree g y = d) ∧
          (∀ y : U, (g ⁻¹' {y}).ncard ≤ d) ∧
          (∀ y : U, y ∈ branchLocus g ↔ (g ⁻¹' {y}).ncard < d) ∧
          ∀ y ∉ branchLocus g, (g ⁻¹' {y}).ncard = d := by
  first
    | (revert X f hf hn U hU x hx hcompact; exact @_root_.P2M_Sol_56df505b95504d278132a97eea8a26d7.solution)
    | (revert X f hf hn U hU x hx hcompact; exact no_implicit_lambda% _root_.P2M_Sol_56df505b95504d278132a97eea8a26d7.solution)
    | (revert X f hf hn U hU x hx hcompact; exact _root_.P2M_Sol_56df505b95504d278132a97eea8a26d7.solution)
    | (apply _root_.P2M_Sol_56df505b95504d278132a97eea8a26d7.solution <;> assumption)
    | exact _root_.P2M_Sol_56df505b95504d278132a97eea8a26d7.solution
    | (intros; apply _root_.P2M_Sol_56df505b95504d278132a97eea8a26d7.solution <;> assumption)
