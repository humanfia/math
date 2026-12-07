import Submission.P2M.Sol_0cd938d706d4495ea90a2b066d9107d3
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

open Set Topology Filter
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.uniformly_attracting_map_open_invariant_core {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    (f : X → X) (hf : Continuous f) (a : X) (ha : f a = a)
    (hattract : ∀ K : Set X, IsCompact K → ∀ U ∈ 𝓝 a,
      ∀ᶠ n : ℕ in atTop, MapsTo (f^[n]) K U)
    (U : Set X) (hU : IsOpen U) (haU : a ∈ U) :
    let V := {x : X | ∀ n : ℕ, f^[n] x ∈ U}
    IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ MapsTo f V V ∧
      ∀ K : Set X, IsCompact K → ∀ᶠ n : ℕ in atTop, MapsTo (f^[n]) K V := by
  first
    | (revert X f hf a ha hattract U hU haU; exact @_root_.P2M_Sol_0cd938d706d4495ea90a2b066d9107d3.solution)
    | (revert X f hf a ha hattract U hU haU; exact no_implicit_lambda% _root_.P2M_Sol_0cd938d706d4495ea90a2b066d9107d3.solution)
    | (revert X f hf a ha hattract U hU haU; exact _root_.P2M_Sol_0cd938d706d4495ea90a2b066d9107d3.solution)
    | (apply _root_.P2M_Sol_0cd938d706d4495ea90a2b066d9107d3.solution <;> assumption)
    | exact _root_.P2M_Sol_0cd938d706d4495ea90a2b066d9107d3.solution
    | (intros; apply _root_.P2M_Sol_0cd938d706d4495ea90a2b066d9107d3.solution <;> assumption)
