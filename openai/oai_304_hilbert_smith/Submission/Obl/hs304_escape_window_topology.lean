import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_escape_window_topology.CompactWindows
set_option linter.unusedVariables false

/-!
# `Submission.hs304_escape_window_topology`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_escape_window_topology`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_escape_window_topology/`
belong to this obligation.
-/

theorem Submission.hs304_escape_window_topology : ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] (K : Set G), IsCompact K → K ∈ nhds (1 : G) → (∀ x : G, x ∈ K ↔ x⁻¹ ∈ K) → (∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥) → ∃ q : G → ℝ, (∀ x : G, 0 ≤ q x) ∧ (∀ x : G, q x = 0 ↔ x = 1) ∧ (∀ x : G, q x⁻¹ = q x) ∧ (∀ (x : G) (n : ℕ), (∀ i : ℕ, i ≤ n → x ^ i ∈ K) ↔ ((n : ℝ) + 1) * q x ≤ 1) ∧ Filter.Tendsto q (nhds (1 : G)) (nhds (0 : ℝ)) ∧ (∀ U : Set G, U ∈ nhds (1 : G) → ∃ ε : ℝ, 0 < ε ∧ {x : G | q x < ε} ⊆ U) := by
  intro G _ _ _ _ _ _ K hcompact hK hsym hNSS
  have h1 : (1 : G) ∈ K := mem_of_mem_nhds hK
  exact ⟨Submission.Obl.hs304_escape_window_topology.gauge K,
    Submission.Obl.hs304_escape_window_topology.gauge_nonneg K,
    Submission.Obl.hs304_escape_window_topology.gauge_eq_zero_iff K h1 hsym hNSS,
    Submission.Obl.hs304_escape_window_topology.gauge_inv K hsym,
    Submission.Obl.hs304_escape_window_topology.gauge_window K h1,
    Submission.Obl.hs304_escape_window_topology.gauge_tendsto K hK,
    Submission.Obl.hs304_escape_window_topology.gauge_sublevel_refines K hcompact h1 hsym hNSS⟩
