import Submission.Obl.hs304_escape_cutoff_decay.Complete
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.hs304_escape_cutoff_decay`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_escape_cutoff_decay`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_escape_cutoff_decay/`
belong to this obligation.
-/

theorem Submission.hs304_escape_cutoff_decay : ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] (K : Set G), IsCompact K → K ∈ nhds (1 : G) → (∀ x : G, x ∈ K ↔ x⁻¹ ∈ K) → (∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥) → ∃ (f : G → ℝ) (D : ℝ), f 1 = 1 ∧ (∀ x : G, x ∉ K → f x = 0) ∧ 1 ≤ D ∧ Continuous f ∧ (∀ (x y : G) (n : ℕ), (∀ i : ℕ, i ≤ n → x ^ i ∈ K) → ((n : ℝ) + 1) * |f (x * y) - f y| ≤ D) := by
  exact Submission.Obl.hs304_escape_cutoff_decay.escape_cutoff_decay
