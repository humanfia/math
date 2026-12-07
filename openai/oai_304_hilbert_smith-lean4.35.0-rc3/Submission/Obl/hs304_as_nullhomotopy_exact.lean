import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_as_nullhomotopy_exact.Homotopy
set_option linter.unusedVariables false

/-!
# `Submission.hs304_as_nullhomotopy_exact`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_as_nullhomotopy_exact`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_as_nullhomotopy_exact/`
belong to this obligation.
-/

theorem Submission.hs304_as_nullhomotopy_exact : ∀ (X Z : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z] (d : ℕ), 1 ≤ d → ∀ (c : (Fin (d + 1) → Z) → ℚ), (∀ x : Z, ∃ U : Set (Z), IsOpen U ∧ x ∈ U ∧ ∀ v : Fin (d + 2) → Z, (∀ i, v i ∈ U) → (∑ i : Fin (d + 2), (-1 : ℚ) ^ i.val * c (v ∘ i.succAbove)) = 0) → ∀ (f : C(X, Z)), f.Nullhomotopic → (∃ u : (Fin d → X) → ℚ, (∀ x : X, ∃ U : Set (X), IsOpen U ∧ x ∈ U ∧ ∀ v : Fin (d + 1) → X, (∀ i, v i ∈ U) → (c (f ∘ v)) - (∑ i : Fin (d + 1), (-1 : ℚ) ^ i.val * u (v ∘ i.succAbove)) = 0)) := by
  intro X Z _ _ _ _ _ _ d _ c hc f hf
  exact Submission.Obl.hs304_as_nullhomotopy_exact.nullhomotopy_exact c hc f hf
