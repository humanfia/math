import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_as_padic_orbit_injective.FiniteTransfer
set_option linter.unusedVariables false

/-!
# Rational Alexander–Spanier orbit injectivity

A compact-cover argument descends the supplied primitive to a small p-adic
subgroup quotient. The finite residue-group quotient then admits a rational
chain transfer, carried by uniformly small clusters of orbit lifts.
-/

theorem Submission.hs304_as_padic_orbit_injective : ∀ (p : ℕ) [Fact p.Prime] (E : Type) [TopologicalSpace E] [CompactSpace E] [TopologicalSpace.MetrizableSpace E] [AddAction (PadicInt p) E] [ContinuousVAdd (PadicInt p) E] (d : ℕ), 1 ≤ d → ∀ (c : (Fin (d + 1) → (Quotient (AddAction.orbitRel (PadicInt p) E))) → ℚ), (∀ x : (Quotient (AddAction.orbitRel (PadicInt p) E)), ∃ U : Set ((Quotient (AddAction.orbitRel (PadicInt p) E))), IsOpen U ∧ x ∈ U ∧ ∀ v : Fin (d + 2) → (Quotient (AddAction.orbitRel (PadicInt p) E)), (∀ i, v i ∈ U) → (∑ i : Fin (d + 2), (-1 : ℚ) ^ i.val * c (v ∘ i.succAbove)) = 0) → (∃ u : (Fin d → E) → ℚ, (∀ x : E, ∃ U : Set (E), IsOpen U ∧ x ∈ U ∧ ∀ v : Fin (d + 1) → E, (∀ i, v i ∈ U) → (c (Quotient.mk'' ∘ v)) - (∑ i : Fin (d + 1), (-1 : ℚ) ^ i.val * u (v ∘ i.succAbove)) = 0)) → (∃ u : (Fin d → (Quotient (AddAction.orbitRel (PadicInt p) E))) → ℚ, (∀ x : (Quotient (AddAction.orbitRel (PadicInt p) E)), ∃ U : Set ((Quotient (AddAction.orbitRel (PadicInt p) E))), IsOpen U ∧ x ∈ U ∧ ∀ v : Fin (d + 1) → (Quotient (AddAction.orbitRel (PadicInt p) E)), (∀ i, v i ∈ U) → (c v) - (∑ i : Fin (d + 1), (-1 : ℚ) ^ i.val * u (v ∘ i.succAbove)) = 0)) := by
  intro p hp E htop hcompact hmetric haction hcontinuous d hd c hc he
  exact Submission.Obl.hs304_as_padic_orbit_injective.of_finite_orbit_injectivity
    Submission.Obl.hs304_as_padic_orbit_injective.finiteOrbitInjectivity p E d hd c hc he
