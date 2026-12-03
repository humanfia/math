import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_as_polyhedral_refinement.Refinement
import Submission.Obl.hs304_as_polyhedral_refinement.ControlledHomotopy
set_option linter.unusedVariables false

/-!
# `Submission.hs304_as_polyhedral_refinement`

Refine the primitive neighborhoods and the pullbacks of the target's open stars
to a finite cover of the source. Its nerve supplies the finite polyhedron and
the partition of unity supplies the factorization up to a straight-line homotopy.

A discontinuous sample from the nerve to the source carries the given primitive.
The controlled cochain prism transfers that primitive along the straight segments
to the continuous nerve map.
-/

theorem Submission.hs304_as_polyhedral_refinement : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] (d : ℕ), 1 ≤ d → ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)), Set.Finite K.faces → ∀ (a : C(X, ↥K.space)) (c : (Fin (d + 1) → ↥K.space) → ℚ), (∀ x : (↥K.space), ∃ U : Set ((↥K.space)), IsOpen U ∧ x ∈ U ∧ ∀ v : Fin (d + 2) → (↥K.space), (∀ i, v i ∈ U) → (∑ i : Fin (d + 2), (-1 : ℚ) ^ i.val * c (v ∘ i.succAbove)) = 0) → (∃ u : (Fin d → X) → ℚ, (∀ x : X, ∃ U : Set (X), IsOpen U ∧ x ∈ U ∧ ∀ v : Fin (d + 1) → X, (∀ i, v i ∈ U) → (c (a ∘ v)) - (∑ i : Fin (d + 1), (-1 : ℚ) ^ i.val * u (v ∘ i.succAbove)) = 0)) → ∃ (M : ℕ) (L : Geometry.SimplicialComplex ℝ (Fin M → ℝ)) (a' : C(X, ↥L.space)) (rho : C(↥L.space, ↥K.space)), Set.Finite L.faces ∧ ContinuousMap.Homotopic a (rho.comp a') ∧ (∃ u : (Fin d → (↥L.space)) → ℚ, (∀ x : (↥L.space), ∃ U : Set ((↥L.space)), IsOpen U ∧ x ∈ U ∧ ∀ v : Fin (d + 1) → (↥L.space), (∀ i, v i ∈ U) → (c (rho ∘ v)) - (∑ i : Fin (d + 1), (-1 : ℚ) ^ i.val * u (v ∘ i.succAbove)) = 0)) := by
  intro X _ _ _ d hd N K hK a c hc hex
  obtain ⟨ε, hε, htransfer⟩ :=
    Submission.Obl.hs304_as_polyhedral_refinement.controlled_homotopy
      (Submission.Obl.hs304_as_polyhedral_refinement.finite_complex_compact K hK) c hc
  exact Submission.Obl.hs304_as_polyhedral_refinement.refinement_of_tolerance
    X K hK a c hex ε hε htransfer
