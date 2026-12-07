import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_polyhedral_sphere_approx.SimplexBoundary
set_option linter.unusedVariables false

/-!
# `Submission.hs304_polyhedral_sphere_approx`

The boundary complex of a full-dimensional simplex is homeomorphic to the sphere.
Using this homeomorphism and its inverse gives an exact factorization of `f`,
which in particular supplies the required homotopy.
-/

theorem Submission.hs304_polyhedral_sphere_approx : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] (d : ℕ) (f : C(X, Submission.Lib.HS304LocalInterfaces.Sphere d)), ∃ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)) (a : C(X, ↥K.space)) (b : C(↥K.space, Submission.Lib.HS304LocalInterfaces.Sphere d)), Set.Finite K.faces ∧ ContinuousMap.Homotopic f (b.comp a) := by
  classical
  intro X _ _ _ d f
  obtain ⟨basis⟩ : Nonempty (AffineBasis (Fin (d + 2)) ℝ (Fin (d + 1) → ℝ)) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp)
  let K := Submission.Obl.hs304_polyhedral_sphere_approx.boundaryComplex basis
  obtain ⟨h⟩ :=
    Submission.Obl.hs304_polyhedral_sphere_approx.boundaryComplex_homeomorph_sphere basis
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm
  let a : C(X, ↥K.space) := (h.symm : C(_, _)).comp f
  let b : C(↥K.space, Submission.Lib.HS304LocalInterfaces.Sphere d) := h
  refine ⟨d + 1, K, a, b,
    Submission.Obl.hs304_polyhedral_sphere_approx.boundaryComplex_faces_finite basis, ?_⟩
  have hf : b.comp a = f := by
    apply ContinuousMap.ext
    intro x
    exact h.apply_symm_apply (f x)
  simpa only [hf] using ContinuousMap.Homotopic.refl f
