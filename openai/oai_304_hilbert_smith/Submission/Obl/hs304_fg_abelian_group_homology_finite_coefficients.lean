import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_fg_abelian_group_homology_finite_coefficients.GroupHomology

/-!
# Integral homology of finitely generated abelian groups

Use a finite free resolution over the Noetherian group ring, then apply
coefficient tensor coinvariants and take homology.
-/

theorem Submission.hs304_fg_abelian_group_homology_finite_coefficients : ∀ (A : Type) [CommGroup A], Group.FG A → ∀ V : Rep.{0} ℤ A, Module.Finite ℤ V → ∀ q : ℕ, Module.Finite ℤ (groupHomology V q) := by
  intro A _ hA V hV q
  have : Group.FG A := hA
  -- The representation may bundle a different, equal integer module structure.
  have : @Module.Finite ℤ V _ _ V.hV2 := by
    convert hV using 1
    exact Subsingleton.elim _ _
  convert Submission.Obl.hs304_fg_abelian_group_homology_finite_coefficients.group_homology_finite_of_fg_abelian
    ℤ A V q using 1
