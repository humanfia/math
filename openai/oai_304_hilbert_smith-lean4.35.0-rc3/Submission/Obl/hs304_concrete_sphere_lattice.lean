import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_concrete_sphere_lattice.Presentation
import Submission.Obl.hs304_test_witt_localization
import Submission.Obl.hs304_semialgebraic_sphere_duality
import Submission.Obl.hs304_semialgebraic_sphere_comparison
import Submission.Obl.hs304_semialgebraic_finite_signature
import Submission.Obl.hs304_semialgebraic_sphere_rational_line
import Submission.Obl.hs304_sphere_unit_degree

set_option autoImplicit false

/-! The fixed geometric children supply the actual point, localization,
semialgebraic comparison, signature, rank and degree inputs. -/

theorem Submission.hs304_concrete_sphere_lattice :
    ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j),
      Submission.Lib.HS304SheafWitt.FixedSphereLattice T := by
  intro j T
  have hp := Submission.Obl.hs304_concrete_sphere_lattice.point_witt_subsingleton T
  obtain ⟨hg, hl⟩ := Submission.hs304_test_witt_localization j T hp
  have hd := Submission.hs304_semialgebraic_sphere_duality j T
  obtain ⟨e, hc⟩ := Submission.hs304_semialgebraic_sphere_comparison j T hd hg hl hp
  have ht := Submission.hs304_semialgebraic_finite_signature j T hd
  have hr := Submission.hs304_semialgebraic_sphere_rational_line j T hd hg hl hp ht
  have hdeg := Submission.hs304_sphere_unit_degree j T hd ht hr
  exact Submission.Obl.hs304_concrete_sphere_lattice.fixed_lattice_of_semialgebraic_comparison
    T hd e hc ht hr hdeg
