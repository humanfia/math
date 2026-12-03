import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Obl.hs304_odd_sphere_higher_fg.SphereFiniteType
import Submission.Obl.hs304_odd_sphere_higher_fg.ConnectedCoverInduction

/-!
# Finite generation of higher homotopy groups of odd spheres

The sphere inputs are proved from the pinned sphere calculations. The
connected-cover induction is checked in the owned helper module and uses
the Postnikov cover-model and finite homotopy-fiber homology children.
-/

theorem Submission.hs304_odd_sphere_higher_fg : ∀ (j k : ℕ) (x : Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)), Group.FG (HomotopyGroup.Pi (2 * j + k + 4) (Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)) x) := by
  intro j k x
  have h := Submission.Obl.hs304_odd_sphere_higher_fg.homotopy_fg_of_finite_homology
    (TopCat.of (Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3))) x (2 * j + k + 2)
    (Submission.Obl.hs304_odd_sphere_higher_fg.odd_sphere_simplyConnected j)
    (Submission.Obl.hs304_odd_sphere_higher_fg.odd_sphere_homology_finite j)
  exact h
