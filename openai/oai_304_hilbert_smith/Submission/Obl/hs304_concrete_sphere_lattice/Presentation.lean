import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_concrete_sphere_lattice.Reduction
import Submission.Obl.hs304_concrete_sphere_lattice.FiniteSignature
import Submission.Obl.hs304_concrete_sphere_lattice.PointWitt

set_option autoImplicit false

namespace Submission.Obl.hs304_concrete_sphere_lattice

noncomputable section

open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs

local instance (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X

/-- The locally checked point calculation is used directly in the glue. -/
theorem point_witt_subsingleton {j : ℕ} (T : Geometry j) :
    Subsingleton (testWittGroup T TestSpace.point) := by
  refine ⟨fun x y => ?_⟩
  exact (geometry_point_wittGroup_eq_zero T x).trans
    (geometry_point_wittGroup_eq_zero T y).symm

/-- Finite local signatures descend through the literal restricted presentation. -/
theorem semialgebraic_signature {j : ℕ} (T : Geometry j)
    (h : SemialgebraicDuality T) (htest : FiniteSignatureTests T h)
    (hline : SemialgebraicRationalLine T h) :
    ∃ s : SemialgebraicWittGroup T →+ ℤ, s (semialgebraicUnit T h) = 1 := by
  obtain ⟨s, hs, _⟩ := signature_of_finite_relation_tests
    {r | SemialgebraicRelation T r}
    (FreeAbelianGroup.of (semialgebraicUnitForm T h))
    (by
      intro S hS
      obtain ⟨σ, hσ, hr⟩ := htest S hS
      exact ⟨FreeAbelianGroup.lift σ, by simpa using hσ, hr⟩)
    hline
  exact ⟨s, hs⟩

/-- The comparison sends the specified source unit to the specified target unit. -/
theorem semialgebraic_comparison_unit {j : ℕ} (T : Geometry j)
    (h : SemialgebraicDuality T) :
    semialgebraicComparison T (semialgebraicUnit T h) = sphereUnit T := by
  exact FreeAbelianGroup.lift_apply_of
    (fun A : SemialgebraicForm T => wittClass _ A.val) (semialgebraicUnitForm T h)

/-- The fixed comparison, source signature and source line give the exact
lattice after the geometric degree calculation. -/
theorem fixed_lattice_of_semialgebraic_comparison {j : ℕ} (T : Geometry j)
    (h : SemialgebraicDuality T)
    (e : ℕ) (hc : Submission.Lib.HS304FiniteAlgebra.HasExponentBound
      (semialgebraicComparison T) (2 ^ e))
    (htest : FiniteSignatureTests T h) (hline : SemialgebraicRationalLine T h)
    (hdegree : ∀ f : C(Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3),
        Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3)),
      ∃ n : ℕ, 0 < n ∧ n • spherePush T f (sphereUnit T) =
        n • (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f •
          sphereUnit T)) : FixedSphereLattice T := by
  obtain ⟨s, hs⟩ := semialgebraic_signature T h htest hline
  exact fixed_lattice_of_comparison T (semialgebraicComparison T)
    (semialgebraicUnit T h) s hs (semialgebraic_comparison_unit T h) hline
    (2 ^ e) (pow_pos (by norm_num) e) hc hdegree

end
end Submission.Obl.hs304_concrete_sphere_lattice
